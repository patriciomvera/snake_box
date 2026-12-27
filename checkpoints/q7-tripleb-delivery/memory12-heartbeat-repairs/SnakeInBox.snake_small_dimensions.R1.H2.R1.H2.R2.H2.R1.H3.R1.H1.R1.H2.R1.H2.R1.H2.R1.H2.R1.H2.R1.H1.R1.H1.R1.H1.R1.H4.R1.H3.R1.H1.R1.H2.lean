import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x19226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdc5b124a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1cc32863)) (.fork (leaf 0x14e29451883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10e615266)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x5)) (.fork (leaf 0x1b22644a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12d82a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x11d88a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13b846)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c6a8d3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x118e2a26c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4d88f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1035ff260)) (leaf 0x10d1cb))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xcdd94242)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13666527e)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 6 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xe0dba372)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da394568a5)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x113e2026a)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x610a212422843084)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12f82e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc658523e)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x13e2644b893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee5d53a8)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xb5d64234)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x139842)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844f89d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10960b414)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd55a3246)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x13b66f4dc)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63cc59873)) (.fork (leaf 0x1962ac45883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10210418821) (leaf 0xdedb624c)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x63e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x110e1a432)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x6604c)) (.fork (leaf 0x13e2744d81b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfadee25c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xc2d7e23c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x13c8c8)) (leaf 0x1da3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148860))) (.fork (.fork (leaf 0xd212422809) (leaf 0xeadce252)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb1d5c2b6)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x11c63126e)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x105e04406)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd1d9c244)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1386694d0)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x12223c46889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe45c124e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13683c)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x18620c21803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1005f93f0)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xc9d8c240)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13365f4bc)) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf25dd256)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb9d6c236)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13a8c4)) (leaf 0x3b83f0700dd1b43506605c)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x20230440841)) (.fork (leaf 0x1822844e899) (leaf 0x15687c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1338b6)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd8daa248)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13f677282)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15623445883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xdd5b324a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023f44087d)) (.fork (leaf 0x1c62cc51883) (leaf 0x2b9))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x10fe18268)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x4e01c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf85e925a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x12964b276)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a2644a893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1298a2)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ea3cc728e3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11a62d26e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xea1541a815)) (.fork (leaf 0x1be2fc5089f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x131832)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x122814)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1376674cc)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2444788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xca13422843) (leaf 0xe2dbe37a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1622bc568ab)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x114e2226a)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2844e88d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xff5f725e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc7d8830e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13e84c)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14a864))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xf05d9256)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb7d68236)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12263d272)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4c821) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10a60d418)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x124818)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x2022043c871) (leaf 0x1418d2)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x144858))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdfdb836e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee35c5b897)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd619431843) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x72064)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfbdf03de)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc4581300)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12d653278)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xecdd2254)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11a804)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e635270)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10760740c)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x123816)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d4d8)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14224446889) (leaf 0x14685c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xe65c5250)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba354668c5)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762744c)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19222424809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x150870))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1025fd260)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xcbd9031e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1346614c0)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023fc60881)) (.fork (leaf 0x1722644b889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf45e1258)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbcd722e2)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x125e44274)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba16c2a853)) (.fork (leaf 0x1c22844e891) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10d613266)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x13224444809) (leaf 0x14167b284)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63dc79873)) (.fork (leaf 0x11e23445883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023c440871)) (.fork (leaf 0x16629451883) (leaf 0x2b5))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x134838)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf75e725a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x128649276)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1a62cc49883) (leaf 0x14785e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x13783e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xba1540e815)) (.fork (leaf 0x17e2844f897) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x103e00260)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xced96242)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x136e664ca)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xca12422843) (leaf 0xe25bd24e)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de39c578a7)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11462126a)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2844e895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xfedf625e)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc758723e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130e5a27a)) (leaf 0x1de3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x10ea1b)) (.fork (leaf 0x16e27c4c897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12b826)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb6d66234)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12163b272)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x720dc1a833)) (.fork (leaf 0x1822844f899) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x109e0c416)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd5da4346)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be704de)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2744688b) (leaf 0x146685286))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdf5b736c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3544e895)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11161b434)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x6a054)) (.fork (leaf 0x1762744d88b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfb5ef3dc)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc357f2fc)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x12c651278)) (leaf 0x1ea3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12a824)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb2d5e2ba)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1388c0)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x106e06262)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xd259d338)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1408d0)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224447889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1288a0)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x116e2626c)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1308b0)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xcad8e240)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023fc78881)) (.fork (leaf 0x13225c4a889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12c8a8)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbbd702de)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x125643274)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xea1942a845)) (.fork (leaf 0x1422744c821) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ce12266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd9dac248)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x142854)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19623c45883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12681c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x110619430)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x5b036)) (.fork (leaf 0x13e2744d88b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf95eb25a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x12a64d276)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2744a893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe9dcc252)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb0d5a2b2)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11b62f26e)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x105603262)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd0d9a244)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x137e684ce)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe3dc024e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x11562326a)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e81d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xffdf825e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x120810)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x132e5e27c)) (leaf 0x1de39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf15db256)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xb8d6a236)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x12363f272)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10ae0e41a)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd7da8248)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13e675282)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 5 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744888d) (leaf 0x148689288))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe05b9370)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x17a2ec4e89b)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x79072)) (.fork (leaf 0x1422744d895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfcdf225c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11f80e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13d84a)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x149862))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xeddd4254)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb4d62234)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f637270)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x108e0a264)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd45a1246)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ae6e4da)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16228448889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x109145) (leaf 0xe6dc6250)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3946a8c5)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11862926c)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x102dfe260)) (leaf 0x3943a86d0ce1963084504a))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x121892)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023c460881)) (.fork (leaf 0x1422644a889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf55e3258)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbdd742e6)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x126e46274)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x20238440861)) (.fork (leaf 0x1822844e821) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10de14266)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdbdb024a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19224444809) (leaf 0x141e7c4f6)) (leaf 0x1f63d4798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 5 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdc5b1360)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xde1ac33863)) (.fork (leaf 0x15629451883) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615428)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12d8aa)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13b8c6)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16625449883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe7dc8250)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x118e2a452)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be2844f89b) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1035ff3fc)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xce595242)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x136e6627e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 29 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12781e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3945a8a5)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x113e2043e)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744a88d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfe5f525e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc6d8623e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ae2644b893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeedd63aa)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xb6565234)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1398c2)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd5da4246)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x13be70280)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e638c59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdf5b724c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x17a2d44e895)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x6704e)) (.fork (leaf 0x1762744d893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfb5ef25c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc357f23c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12be50278)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2744c895) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xeb5cf252)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb255d2b8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x138840)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xda19416825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x106605262)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd1d9c336)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x140850)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14224447889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x128820)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17e2ec5b8b3)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1368bc)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x12222408809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x130830)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xca58d240)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x133e6027c)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12c828)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba56d236)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x124e42274)) (leaf 0x10e1dd)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e899) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10c611266)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13f6774ec)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 7 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc71873)) (.fork (leaf 0x15623c45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xdd5b3364)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc4087f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bb))) (.fork (.fork (leaf 0x10aa13) (leaf 0x110619268)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x4f01e)) (.fork (leaf 0x13e2744d893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf8dea25a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc157b2f4)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x129e4c276)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe95cb252)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11ae2e26e)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xba16c0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1318b2)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x122894)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x137e6827e)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1458da))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe35bf24e)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17e2ec578ab)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x114e22442)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xff5f73ec)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc8589310)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x13e8cc)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf0dda256)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb8569236)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x122e3e272)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ae0e264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x124898)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x2022043c861) (leaf 0x13de74282)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 64 [60, 48, 128] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xe05b924c)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x14227c4e89b)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13583a)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x7506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfc5f13e0)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc4d82302)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12de54278)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2744a815) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xed5d3254)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb4561234)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11ee36270)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xda1ac1682b)) (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1328b4)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x123896)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x104a07) (leaf 0x13ae6e280)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a224446889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x103145) (leaf 0xe65c5388)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394668c5)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x117e2826c)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1025fd3f8)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x121812)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023e460881)) (.fork (leaf 0x1b22644b889) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf4de2258)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xbd5732e4)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x126645274)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227448821) (leaf 0x1578fe))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613424)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdb5af24a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15224444809) (leaf 0x141e7c284)) (leaf 0x1f63d4798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 15 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13623445883) (leaf 0x143856))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xdcdb2362)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e440879)) (.fork (leaf 0x1662ac51883) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1348b8)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x87)) (.fork (leaf 0x1b22e44c889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf7de825a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xc05792f0)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x128e4a276)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1478de))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x129822)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c728e3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1378be)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x13a2540e815)) (.fork (leaf 0x1be2844f88f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x103e003fe)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xcf597242)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x13766727e)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x10e18d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe2dbe24e)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x114621440)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744a81d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xfedf63ea)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc758730c)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a)) (leaf 0x1ee3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12b8a6)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x121e3c272)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c22844f899) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xd65a5348)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x2022043e879) (leaf 0x141852)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2744688b) (leaf 0x146685508))) (.fork (.fork (leaf 0xc611421803) (leaf 0xdfdb824c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be35c4f897)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x111e1c268)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x6b056)) (.fork (leaf 0x17627c4d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfbdf025c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xc3d802fe)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x12ce52278)) (leaf 0x1ea3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12a8a4)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb355f2bc)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11de34270)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xea1941a825)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153876))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x107607262)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xd2d9e33a)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x13a66d280)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe5dc4250)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc5d8b3)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11762726c)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x101dfc260)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xcb58f240)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13466127c)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023fc70881)) (.fork (leaf 0x1422644b889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf3de0258)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbc5712e0)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x125643484)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xde19c27847)) (.fork (leaf 0x1822844e891) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10ce12422)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12581a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1428d4)) (leaf 0x1f63dc7a8f3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63cc69873)) (.fork (leaf 0x19626c45883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x12689c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x110e1a268)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x5d03a)) (.fork (leaf 0x17627c4e89b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12e8ac)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11e88c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13c848)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea5cd252)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb155b2b4)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11be3026e)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1422741081d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152874))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x105e04262)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd159b244)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13866927e)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe3dc037e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x115623444)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xffdf83ee)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x120890)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13365f27c)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf1ddc256)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb956b236)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13a844)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c48821) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x133836)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd85a9248)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13ee76282)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe0dba24c)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17e2ec4f89b)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d895) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xfcdf23e2)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11f88e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10e195) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee5d5254)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb5563234)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844f89d) (leaf 0x154878))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10960b264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd4da2246)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x13b66f280)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a228448889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe6dc638a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c6b8c7)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x118629450)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4d897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe3fa)) (leaf 0x3943a86d0ce19832c4504a))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xcd593242)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x20238460881)) (.fork (leaf 0x1722644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf5de4258)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11d80a)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x126e4648a)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844e821) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10de14426)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdbdb035e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14267d284)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 29 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 23 5 (by decide))⟩,(low h 101 [102, 103, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 19 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 33 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa541488e489dbf01840514edd85360a647244edb84ee09f47264ed99a023442736ce6d16d93b5e7368b6a9dab39b45b44ed39cda2d9a768ce6d16c93a167428a7e9d9f3a1453e4ecd9d0a29ea765ce8514f13b267428a769ce339c45384ec79ce229ba762ce7114d93b0e7388a6a9d8339c45344e759cea294a75fce7514a13af673a8a4e9d7739d45264eb99cea292a75bce9114853ad673d89f29d6739ec4f84eb19cf627ba757ce7b13d93ab674389d09d033a044e04eab9d0226fa741ce83136539de74189b09d1b268c7468e7713293aa674689909d4f220c22e4ea591061092751c2350d362262750c2e905ad3a7e1c48e9d8a4a162274dc4eb09da22a274cc8990d221f143cf4e97808219bc2674e958d221f1435d4e9397022e0c739c6a5112d39b65b08e5716c534de44882591a6e0982737c9c9139639f622d806d112939e623988969ceb291c72a8a489ce329942988a669cff295446a8a569d0b29cc72e8a749d1728d45198a0d119e283a748ce91144628c2748ce911d1639ec4fa8e8913ce3a144eb8e81138e39fc7388e751cf239f47378e6d1a1e34344ab4e6d9cda2592737ce6f12e539f673e897c9cf339e44c54e759cea266a738ce71135539fe73f89b89d1739ec7448e871d023a0c5048a0b13f227cc4f189e513b6274c4e089b31d1639dc7398993132a263c4c18dbd13013a2e4d18e8b133d3a4673d8e891d0e287c5108a0d141e3a3c50289f313ca27444e488c713953a3e5078a0d13ee23344fc4e8d9d1a25fc72889809d1b39cc4c14e8b8996222a73dc9e91cb627aa744ce871d0a2752743ce871d1239ec73b8e73134a269c4cf8993132a263c4c18dbb13013a2674189b49d0f3a044e14e859d0a3a0c73f89b69d0b3a044e24e83935a39644d74e819376394c4de4e7f9ce239ec4d44e719cea39c44cc4e759cf239d44c44e799cfa39e44bd4e7d9cfa39fc6868d0b12a939fe73689629cfb39bc4b84e7b9ce239dc4cb4e719cea39c44c34e759cf239d44bc4e799cf239ec6858d0912a539ee73689609cf339bc4b74e779ce239cc4c24e719cea39c44bb4e759cea39dc6848d0712a139de736895e9ceb39bc4b64e739ce225d47398e751a0a340c4a64e759cda256a739ce6f12d139c67388e731a0e34144a74e739cda2572738c96b1cdf22144b34e6d91022562735c0091216002a734c0091212002a733c009120e002a732c009120a002a731c00911fa002a730c00911e2002a72fc0051172001a72ec005116e001a72dc005116a001a72cc0051166001a72bc0011162000a72ac001115e000a729c001115a000a728c0011156000a727c88711062292726c8851102228a725c883110e2282724c881110a227a723c00b10fe0022722c00b10fa0022721c00b10f60022720c00b10f2002271fc00b10ee002271ec00b10ea002271dc00b10e6002271cc86f001538de436800a9c6b21a40054e3390ce002a718c7f3001538be35c80069c5b1adc0034e2b8d6a001a714c6b3000d389e35880069c4b1abc0034e238d5a001a710c6ab000d387e35480069c3b1a9c0034e1b8d06000a70cc6810005385e33f80029c2b19f40014e138cf6000a708c6770015383e2a280069c1b150c0034e0b8a82001a704c53f000d381e29e80069c0b14ec0034e038a72001a700c537000d37fe29a80069bfb14cc0034dfb8a12000a6fcc507000537de28280029beb140c0014df38a02000a6f8c487000d37be24280069bdb120c0034deb8902001a6f4c47f000d379e23e80069bcb11ec0034de388f2001a6f0c477000d377e23a80069bbb11140014ddb8886000a6ecc441000d375e21f80069bab10f40034dd38876001a6e8c439000d373e21b80069b9b10d40034dcb8866001a6e4c431000d371e20880029b8b103c0014dc3881a000a6e0c40b000536fe20480029b7b101c0014dbb880a000a6dcc007080600126dbc007080200126dac00707fe00126d9c00707fa00126d8c00707f600126d7c00707f200126d6c00307ee00026d5c00307ea00026d4c00307e600026d3c00307e200026d2c00307de00026d1c00307da00026d0c00907d6002a6cfc00907d2002a6cec00907ce002a6cdc3e3001136661f080089b2f0f7c0044d9587ae00226c9c3d5001136461c680089b1f0e2c0044d8d861a00226c5c2550009362612980049b0f09440024d85849e00126c1c24d0009360612580049aff09240024d7d843a00026bdc21b000135e610c80009aef085c0004d75842a00026b9c211001135c610780089adf08340044d6d841600226b5c209001135a607180049acf03840024d6581be00126b1c0dd0009358606d80049abf03640024d5d81ae00126adc0bf0001356605e80009aaf02ec0004d55817200026a9c07d0009354603d80049a9f01e40024d4d80ee00126a5c0750009352603980049a8f01c40024d4580b200026a1c0570001350602a80009a7f014c0004d3d80a2000269dc04f000934e602680049a6f012c0024d3580920012699c047000934c602280049a5f010c0024d2d804e0002695c025000134a60028023000d349e0028021000d3496002801f000d348e002801d000d3486002801b000d347e0028019000d347600080170005346e00080150005346600080130005345e000801100053456000800f0005344e000800d0005) (ReplayFast.packedGroup 6 0x3a445224e7fa0f22a32843ca9f153a421c73f8a8ea10f3afc52f8ec71d9e3a0e83c8a8a9d7f3afc7418e81145e421c75a8a1c9d0729047408a2314553a068438a19142e3a3c844ceb113f9421e7588eb314053ac6758908721123a0474190851d19422673789cea10f41cc4ef50859116267c217899ca1072d4c7308b54a1032e3c72f8b90a0fb222c6228f9d188d41fe83f907d1132329c3f28ca4a0ff2244652837b194d41f66529007194d3dae7b58cd12092333a7b5c8991ed633448298cce9ed73dac44e4ead99e239a4679507b99f239ac67d4eb59d66281c75a90731d12278a759ceb320f639bc756507ba0e62782737c9c91cde222403589caa0f32a0454180f7113541de446852f0cca17e283acb05037a2c1a839c9d91cf2276a838ca33146a13ec27a8e4ea0df223429786651e5541b6031805aa0d7396c72650698d261c72833c5250b0d41963b1875f1151418e246841508254186245848d1c9537666ec8e4ea0bf22643cf893d0f4141764458de51bde134282dc713112941660a288a69bff16046ff8584a0af227440b8943103d41560cd888ca0a70ed4828d0491131413e1d0889ca09b19a4267504b81e60dcc08e504990660ee444e50479116134c6f0904589ba393a821c14f02a23922820c82f0efa208281fc36306de229a81ec89b06e603bc1ab503b8972222281cc8c902f540de07580cb025e048281ac19f019605f2819c3bd034605e2818c15100b540be0cf814f018a05f2816c89906d60c6419a502b81020214724502986560ca4724502786ca0dc445350258dda1bd47275023912a1c6449e871a9bc3222c2698de1099d408676d825aa03f1c5444a501d8f36226280dc1a11c99406603480a2a02f13dc27c88a8a02b1f1c3e187c10f8a393c27884f31151404e64487c9191540463ac875d1c9d403e76d8f26a01b2254727844b1dea1c6a805c59f115140260bb88c302f5401e1b6889aa00b0d5c44d4ee59dca0d5a801cb05035a2c1a800c4fd09fe22a27ffc44f09653ff63e987cd11513fee2958e4a9fe3223c3288ff09ed7333c6688f6b106e22527fcc60d0c1222a27fbc5891222161a7fac88f0cce171431f4ff38eaa1d3c7274ff1911e152c24786691eb13fbe1e182b29fdb1f2c3e888a89fd73d2c40b4fe98e6a225a7f3c26f11253f9655c8ace9fc72c140d28b069fc3152478a4fdf912e21343818fdd8d463f6e39d89170e693f66447854b0c853f5e44d832307023f0a7eac71d11293f4e3f88fc49e5f0c5c7974fd187063f0a7e7c88d0cde11ac2e58f5c9f9b072c4474fcb877605ea7e4c54f1f8f144c2854fc59f8a226a7dac6e91f693f161aa88ff06b13e1644d83811f093a7e1c38e9e9f870d5444d4fc1909a3c243db4fbf9bbe379c26a4fbd9972399465d4fbb91d6072a7dcc6a30f653ede6448c8b0fae1f647274fb589c21dea7a3c6511e8d3ece727868f0e393ec640d893710413ebe16c88f905a93d167a2889a9cf339e44454fad97e2300a7d5cc511cc6314a7d0ccdb1f413ea677a87349f4f0c8c1ce4fa591f60e8a7d1c5fb11193e1e18b839e9f13127c2528f891f0d3d9e7b38ce49f433d9c6714f9f8f861f044544f9d8ef2225a7cdc5490a563c727ccc305114d3e5e425884311513d3633786690cea3d344464f95874a23a41ce4f939f1213527c8c8911c5238b436f4f8f911e07344738f2c9f1b2224328848f09693e2e4488e1d1c3e1b7a7c4c91109ad3e0611b8f809f0f127c25284d49f0b0c441aa4f8390c6212c33588709f031a6444c4f7f8f6a252c3dc4e279bd6389c7274f5d9eba22327bec48b088d3dee28c8e4e9ef3224c1c382709c4f22447138e2b0dbd3dde18b88989eeb16d42854f73876e0e827adc8571eb53dc644b884d1e223c846f58e4e9c4f37ac7134f6f8b2216227b6cc890692322a7b5cccf078a33427b4c75111513d9e66f8e6719c13d9629787b29ec719bc7ae4f579eae222a7b0c5cf0b9a392a7afcf09102d3d764278f5b8a5e17c27a5c7051e953d6631e89370c853d5e267891b09a13d564458669091e133a7a9c5cb0b92392a79fcf3f11113d464448651091e12ca7a7c5291c953d3644781671e593d2e3818e4a9e9322342fd89350be53d1e447865d02b6072a7a2c7e30fd6226418b83569e8737b47038e4e9e83160449485829e7f12cc48d84b09e7b37bc7274f3b866e23d419c4f2f913a054c7974e279c4e393a79cc8970e7225143994f37960a06a45834f3581aa0e0c0964f338d2a20bc3cd4f31839a223a77bcef711293cbe1d983a29e5b07244474f2b911a171442785f09e53224c79388f704dd3c9e13988929e4b171444e4f239cce0f62790c7311c421cda78fc88d10a217c278ece550b7a14442854f1b8a5a392a78cc5a90b5a3bd278bc88f03ba056c0e74f158a561602789c8970d461cc2788c739127e1cda787c897109a1be43984f0d8a923bc2785c88900d207740534f098f161e347254f07909a2272782ce1b1c961e3c3c68781113a22641d8839e9e0712dc4444f0186463bfe1e7839c9dfb0f4442e888c9deb1d0477a4efb85e20b5c77cc29d053e392277bcee30e323bd63a28e4e9de712ec4444ef18a561e342854eef8b1624942c24eed909a225a775c6931dd31f143ce4ee78dee1bec7254ee5863a1e2444c4ee3912a1c5471387189dc3)) (q (ReplayFast.packedGroup 6 0x2cfc76b50ad967a3b5a76acb3b1da9420e59b8ed29da346fc7689083166a42b45a45083a1062d5a8dfcb1f237b2c248ddcaf323732b748dbcacd236b2adc75ccaa31d8341e45484ec9947241ca83cd07f20f23b247608a59146e3ae283cd079150941fe5128ead93f62842757c98f1d5d41ee4c68eae9db33b6483d8ead19ed41ee83d8cfe9db33b6483f8ead19e941fe83d8cfc9f7b3ef465b907f19593ef67de8cc0a10b421465a907f195542167de8cbe9d533aa4659907f19513aa67de8cbc9cef39dc83e8c4e9cef3eac62d4eab9d5641f46264eab9f563162737ce6f20fa3122737cfab18a93aee75d8e6f1d262e32737d08117353aee5ce8ba69d873b0c75d8e9317153aee8408b989d872e745d24ec59d8a3b0c7498b889d8742045cb4ec5973a2e8a766cecd1d8a3a4c5c34ec5a1022e52766cb9d174139b67368ecd215a2d42766d08316bd3b5e76b8ecd215a2d3a766d08316b93b5676a8ecd215a2d32766d08316b53b4e7698ecd215a2d2a766d08316b13b2e7658ecd1d7a29747624ecba0f22a22839d0731d963b0c75d8a5aa0e741e45434eaf9d5e41cc7378eab1cee3aa484251b3863a1e0c44c51b1995e428465851af8f0e14542de9126a35b30ec1798c389f3b3e74445500b8e861cfc8058ef4a357395407c80d1018146a60ed80cd02f5469e44780f31d1942ee17690baa34b0bb444a882f2175468e729844b088d419e2c79066a02b394c02f805aa073067c06590392069418e72890629f8f39547e350319ca640c2820d0411139405e3e087c3202e40527c4cf8911153ffe44484931ffd3e0e7298f7c9cd739ac7c14e959cbe3a52778ce551de13c3672a8f0c9e033c0444e51a18b3a04ec51a8a3309d2138c85780b11111467e1aa889aa33b0e14735830707c9466e44484b5122a3bca8ccc88f1f9a23740e74e6985de39a41b783dca32f0474468811ea32b0e8c44e4fbf9f7e222a790cf21112d3cee79d88989f371e347cd4f599eb2223a8c9ce5b00fd46461d1889ca31f0e7444e518d874a22728c5c5f9111946262fa888ca30f17dc44651858be622328c1ce610cf146061598894a2ff395c342517d9cca1fd28bdc79d1131399e733885ea2f3397c35d51779cd20f728bac0a7111145ce2598888a2e312d4444516f8c7e223a8b6c63b111d45ae72d8488a2d31c6c44a51678e72225a8b2c733112d458e39d8896a2c31c5c44a515f9cae087a8aec7191129456e3738890a2b30cd444c51579caa03028aac2b51129454e15b8894a2a30aec44a514f9cc60c3a8a6c2b91129452e72e8546a293394c02d5147814222228a2c0ab1111450e0518888a2830294444513f8152222289ec259112144ee7288028a273397c12b51378676226289ac333113144ce19b8898a2630ce444c512f9cca0e3a896c357113544ae1ad889aa2530d6444d51279caa142a892c1991119448e7308212a2430984448511f84be224288ec25b1121446e1ae889aa2331e7c44c51178f42226288ac6df1121444e3d18898a2231b84448510f9cd221aa886c6e51121442e13a8892a21309b444951078e6e225a882c731112d440e40d889ca203207c44e50ff9cd621c287ec817113943ee320888ea1f31e6444c50f79042227287ac81d113943ce40c889ca1e30e7c44e50ef839e223a876c1d1111d43ae26a888a9e233c4444b50e99ca6111a873c4d911154396267888aa1c7135c44550e189a2222a86fc643111d4376269888aa1b718f444750898c72223a740c8990fc6412480e4ebd9d7a3a0451e8a3f1d1642247408a3d146628d4271888aa11322245118a271426422486cc9f7011627e2740ca231d01435e60c8ff318354356447863b125618fa869c89d109e171482b50d19112193422c8f02a19f0bdc16c4f8d911210847c650cd9566165c55a4f339e66226279ac31b1c9134c673583e49a7734ec6988f349d3b163c74e50cb9dde37fc2c98e4ea1931d5c3ad88a8a18f0d6c44d5085a10a2682740ce8114553dae7b58cd4a18b3dac6694e6f9cde2732839d07313b9430e44880351a76096a860c8950d2a1d9c38a50bf8dc6224285ec17911ae05f285dc89505e20bdc44886950e3942e65e9827f17a941b6729829520d942de5828607160d42d660c87471835360e44882591b06096a859cee105da0b72858c6690856162a857c5a50286393c72f8e4ca15b2d1c8458b44a1572c4c58a8b05160e2be44778af0a15317c444650a785aa232c16f50a584ba2242851c6690c7142861c48892a13f226411883c3066942763a1873f1151426e37c86fd1dff3bfc44e5099911202ac45e80a6a12f0b8c84ac30505bd424e44780f303b60742848c88d08e23c7a847c38701d60d7a846c865084d422e845866d1115422e4478203111a19c44454e8d911e07847e64eb78612222c747c471099d3e567ca889c9cf714bc2c04e8981e63f32743c0cf20113a4606781ed02353ace4488dd11bae1b7a75ac2c70e8e225273ac42f1ce309c44494e859ca2104a7b1cf63111939fe5e9828f17a9421e8438e7f1d0a39c475f8a631cea3ad47598e911d0e3a2473d8a43148a3a3c75b89f913ee28d451989c91396024c24e88889d6f27444f28eb713f228d44ed84bf11153ade4f989e113e2281c50d8a2314593ace7598a011d6e3a2c50b4eb59d6e3a2c75a8a1b145e) (ReplayFast.packedGroup 6 0x2ad296ec89725ba2232988c8971dea3f6c78886a126214c4e77a8fdaa623119c727530f8a4a1eec70685889fb73f6c44b530d8e8a119c883530b98de31fa984c6131c9d4c1e3508e4ea60b3b3c75e52d99cf614bc96c53039566169455a530195b62b8a97fc88d0a4616247058fa2a5fb2234291918b25f7382c2c452f99bc6393a97bc0cd02e94bd61d983a6a5e72c143098b06a02330648088c1aa5e337c46f4915ca5df03348984e01a30e380485452ed9faa37ac80f52eb82ae056472452e997ee2fea973cab30b3a2ad2972cb6f1f022dc2971c22b1c914b8661c921b18754b7e5b78ea316e14b7623491071be2461a96dc50d224d4b666e68588a5a317fc96852d78a361f1c87c5275911a180493a52d5946a28cc05880b31c994b4e8938e4aa5a3181445452cf9822308a966c05d22914b2e5b7927916e14b2607d8f2ca58f0e0488d52c5807e48da961c24722bd4b0677a9106a57f0bb416b52bd98e64aee6408c909d6b3ad472652b9a39241f47b391cb1d9e3e8475e52b78c06393a95acae315f148fe91f889aa17f42fc49c910ca56738bc8b34f3d912e222c23891071e423cf487552b181120bb416d52afa03a382488950ef911e3cb446c90eea55b2234291860123154aae7078e0323154aa6873891721b9374e8888dd322b53ece44a8ef71dea115c7d952a7883a137481d52a59dea393c3479168a547226c07992a191360dac802529f9116136c23390eaa53b22740ad929b876e43c294cc36b211d4a5e44a86951082407a944d28911354a5623690e8a5270df41af528f91121d94210928ea52313747a1528f9112116432c9172a51b226c07d8fc2a51710ac2c28dd521b94a2607d83871f854a1e1be836122354a16446852f08e2215c85452738ca249ca828c3c720a14a0e6eb8dd322e14a0644484db08a63c0a928c899248a494293fc8951082430293ec64b1fb149ee04180871c9149e67518233112949de4488373006e44f2742ce4b24ce3a1293ac527231548960b39224a4e7152c3225271a14244a2937c11d11a6048a7e8c0eb1fa149b605b80b5114d49ae417889d20a6054c8275269882e3a12933c5550aa6392a932c5572259498e0778e48a4c3378486e8dd72489497e0ff81d2a4bb15442a78e4aa4b700b480c5259818e03948ab4ded9bc637b487552579132210434a917aa4ab153c7e352539112115426d8f02a4a3226488991170d22493e28d8e4ea49b445c714901ca4971dfc3c08e4aa4933e8c4939186a44b0224912524783ba02240a681d2a48b1f143e38e4ea48711848d152419cfa2222824c3b7209243ca90fc087243d48fe89688df22353cd618c8f34a03322240f69018a47b3524726523b83fa081c4535239844e457a91bc02d010e03a489d5235913a0edc0b1904ea467199c446523182d605a4724522f912200c4913522d8456457a915c12f02663932914c0692301489e448823106ee44f2912c1ff03c2039c0e9522380be40c2824d049078a2262910c1ed018e046a90fc02f01fa44ea90ec49721d1486e1808767112948663c287871c9538560b080c702e938667098e190f65386e70d8e150f653a8e75186971121485e376827f112148564449145118a4502909cc6d18f939be6308c3d1cdd484660e8c2ca41f2fe4607520d97f2302a905cbd717d548268e18bc2a40f2ebc5e15081975e2f22841d083210148165858b20a0f32c2c59351b7a36a2bd28dfcadf15e93b4656f8afa9d733ae45674ec99d922aaa766ca9315553b4e7648aa4a38f2a4c55251c5a38a471c5ec51c5a38647145e251c3a3863b4c7668ed116ed470e8e18bb09da746f476991bf167146f68dd91bd164546ee8dc91bb161946e68da91b915ed46d68da91b715c146d675c91b515a13ae67608eb915753b067648ec1154d3b26764907915293ed63b08e631f6942be2ce813b215d480e44785550cd2126431c4f758aa61e0472a852b0a2a3dd27bec705089a394c2df846d1ef93f2672a87870b9a3f227b5c86508bd3ab64328772a0ff0c2c11e4eb187b6052275fcebf1d6141ce75f8a2720e641fc51d4ec99d7e3b247568a289f7b3ef47b551cd9f7a47328e4d1c9239948066438c96a3ff321464b51fd990e32528fdcc85192947e66338c78a3ef319c63b51f5986a39da8f9cc17185147c660a8c28a3df305c61351ed982a309a8f5cbf1180947a65f98c02a3cf2f3c5f151e597a22f8a8f1cbd117c9478675d8bba9d273a4c5dd4e6d965a39b28efcb2f1cd9470659791c0a3bb2c0c58b51db96022c5a8eccb031631475e56b8aeaa3ab2b645765087a10e2b1a8e9d08715893ac65138ec89d7f3afc75889fe9d7f27ec50a4ed999d23b6275ecce71db13b1e6748cec9d9f339c67651d1a3a22aba741d1d11559421e8e8908715613b2e7658a96a3a347447418ecf1d8e3af475f8a60a3a33b2c54d51cf9d962a6276ccceb1db13d9e66e8f669ed733347b551cd99963daa862ccc92189472e66390c49f7b328c7de51c999423ef2842cc9f210941f664e90849d53326c7544e77988639da755cc411d553eae61f8fab20fa312a7d5cfab18ad471e5e091c5a3862eb275dcb7d1d753a4e5bf8eba9d872dec7614ec596f23b12840cb751d99470e76891c321022dcc7498b84a10342045c951c3973a2e7a736cb411cd947065a18e6c9daf))) (q (q (ReplayFast.packedGroup 6 0x422448e90faa83b03b40788e48a27f44fc444541b97d20a5c5f34d4d82ea35340bd5419911a2bbc85b941795f22c3a95ed3ad25793cde44c88312225400e8018f37114d406e0cf901aa82b0a4c1db83a6a82722241768889010e496aa08c8990a324072a07c89d079e054c8ca4f5b9eb6223278fc88d08de172c78f540d8202344c017902aa1572c548558aef15f1502e3be9409a48a1eeaa03c14d20653e4e7c9888aa80b2134820502b9c9240ac89d4e8b9d164bcc72750638a9a418aa01c1e102393c8e44890a511e644729f0d3e11e45430e09e8141114d4f7e1a68e4d0fae4f7a6c1cd8321863932a00cc23192230c46408eab27ff4eb463953fd8c9e1f8488753fb813e026c0ba53f991e6454a9fbc4551c9d4fd606790f8a7e7165c7774ea3a1420e0442687bca4f349e47518890a7e3199c85453e5a7ca22629f7c7bd124a1eda9f6c36b22b14fae44c882f0efa4f929f4c64d08b245ca920c06b24814f8e1b993e29fcf3f9c79390a11ce61eca9f3c5b9106a208a9f2d17b1242444a9f1c03702354f863a38896a043408444853df9cb2393a9eec6a322fd4f6e4188822a7b3031c9ebc1ed02e94f5644882fb24ed4f4e0fa8174a6b32264725921926b14f46845918aa79f1a847f453cd8efa213441153c78efa4f1a9e5c89522a6454403182271c914f260339152a78f21347a588229ba70bb414b82d6a2b7456c6e98e2b1c9d4f1642790fca7870d8494953c195662ad409d81431c99411626d9044a77f046c6b0811c9ac705d46b18178a77b22441169120a7771f9c8944f87913a0ec47c353b99112124478153b7819a470e018923581e2046a7afc89d109e3d7a737c89d1cde0cac91a90289cdf22741db9191231a057c76e52359dba48d28faca231d7d4c9e1d99326a5733b8495f4eb9876e4602769c895269a458298fc48f21bd3abe7578aa111124c7c5078ed31fca4da475c51b1a3624ae28d6d1ad23e941ee83d91ad1cdd3aa68d88ea89f5746b47d551cf9d5e473a841d2df21054b2e75792df2596470c5e44ec5a5be3b128ddceaf259646ec5934ec3a5be3b0a8f0d2df23c13a0e7578e829d973abc7654ec9a5963abc76451d19d5e4742904d2cb1d5e4b7c90451b79d5e4b2c8db51b99d5e4b2c8dc51c5a5963abc96f91c517d54ed69658eaf1da546f675792cb23794ece9658eaf23762c829d8ceaf25963ae2760ceaf25963b0275fceaf25963afa8daceaf259646d457d51d7a3a6475a8ead1d323a947268d891c89f7b46c47de51cda3624732842d1b1210941f68d8907ca3f341ec8fc51f7a0f647da755d1ad1d5539de8d68c371ced4ebe83d8c62a75b41ec63253ab892612547254f818eda443a751cea31f0222529d4c0d322ad34d608d8d350241428e851888ea74f223c44d83691f9a44b4046808f1e694e96079889aa74703fc0808e48a7433f8c589539f911636cc2159046a73b17042e186650a5e386472592671b8639ea89fd13f117645d29cdd161127245729ccc6ff0e02392a997c82f265d4db66c28e4c9d27226c1c380fd1f85470658281bb160d3b5e96f91ad20f646c44468af11fc646fc587907916563b5c8e08ec31d262edc8f38bcb1f5a2f7c8f68bef23ea2ffc8fb8c1123f6308c8e48c311ece3aac9b68c651f4231cc8e58c81192241f29cbc89d0b8a214487e539588d23fa29c9ca3509c628ca86cc9f713f243642488888a7231df49229116a10f48648438e4aa71f223c07d81ff21d94e363498e4ea6bb32249ae8c8aa7170dcc0799389a25a240c8945387a23a4e1613c827b114d39f675182b11cfa407a9c1c06900d6407a9c0c8892282230c89f530da61a225a9bfc065034205f29bec88f21b643ec24c8f60a6f72efc4498bdf17c24de685c8bc726ef2ea45d9537597b62f7485c8ba9240d4dce8d88c83264648048e6907d26e33d9c8e58fa126d94b868c2892d2151466604481dd23313a5e74b913aa5cb19440348888a10f2264417868d2039474e75791d3210e4c5455050879d06421a83dc89b18ba46cc62f4eaf94aa033c52b51b1a362226a965d2cb1d5e4c7c444842320f54b2e448907b00763aba96fd2df112a4b2c9728890a35b30ec61c936f235a4b84448536fa67e22229b6ccef1db14a969528894a6d703cc1c0835ea6d343345475367805a0dac9b2c0cd02354d8e04492bea6c303c49ab535f807a00ac89d535d8fba1f6c7275339a6721eea9adc2ed05c14d66345901ca6af00b489d4dcd9b9a37548704dbd9b7a36ec8725355a1d6372c87252b39c464aca9a9c88909ba1074953891322e14d4626f84e111514a9e9538888a69f22547518459203d4d3648a8fd4a69738ac7129160a693222c26d846521d54d1e1c1835ea68b11ac7c150078fca401c44c534384564d06122915ea67f4cfc3b782fd11214cfe3b58894a67b00c489d533b911611c47ab53399c461eca99bc4e709ca22a299ac89b01e64cce1b5912ca663163c291858a9acf359c726532f8efa440a996c84d26214cae23885fca6530a147265327879e0e9a966c06f25994b2644781ff25914c962c78e4ea64732446498f6d18f631fa990cde71bbe4382839cc7f19193a2e582860f160d3afe75f8e8b20e54c7e83d80391d5d4c765ed931b97662f1a98ccab30b562ad298bcc890fba322a699d1751a66450a98acab3026e) (ReplayFast.packedGroup 6 0x53487650ad8b3a160a76ad1d11da939b68e891dd15fe39b458991e11652479c8568fad28ea47b45e5943317be47ec5f794ad2361420e8e89082aa77474485651dfa3a2477aa9cd1d11cd948268e89208a38b47448e25537926243daa9ac82526a154ce82890f6aa630224444552f875a45daa96c529235d54ae44d83112a530dac895552783b6497aa92c8890eca10848b95523913a20d437c9102a57b0e1c7e251e997662f34a9091e317de47a45ff91ed182250cc61191fb28ae4af48d85521979a4deaa8fc0cd03b64bac0318174aa3b123c3268644aa3742d46045301962642ac85b9300a7a33cc47dd93d0aa330f0c0ba5517a0a220c40ba51b3a366226aa6dc42d29b55456a83836920bd542644d837301e644b2a85d50b128e542297fc88d25fe246497e5513956616bc55a55119fc62c3aa87c89b06e64992a86c3af22ed542e387870d21f15426387870d2039541e1ba90071121540e3d989470f6948068e88c7b1da22c3c5928ed517662f1c5ed8bed17f6303460f93af25be320490091bf240a420c903920b241a48446388c7f2a055416337852f0bf9540e649907d1f7a3d9c9828fa1218a3aa46468c8f202631ac90953df9912322c3ec93dea6532f4c5ea8e7f2651540641793cca58f226c96388db1fad53fe68e8d171df153f62c58589293e428488454fb9b6636dc95254f98c8e194c45454f7a9d63a1a9fbd3f7112953d672f8e4ea9e7225c77a949908d23c42a78d4d120093bde23690e4a7ef4fdc77b54ef885a5242a4dc8950e82526aa76c89b06e603cc80254d99b4a36a42a485130a5253627bcc8931db63de2a75c1a3033a229aa74c4632345539e5e9902517a9539628b86010b1e452aa71c52d224d538644e949d21f9537e444948f121a494a8e8cb3303e22cc28fcd1f923a2537455451d1a3a22b02a6ecab3156a238c55053df99124f7c64554db892a49a2a6cd21925a5535e14992bea9ab226428e869529a743e44a3901ca9a34e94932888ea99f19bc44554cd8f8e225492284551ded532e828882f22a5532627484ef1c9d531ea398fc2a98b02247d754c3829e0c9c9d454c180d207b4a5fc175229b23940b95233a1420e043dd4f8fa116074c7c7814d2465360623893549aff35fc6c0914c9dbf2224724927b1dbd52f6120915e9f4f16c42dc85bb111a22741e782931f4d52ee44e8edd25354b1e19192c6a97322648bd893b222d3cbe797889ca96f125c24c8e4aa96b04d409888a6a967113c87454b1912e44144a091649a8f393480d80671a97352c6a78d47232552be55e90cd295552b65ff8c9118223204611945727fd52ae5478ecd157a2afc98a8aa1238d52a6447808903c23eee4478fbb1e6145768ae939b294f0bcc448525f829a497aa52c667091e43aaa51c8970e063c4a7b4c74b1ed152867ce82d8a93f10bc445549d8e0e225aa4dc6931da5526644b8ef51c9e1a848b1549785de229aa4ac88f03ba02247e6549385d20b7aa47d48f111152463378e7aa91f115426d903aa71b2264417924527224fac28c938ca91b0c94193944ca91705eca44c8c902f9521e0338e4ca90b10547795483960a06dc5835151912a45344649150a9030f048bb51d98cce42228eed1dd23b22c145838afd15e223bc577547fa052463aa3ec89910624072a3dd1711bce45caa3cc1dd1d77056c0e94ec59116288c86c8ebea75b2f4c5ea90b90de622426ebcdd71b9e438a9c3c891207e4e1a8d6d1ad275939de73b93aca3ef39dc8fb4ed59daa3b12741ce83158147e68e88ac2a75b4eb48fc52dfa75a31d2761cec325be3aec5de54779d862ee2a3acec3176d3aae6198eaaa89b0234a265473a142226aa38c49111153f9e24d888a9e533ca47f3546f91261eec3db87f11ce609b2a22cdb1288945fe34f917ea7234e4444c5087a10e22629a5c1dd011203ec92f534385224d0aa31c76528c548a644a83c324514c7e4478669263d4e7e6d8939ea7174e2c44d532fa65e22727e8cfd1113549f693e888ea69b16dc228921c9c5742841ae4eeb9dd62262785c88905da3c2a831c42d20c54f7e1a793dea7374e6c44a5361810a4d82712ce25112a38ac9a6934aa17f42fc4485053a0a61ffc8274ea7a4823a9aa36d279110208e2766d1cf1d994b86970888ca8d7213487b546990a243d2a33c325064e3922a32c89d205243c2a31c45928bd5186417889ca8bf1a54420871ea8bb1a54448545b913a1be4426932ea8b30da48965341864a4d02a2bcc311d555116a228898a8ab225c37d846d1e21514e1bc9176a8a3077c0ea88a6a89f225c37c8851220d51360478e48a8971be444e5449811202b2a23c889011245d2a22d2450a3645eaa21c7c50d421edaa20d3391c9d50fe9c291209f07113c7c1543d9baa372c2c5543b8a3e4b6aa1cc1dd02f150de18f83211c9150d60469148a86746b48fb507ba84a41ec4534d499d824ec47f29315154150b6a168897216a22526a3cd471a9205e27d5cc1f275f4ebc6178faa9a9f353c6a981789a97352c6a88178a8632224781890d20754c962c99324a85f170c2e08e4aa85b30641668c1aa857349c69292d511124e4c4455429907a443aa13c471112d41ee5e9907b17a945fe925868722fd50965ea8bd30512224a83dc28d11254846908907aa8472eac3678ba8a84331ac637541f911e)) (q (ReplayFast.packedGroup 6 0x436489b91baa3d73ba48f54fad9dd23eb2764d0d91d91482686c9137241146de86c9137236d46e686c913723714ed686c93b4a37b436489b91bca767436489b93b2a763436489b93b09d8343647604ebfa1b23afa7f2d1371fc946d689b90d92369475e89b91d6a3a744dc8e98ad715d93d9eac88f669f4356447d055cf9dd22fb2ae6d13715a9572e89b8ad29b133ba45f74d37a24234dc6c4901aa52f1d9494b55c9819a0ecc19e55c188b219348688dd122e54346448864d21a257048cd518d913a463447690f0ab8f14947079550ab8b14943e39550a87f525ca1f52b78c024adaae1c4590c9a224424790451de64344ae0c03b2b7f4cfc89e55bd819a0ecc8ac55bb91220bc493b51c5a26e3ba486c8bbf23894dc6ac891cd26e156e67f18aee9bef37dc6fd901c9cc3398445355b796222b6c8df55b5819e52e2ad9c82f00d22252ad8c1b3114d41e683c8ed4ab5f0ddc08d5519819254626b4cd8b1ad23932ad6cd6502f956ae0669518ab23225c66b885919b13ba65f38ee917ce225c37e8be89dd3225414b8be8ab3f2bfc85555a3a4ce19a432251e59e06243c779541b891e222a8eac60703562232abec1bb036e393279cc8950d1e55c289bcac91c3a2b2aa39c89b06e648fa9d0c88d15e22bf49d04e1d82ba223c2e381551119559e8d994f0aadf022417882d69f0f22741498f86aadb55b4ab78890a42f2f4c90b8bd4a5934b24ab3889caadb225485382df11120bccab65565913a55948c752c9a592225470e86f9112d3876ac0888aa5c7486c448553d98fe307ca9e52c991364b24ab3889ca5934b249718e1d1c5a225c3508db71b664fbc9228899180e388460d947319b244dc7ce91631e721be440a87030bde2fdc6618af12afa3b148e791f902aa2b2456a91d51b6e36cc9228c6b11321f5ca0d8c2b1f6e31ec2dc8f6115b63f8c1e18ae723b62bf458991df23ca394444c808d038e568c79a88912b3e44b28f2cb1b165254ec76191e506d23ba4ac851e597aa2ea4a3a8bbf23ca2f2c7d68bdf23da2fbca198bff23f63044611945727fe32046488c99236155f6447808f011a3cd499a5137a59244dc9718e2d112e1a846db8db327de49146358899180e506c6158bd51c42306ca398155159233647db8c7b05be0ba45d4956723ea330c8e791f915aa475487b86f90e062fdcabe85b90b8a3d8456d8af11ca23f8c5738afd177e476c58991df193247848f38fad23da50cc8fd91b1192232049ff9457184630445ff8bef17be2f2ca3a953b16522c6c0468f35266955f644b86a1259236dc6d993ef248a2264447808f011a3cd499a54af84ca448289bc80d2b02222a971d49d2b02222a964c8970d423884964949d22c63e747d74f3b8cd24df2964ce1d112e1a846db8db327de491444c87d71c4251cc0aa8ea111220b547ce91631e721c0c73c92c91ec2394483683c32b3e3cec79a80c925c644da964d0d928e6225c3508e2105aa3e7479c85ef15e2458c37c8bf71d42559c6618ba91b6e36cc9f7924518d6301ca0d8c2b183605545648cd91f6e31ec4478b1d25922a849b18889141a47d48e791f915522b54a5791d515a62ba48ee8afd2a724e848f08b292a7651d44458a2319324e4c8f493b51daa2c947148fe526d255f2ad4c6691115569e01a827d1e4556466db8db32b21569601a90209e7738b471093ef1d2a1f5c79d8898ab4722641188ea106d2023c79a9136ab434ffc640558b9b6e36cc92287d711320da4ac5559fa00e0dacacec8990f8a444a931c0f524c5566e81c958eab33481cacbd2052105565679a93a32259564e9069210ab2349143eb889904620f0c89a558fa0363934033817cab1b22643e293e49dd3033c0668ee89c5b387c71693eeab170ec41188317226d3ba67748898ab132b6c7f18ae3282d55f686c947302aa2b2472f957d1fca2acc55a88e315424f04a158a232761561e1d9817aab0b0334ac14e2f862e0ecc9774e219c4238bc9f74f3b9e6a3ceaac1c1ed26fd560644b86a127de38bc7ed557faa0e44a2abed57d0d42225aabec89b27de36dc6d992451132224c8fa91c7154203ac95e557b85420b528d5c0c9235555e699f82deaaef43644458a2327263b0282ad01b20a947d68fa90d9a1b2222a714cae515f2544270ece1d1c524fbaabad33f1e0555cea3a8bcaaae322543b2956caadf225416f90a70ece2224ab6c45920b555ae1d883171f0e23b48c65567aace4fbc44d8db71b6649143eb889907660c5c977c89906d64bbaab4c0cd2981559e3508896aacb240482755638b6a16dc7255473a8e64fbc3508896aabb3b6c0d893849c47556444d5473911a14bc99c9473113636cc6db92451c5e388c44c955d0b8a223c0798fc4aac3225416c82d50ece52747ea555d9136227418b8fc32aba22742e383b321e20a847ed888aaabb223c08080ff1df20eccaae555f91360c5c951555d82ba43c2aadc4710e795566079955786e644a292fc0fb24bd5556920806922c1554e334888e9a5f00d4697811eaaa31ee449f87baaa9f033c066901caa9b37a4811554b860a0b9c16c554981ea03bc77c55478a32417a942c88d0cde4a12a07c89d0646503aaa2c88f03b6223c0ad8e88a92f0b94a4b5235805a48d2aa1c88f0c9a4352aa0c88f0b724352a9fced5161e2c92a9ed3af18dd54dea9b90fca95b) (q (ReplayFast.packedGroup 6 0x549a9d9d3b321055bf65e58bdeadf719543248f9eadf32c145839075036650fab28d65119115bde3e78c8aa6e350cc6119370adeb19942d886449a6f53acb3f4d97961e41e2b64d6c91c51363e6c7889106ee5a840a98d97079634dca1f81e72b0d5bce6038c0caddb5bb444851799dea49148bc8e4eab873d84a804ed59112571476a95c2abbf222c6d995deade3393c72f901aaddf0a4c7504ed59082526a8ddd1bb1da94fa69f48888a95b223c0ed94aca693222c2388857269243ac9aa92452aa21ef429386a120895bb614982e9295d5bae5fe8c0718195ba66038c10adcf223c0ed815b21d95b961768ee105ad5b8e233916aadc310b47a9520195e24802b6fc5a32015577644590452bba411a9e7c857256e3bd49e752f787664bdab6ed4572db731ec44c8c6920264aea87fc67321fd518eae28ef528c55b663a29168adaf3f947685205a36e3f8c90256d58526524ab69c42d0b013ff626f904509c214947fe9550ada3308c60f9457275e4ffc6378c8118fe324464690d9a0fa3aa486c51798d421a4c8bc52e1911a215c238866f0a5e4b82b67c1211176047aa55d4ab2b95573e5ee95cead9b123cb1f56cb8cca507ab64d6bd161d5b1e1788262acdb4114830903aa63b4c74b3656c5a75e3244982cc6f20fa31fc7de8c8d1ece4c12873c42b21cd5a967f296a515695a4e51a8a332d264b528ecd4b723b152cea598e4aad8737546e58582ad83397499456bfa6a24792b5ed0b715e15a9654796a4ad635ac4841506b9912322c7db834f069a41aab5dce5f299149be9378123019e4072b5cd07124115076a0e8fccad6f28344448a8f1116288c9c99136a49f493c82f5511aa222232b5ad2df19015ace0eb81d2ad6359dc90256af975622444498bbf217258d26e8cdd122e53a3644780891d195ab65e396969ae735cc8a256ab9fce022484456a9a8323f8c58755af806e56bab53c12b15415a967f2913723422acab15d62b11115a8e594953aad430bbcb2b5587819a561ab15c891006e58aab4fcabd2b955a769818e8aa77b09dc9de569ba9d605e29d4c0c727515a668578ab4ad2f2f6cae75695806e500ab49ce5d29915a4674d9244ad1f057cb46c1631c915a2e0fe9122ad1351d476a8ee8ad0f06040be513984ee44e2b42c75d27bd5a0e2e195f0ad032fd47745651aca2322aa00cbdf23da3624a198bff23f63044a00567f82ee23440bc567d9fca2b92b3dc88b14464e4c8da5679829a46a2b3bcfe5237d59d65e98bd5275a1bbc4544fa1a8322c3c7f291c127814c169828ea9218b43147d05599ab32482ab39cbb5178d59c65e38c0d2cdf2f6cb36d5cf17f559ae5e9828517a94dd69ba95ceabdf20bcaf756698856160ab33d2d92881599692287b8acc72acc55a93c11cb65792a0ccae528315006a0091b0a76f076c9db55b78062046aa0ccaef28322be4adb5661981a3eaab2fcb251da959767f28ae515f14296448803504fa4292b2dca0d1112222c5119393236d4dc6a2b91fb27fe3204648907d26e1447e88f8890acb305341dd81a3235150fea1f8890acaf07bca865655a63a573a88fd121117e447aa1bc899076603341bb943722b146f68de9082a8834c3ca2056539cf23e4a95dd1fb27fe4aec8d85651869a0d3c726564f8d2a20bc976564d99121f24645564b88ce3c42b24c02f2275591e0f983032a19591616b82d91df2590e1359356ac83392c9a6c46d269958fe33490a3125e436a904d209238a482cb1ed0b9175156f6ade8898ac770bd48bb5639879658de1d59190ac6b481c90556338d124f72b18c42b262158be6f08e4eac5b1d149cd562b91220bc489e5629875e229aac8d5911131589e0fc9246ac4b0b647d7915caad72274149956aa3ab2c148ea8b069ad73cb46b58fccac331a84b0c53459ea64d12b11c84321ed588620d84dd233534de0d1819d1122525c69b561f8b9214a4893561d9f3a429ab0dce9d1c9e10ac86556198fae1ed2b0bc6a11fb5585644795632a85584e0fd81d521d95846822919aac1f1a5482d5395912e1d149ca56078b86581ab06c5250fb25542781d0512bcd57ce55095f29ba33744781560b9c3a17147e681db111d4c765df889311222eac85c931cac134cfc16b560788de52cab02c1f103b6437aaf9d3b52be5580e77a845520455806247888a9bb7376c72555ffa67e0b62afec1f903a557ee8429370a52f116494b55f98eca1a5488855f7a48205f2afac08f25d543667de90c521b14be60af95daaa031be4a8052fda5fa41dc99c92f9215157ce7f29369226d4dd65df8893176a2f1c9ba50ff8eee43faaf8c44f268957be34a901eabdb22646d88db50a364e42af5c8990d265672af4d5c52bcf526c9fb55e58b3a169472754c3818e530aaf1cb052afa2c1aaf0c88b293657149fb95dfa08a4e7c21595dd922e439aaedc0c722ad57666e58dd50b094a6e44e82932535575e72d8e4eabab3bd438f5591819a5642adfd1e52b7e3c0aae9c6f9112d574699f94afa95e0b7a965c88f03ae07e48764d498f9e1f5445450d99ece3e8498251e988e2215ca5851cba3963e82ac8d051105e4562774cee92b2247a2900d5911dd2480289bd13721b23522736cee92b2239b276bcee92b223b5a9b9d59126e53abe86c91371d5d46c6ac891b0a4173ba490551d1a26e43648e892caa377) (ReplayFast.packedGroup 6 0x557ca76965f253631a45d494772d015db644d838111253aae60f8eaaaed71f7c3e09112aed3223c0ff94acada719a4b6954a9911e03cca545767a00a4a84a83950aaecb51dc5e557638066465a6f7cdef1f255d866108eaaaebf42bc8cb536198d22ad47f2972b2a7651d45e58bdf2b9a47bca1996db28ae308c6098bfb2d2e2f1c5d9965f163618d49b0949f1ddd5d7661194752e723042b60d6c129cd5d6e0f68ab3156a042c9bf90aeaeb307dca974fa3911a148c3008fa2aa9b55348c24d93911a1994297971910ae499c73d8dbb1b255d5e44780f31d855a367cf88a90fbe4462b68c6650aaa10b473d52d3a4ce4b4a893ce532e22499c72580cf224d5ba64268efd1ee534de17582ad05c634dab15cfe320f25adc8df4e09aa0e0dcc1b59113203a38248ad55c9a48a492c3dd56f98cca107496c92652a1e5786a839110adb31154b6c5001946a400451955d1a48a393ca1fce052971570622a87450e3d530e07794c29dab3bd439287271da95b76a1996dc9dc72efc4498bb52e4a2f1c5d490b92d2d434607981db02b644b40ba95072a9d3b562929502ae9f226cadd974ea95f4efc72656ed8d1a4f72a1ac5b1256e17aaba7c89b2e9e50d4449889106e642841c096ed295e46cc4458ed5112d52be44883732dda0e1c444845910824284a84912d24ca5524b0094af21a20bcc8ae8def203e3b8cae08e4f0d1a50fc44551b18a1e449aa1ac897113622441b988932dda2fd45df90b917562a3c76591f923a62b6c57391dd23ea3b341c38aa1238e572c5718aff215647848f38fad0702404c63d88892e9e326485090b5286a46cc18b8c6911165adc24786692e5646c4662882f07325744af05435a86a054c85a88930702404c44883732dda2fd463d96a1070a0df4b7c90b9177e2b6c6158c9917565424896926516365524b5194af2ea65724a3a82f3293631a45e5908317be47acae6962b1fca47bc578972b237e50ccb2f959723f62eccb579207178e573cb7496eb2da150d656d8ae311260e1c1c0889121722efc5d590a1111a2bbcb8c88570cca14bc57c95031f421a8ca9d926728ea4b6473d8bcb17be58ac8d992fd286a50baa5dc669111a41bc29792d9109e1194a20562ba142224c1c08857070e14bca81838506fa224464c83732a1244b481e8b1b01ea5524b1594bb25865a32baac8570cca14bca79950325b21a8c933543f8c9a19a498f8dff085a558a6c9d24b285e4bf2a5dc89311225a8485c8bbf17563314a5d8f9521e22fd46c983b32b9a50fc63497271fca5cacb2f8bb3178e5a5c5fd8c1323e65d546038c0caeab30948fb96db1d56307c85a8896aea7414441790f0aea314bc99c574f9136223caa2889b112253b4194832b28995d36046808f20525422ba5cecf1d795d2644785b10cca437ab44cc692d115d1e3509502a5eb5134b7f4d8f8cd25782ae4c1532b92363c97a562ba1421df4ae2884d105e22441b986650a5e4b64a2188932c565524a5796ed05e64fda956c44f203d5a6e17a809b2d353e8e7d1891925595d1651a94c914655d0e2cc859b11515d0644595d921cd5cfe2878e4ea86b10b444553e991121d9420b93e8ad0f5a1ca1a573d8c9a4c7ab9dcebf238d5ce65e5973797be5732b9acc0724195a7677c8efe9ee70a4c7b94fa1ad523e845878fe51cbe5a728d8cc2b217254eca3a8bcb17be57348f7943323f646c46488c8127fe515cb748c22ae6700dc1789142ae630edc0348178ae5f565c840572d946a49b45195637879258dab91cba92e4956665508daf2606539c8dc9598a42f2a8454796972e4a485cb359722ae572b6c5718ed12d515ca66098c22ae4f2acc09f8ab4ae4b4204ae78bbf240d5c8eb3191b92b2d5c8656d91b92b2e56e49d9571f91163f9cb1f571d8e8a459a9c2cdc3285d5576aae81af2709420e6da8daf27ed581e2499606ab632c1458390752b615a66b4c8ab2aa7b54f464651eb9566579455a53459b56368c9a2551f9a36344ca8f4ec3911e056ca4a54d99b5a1724a6c517f9b4e36ac8bf540d9a2e3454a0651dfa3be3b0aa9cd5391d8547868ef91e09d8f54e48f04f679ece3b1a767cf671d9d36266c491ea9ad3362460055cd9b122ffa741ce832b9947e68fc95ccaa772caca9d55cb957e572ab44d689111955867d79560acdb59b44445595ab2a226a8ecd1d9111d51fea3f889cad9b5b3444753a9829e4ea2af7d5ef11295886b108888ac7f58fc447564fac9e2252b1cd6391139569ead38890aab3556444d54fb9b7253eaa85d50b1131536e2aa94daa8334af444d54a5a94a222aa22cdb528894d1e18880eb06d64d1a9a5c14d26955a861bc96a0a52f4a5c44a51e5a3ca2222717ce2f113150ee2a4943aa6870c549a152558b821e042969254ad935b24a0c4d539aa635a2714ce29283148169029082a4ff0bb493f571ba75e483c60f53138f624c4ab8cc88d0b8611bc3328f5aad132bc49d08e2916522c94a9d9688ae2f10ac86e5715876e5302b89c52d27e15c460b1805f02e95c3e13290a6a2bf021c465927b1df2457c13482dead7728d451996bb25a95c3682883b321822262b85c29305da0b5a6a4cd4919154fc6446847127e137ceaa88df320bd5c261d990f0ae0f308c6038c10ae0b222480b924508aa4792b81c23f22bd5c063339354a8531da4a1456ff81ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4b6497e942f085a222abb8c32b06525dc27d0d74f0d2a226c8508fa1112e5784444977b1d9e0a4c0a983b72dd24a6cba9877d2b8a4344a38941b2a89434644588890eca225cae095811c9e4d4c953924121a2554caef4ecf9d9e222ab40c41724953b3e44d90a12e9e3e8444b8c072bc22224bbd929702a61a543b296d917ea3b3caa492a1225a31a4a83837317525a0444492970eca1a54417877d2bde0e54a4d95c52bd2553c9209045083a05d486881f1111e123c8cd568195b62a3c7658aa1155247d48e395cb14465adcb958a8f1d9647e45508aa9141a47d48e395cb15d22b8c57f90ab2a7651d48e991dd23c222249c98fe3202631ec64c90b518563314b408ee92c5641e457891b92d065b4442b852f23d6492c99c4ecf9856225c6038a0d1112054c34a87652db242d4ba98a8f1d9647e45508aa923ea471cae58ae9252e2b6c5718aff2156474c8ee949b23d63f94b95953b23be2efc9c98fe317ea404c63d8c99144646e483c94771796478c9bd8fad2b9a47b46088c2328ae39dc8fd94250efa5714af494e71d9e2ea4a76888f2c02363a767cc99151e2ecc5e3969717f6303460f93af25be3204648907d1f7a3b3c75e90c51d52323463f8c6f18e231a4908955f241a2c6cacc5425998a46341d996daaef7226c1c08892a923054ca0a55e19f422a84af08c7b2922224c445889b070a0df444b87451cb6326480990b5180e2a3c7658aa92e9e1a548fc91d308ce3c447ce90a7177e552414992a1225a2fd4b168c6906e60dc456d8ba902a62b9cbbd81ed284a4ca4a759035019640248289554aef75dec8538695105e0e54ab0955527b2457abbdd77b15c6572c8e38a231d7d524644d8fa111260df41c294910526535c84b915f01de05a4896837103da0edc03494eb2ef95246445889b2e9e3e84af08bbf17ea428444b8c071932224c1c2837d202631eca5490b5151e3b2c5508aa90d2a47e48e981ed02a65244aa492a1225a31a4a83837306e22ea4bad8c690cd22fd480990b50d2a210494b92d729ce5dd4426877d1e6e4f9c928976b1e661f0c43088630bd2179c2f08e9b203e4e6c832900b23055dd65478ecb23f22a8455491f5238e572c5748fe31856474c66296392e5a5dd458d8e6d15ca288c757575b95b65d6c573969f15c6453c0f6942529ce53ac72e87c726524dfc032977727e9453ebbd882f072a21343be95c52b023cccaa78e4f1d0e05d472c94eb2036555418282e72a960a043a3914ea923226cba78fa12bc22efc5fa90a1112e301c64c8893070a0df48098c7b216a2a3c7658aa1155230ac8fc91d3214e5c3c7ce830517a6288c75f91c72b962ba48ee949115422a3c44d90a12e9e3e84af08897180e224c8538a231d7e471c7ce81532ea652a43348bbf17ea31ec34a92971eea4d3450796f92d4a5aa4426877d1cd657149f3949910c2480416b927f217617a4bb388db29a25b7c2c256a9951e3b2c8fc8aa9214e288c75f91c72b962ba45728aff2156283c8e991dd2e1e2f4c18281532ea63f8c0f6889b070a0df464c9013295242d4615974f198a4634b1c83b3075e05c4b9688a718d25c9c8da96a92a76477cb4482d72e6649fc85d8ba90bd239b476a9766a9232b6c571949108565b1c5d49627109a5dcab13cfe302a62a3c76591f923a633148c6963907660ebc4538c691cda2c6c0799626a923429c1828f9d02a65d4c0f694a90cd20e141be9013112e42d4603869521425244426877d1cd65714a4c977f1f3a42848af8fe701de4be486e85312d855dfe16b876705ea42ec9c194eb2eaa561c0be94f12ed6553c2c287e12015524656d8ae315fe42ac853830502a60e141be8cc5231a58e41d788a72e4e3f94b95953b23be5242b16c8412c595df6063817ea29f024c8a7577b9fc630ac66296392ef339b4bba8b1aaeef4144b3f57758112491caa581f9114d5dce3be95c526215b1e1b996c69dab03cc58d56bda0f25af48dd56f9908210ac2168e4b249658ccae28fb30d8645e2900d0a11f3a39ac3be915f1fce03bc86e92a1225a13b427595071f3e3cdaa48d70f17a6479c7d691ed214e0c1457194a90cd20e141be8c9918f630ac850968905ae0bd41789003175251d45e58bdf2b9a304461194571cee5b6c1b5955f29e22c6ca489200ad133264615808922be3f9c58d80ef207a3adc9508ba92d11578644d838111253bde334855324ce52dc77b56c7806e5b1a6c9d26322595d561b2950729d6553c0be5771911e5134aa24fa1913642844468fa12ee2226c1c08892aee314bc44b88572a061a8c445888d250a5d5cb68942eac5b115cb16515ba5da456c7ea576d8e8a112c9cd4fa19f42225c970888a9f432a3c7658aa1155247d48e395cb111a2bbc8fc8ae915fa4c048e991dd11362224ba78adb15c62be47d0953b23be5db4446852f0eca1a548508897180e42d442b95030d421a8cbb88897111a14bc42b95030d4642d4603901318f620bcb4086652c0e499c96c97551b2638749ce942f2ea63944aa48ef9200a40f4af05771ab825dc433296072df2223444b88572c0e4e74baa56f9a4ce5d54b7c85891c3a1714727929b1c163f5476a9184aee3215c297901318f65514b409471299e502cbb7cdb12bbd5d5644b888d0a5e215ca8186a324ce19947ad92ff0e5e5d52b40ccc5193230ac4478b1d02b6) (ReplayFast.packedGroup 6 0x22643f194d4aecf43746f096909a97406c6a58e4ca403213482b50e3a1c6247c87051ab9c92410c8d55469913a1714a3457778ec65dda87cd0f911314dc65d99521179a57348f18c111b1247cc9b853d3a29a4f4aa4cd27b05b9501644e86f9280943e628c90f91c1a159ab54c0eb1f855dde430882d221d453e45394eb03d205e28cec3d3040e4672757cf13296d41962dc95009e6f3e74788552981d654a2b20cee72c815dd60dc81b51c9958de1919636a5af326483e5189a30a4624499888ca02b058c80a575b913214643e39118aefb0c1c16c50bf8dee224423886671dce52dc20c8ecf2bd237b46e18e71204a42fa8afcded1c9d551e44b88571132495423886671e2652dcaa34de79b864442aa3c89708e24d5442b8899261a551aaccc32b2b323be26ebc941113222443f1901d27ca416c28992411dce394420c8e49222244548a48dc31cf2438c6eb8de72489498637b889911221f8c80e93e50a263b9ca5b8419222244546e19260ab3300fc91b4ebd81d644a48138115033a40226a5c0651a95551e92295471e79380e7018e0f2309441623691049b1f361480d568398225a8cb9c4ee987564022a08d41122b55a463e087c32d2157a6a4f90e4aaaf03acaab55539ce639c2878c2af054a43c2a0bcae3282e597a868c373211d591e1b796469d9f199c7474ea99e124f726dfc7e722354b6e29092da9d270e1c7498dbf1f855bdeb7b8c88a18b324483e8fbd2e9643147548c8d18fe31bc9d78c1f180e30326dfc0f91c9153c67ce9310a43f00fc90f577b834a460a6fbc6f9112d386e87a894b21e543ee8b6891f21f555f6587953aa9eb183ca7a957cae27223442b9712ae7351d4b9c547f91321f1c703905ea86b36c428d94349bf3222420e84dd22e14fa6444849527d14f8627180aca28300dc1789140a49349244464ddd913637741c38892a143428444d53d1911e078474680891c3a4f42ab8c9412ae1571e5ef8d88acb72834444888b1446596c9c99385ab2e42dcb90513386d6076c8994e179c2e4e12b52d3511f25377644687f11bba5a94b68888aad4b2234b5295c71bba17047738896a6c351748884ddd91365a94ae38ddd1c3a4d843f8888d0a5e223c07993e1299e39ec0ed8fcd1116023c046842d1bf2227415097712e9a557ca32947f200a224442d95071c36392c44c90510d2a37da6fcc6ff1ea54f8644d888f01e6571c70e93e11136223c07995c71c3a5a949b08e8d111237e46ee87f1111a14bc0ed8fcd011e0234bbd82a1102a5dc4ba6947f29e2224442d95070d2a1d9470d8e4b1b8e36fabbdc89d0df2225a9f0c89906d6076c7e6808f011a3cd49f04dbf9b7e4442af0c317254134de0e2808f28fd5b860f693e2ab8f222c9428896aebf223429792d9255742a48c58de3255544ce0668120ac334bcc97fd1c12d3141de2168ee69e574ca472d94e6a6c3224c1c0889aad4b223444b96a51136215c2979463214222749b086650b8a3cacb8c907728b6378c44c836b1f72033497f4fb98aaa499c7848fb8a5ff2234297885725b24bfc9558e4f236658648995361913a226c850888d0a5e215c44780f326c23874b058e8d299e2224445947108e24614baf91b30f664ce4ae386a32dc15d7e95094ed1132224441786950efa510c3b295c12b8a577a9b0d28511155b86b7095dcadf35be49fb55dfabbe393ab56c893177e42e4b5656a591360e044494d739dea168c84e53e1913603cc896569b8b8a440ab7cc68f1da556464179590a6cb07b49b252ab8f764ce49558e4e9f670c648965671976659c2bbcc36b019a0f0c19e4ed990c2193c87d563b877e58ea7b3cf671db1591672c85a5028d518eba78899062e0dacade52fd827e448ab62d69728ae2fec9ff8c0d1902307cb624fa1a0a220d48c64fa3911a19942d88fa2ae9f226cba783871125542eae09244a4ff210493f90bb0bd2542aba7d74f113642847d0890306a60d4497e889711260df41c2946311260e141be90b52ee24bf40a989032026326418b8c6918f60d441a9832b06522a3c7658aa1155230ac34a90a123f2474c93d81ed2e165914aa5888b1446301c5fa876705ea0bc43348ebf29d62ea48e395cb15d24774bbc889306fa4bf4194832b24f6552c1c283532c8a0bd4a75876711165c2c0f690a12366240cae2977106a20c5c34a88411eea4d3494b962d24fe42ec7d993832df217a492b87c92d360e441cb8ef927c200b44538d73232d5a6ebb8832b06a6222c334832924f6428416a8f9d04d64d5c81490311cf24d546e694b70b061e9c789577995b62b8c57f90ab23c25de41cc83911df23314804967f2d3600b49ab80cb248201945079197293e53ec8b493292d4a2efc3a28ed123ce57947d6858326c214bc76b577986560ca493d83532c8a0bc45d4837d2a960e1417a94eb2e162fd46038fe302a6326418b8c69120631ec6158a8f1d9647e48e982d52e1e09ac5e99357177e40a402f967f07260eac6629778a8c7222c44491b32b8a5dc41958669091e577cae2815328c65d7c14983b72dd234dc16f8f9d26215d7e77a86690eca054c34a95e72db2408c8288839107a393c8bc92411cbe1ba471686eb2cfe3bf442981a1034a406c93588a926a23be4324918300565d7a97ec90323664284446852f112e215ca8186a32ee21994b8c92671cf6)) (q (ReplayFast.packedGroup 6 0x2272bf9ce5d21ad54d64159534afe320e441e88a89d031a5474057ef9aee49ea6edc7c71ee2377c922510ba6aa393a793c8931e4e23048855163a7463f0a70dce1b11393bb677691629bf737ec6ed4d37811a34dabf6c89106e600dc17d9021277e4f5411392629e773cec4474fb58e921dd47da57eb819e14540bd57e98a3e143c96957e791320f0c44c822b20595f96295978b0f2a1eeaafdcc8d198657eabf1c42d11155f8618b9298a9030dc4a4057df80c605440ba57dd8bae174c8f257db83fe422c9be888aafb303341e1914d2b555f1e0d097c6afaf225403494c1230249e4aa74eb5983650b475a57d5860e0b7abe9c51927214136445842d09324132be8c5b9106244026b3cd351acd5f3e1139180af9b14a42fe57cb8212041c8a157c980ce05dabe3c06702e552f611194bca79322541de82c927913c8e1b98f22af8b054ca75817aaf87226c93197b0a8d351a444e57c19c3a17142dc903511195a561b99694af7f226428e88312499415682a888ca8d351a44a49396af7b16e49b9c83122055a6e44e884f2d35508666192df280a50849b9555d9db65574bddc0672cfd3d9e60991f3286647ec8e48f67239641f46488c8127fe515cbdcd6f318495ede0759128af6b41441db9100af6705340ed9038af63226ca83912caf5f4144418918caeab5d5444b5543911e123caa157adad3e4334a5557ab81e6155c44754d1a9a244b26b1c15b076e358abd4c74d0ea622a2bd3cefd10a2463abd2c68b27b95e8e044970aaf431df444c579fa16a2fda778c5cd1de15e76b64965eaf3747049e0579998424ebabcbc22d04c54f6e2dc93daaf2b07c4972806324c634d2ad2c89106e6347c69095a4af270a04a755763aec63932a3ec51d28f949bea83926eaf2316e472592190a2a4b4a895d00722555e3e0f3817aaa530e1ca94578da1420e0429587b2af1714ac969515583da406c6a580cb201140b644c80cd2059353e0338d4f05794fe644a93f922a94c0657193a115fe4c02bc4c2d5214e51c4444578784620af2a53c767294d350669f8d4105a95b268fa91cf15525a7c57291b52d9246eabc2c327064a49ea799c3732a0e3ccc44856cba4ce5b2abc1c89b01d60dac7d9578188421f8c2b356c38aae3f0abbfc7652b815dce4459351294949be099803324dd589e44d80eb06fe385e1b29128a17f4bd45774de79c0e45ea7e8c89b064a3f42b5ed1b92d794ece57893b29a9335246444dd7a3660c5c881503180be4f5a8d5cf35235548de3fd87f70f795a2623190e8a6df0bdc9b753c5913a17149e24e3783e2033408d4e338b8a43f29b3c1ed26cd551e14994e0ab73213c23285fca37747d48e78aa92d3e471c7f2972b15b646e48dd95b920f149561b9936aaeab3e7494f4ebd9fce02247ac5261a4c60dcc1af52c1912e380496054d5a9aa22629b0c8910fc64d82946c89d105e4a328b2c0fb225149ce3349272ac770d9c0f9963aa7af03349eb528da43243ca900c89d1e124802a71cf0929c53ffe7ff838701d63f12698c307079a34c270fce7322113bf677e88969cd30f0473450f9860a0b82a6fc88903da5ccab08cfad23d93ffe7ff83872aad5d6e8288f7aad53184472754299132144c3c0901cadbf1fb4a7c4f8b9a3234747c5555d84ee09f4aae5283a6aa3cf27c5c32b1d253ffe44588971ffe3e2c444865111221d9444c87e30d2a108488a848f250651ec7c696df28525aa48d98f7b2eb620e4b0896170dd6537ab54c3872d51537e42993509fff22447c588890eca1944210848f1f1a5b7c44c87e30d2a44547ff83870df21bf44a086f729be227492e90f92c223e4470f93e523663e549468efd22ca436a93fca352e8a130c25f92b2ab33406c14394ea9f172264b6f88971f165012bbbc6532eed3e2e7c5832b2b324b1477c55999f1656644468329065649ecaa5970b113222443f191b3070e429c16b8f9d060e0bd417b927f24c2222a93fd27f02a646cc44c88910d2a3af49c180eb03da5d54894559986520cac93d91b32b32222c44b889911221f8c85382d71f3a0bdc92a95469f170e1c0758fc29c4f1d1c7ed4e7fa4f60b5ab35c8990a321f1c82f56f1ade23a1aaaed7752ab93b8eb4b8ee32cd639fcaf19596addb1dfcb7656dfadbe227449b889728b622640759418a7a707c49e95165899213148b251e9a3d2225ab6fd6df1115549644b88572729487ea83911aadbf5b7c8d98317243e0e1caab9524ac2f225c77a96171c9d537e38587091ea154964448651091e588444c88910fc61a543b284212a4a5d6ca6f8f8d222a58447138f7b09be13847c586eb107238cc38588a91c6e3f6a90fd6df06560ca493d921f2dbe0cacb448ef9007e48dab44d6df23660c5c44c88910fc61a54bad8329065649ecb85954b112e0e1c85382d71f3a0c1c17b968924c23af485d93831dea107c75991151b9e438c73c9031258a40a2a6ac84129a9487e90f8efaa4c3054c44c88910d2a225c75e9261123e375a75ec15320a2210493583cb1d79495637b88910d2a1f8c333925508e23b9ca5b8dbd1bce3b3ab44c89911221f8c34a975b112e2234333885724aa11c4aa394b10dee3b9c73996891b7a42fc76791111c2e461a76ac88d285e4fc2b44c62b2e2652dab6fc38701d63f0a7bdc899248a445caf58f7aac2322243289610a9ab) (q (ReplayFast.packedGroup 6 0x45daba7d0d71cb23ad2bdbd1132a0e5eda798d08b0cca3cc2bd1d507200935be7f288511f49500ea018d6f2f4622726b7cd6f2f46500a6b7c897109a3824a01862d1fce18dc6e990fca807506c4445411a04e44b2bedc0691ac54a3644e86f9251951f63f1947cadbb5b747f396feadbb5b74316888d112e222c2478499092e5c4c44488931c961a8c96297a3112a47a47ce97891f163be29e2c32b1df15b76079889d2dba22641b58ee5278a3f9cb7f53c58c6e223486993c511163f9c44a848f1ba62222b6ec1db2dba03ccbed941111295f6e44e877d0c3a3f9c319863721a61bfc44697db029a074aa08c89d2dba52747f3888b091e4afc44456dd913a1df47f38637278a5bfc44657b9a2c23b4c92091429e1718d431490f2aa6354c478551f398d2304c8f997b92db93d16be98e4ea24f3874893547da8fa2262b9ac84d28d624c487e53afa75e5cd46104e09a3661df49518898a24f0e6c87e53f9a13a5ea49fc56c5838a07040bc4eb38a6203548544ebb83b63aea797cfe510ae3cbc446510f8eca20f43f08655221d376e44d83271f854e360f881c11eb142ae77991e51e1f00ec4485593a38a564a9bfc14d03ba4dfabe4c3c32f915c26b84889c9fcb216444b4df19be237948c2513da2ba49e489e50c1912a36bc6da8ef50df2458290dcdb71b6a5d1444553619fc64bcc4464d41891e11543b284db0842194425e4d719ae23504445936106560ca493d831711321a548d9882f2ed60e6c1cc94d71cfe0b5490d90bb21823e7497692411fca394c8a48e79112e3c3c3a186a31c96469cae1886310c21af484e86c10cc23dac7ba8ea726a212848754fe59fca213444b4fe5862e22646b8882f06560ca493d94d7073239fc86092410d2a0e4c1cd91b31fca53543f1901d019e07b40ba4fe5a3660c5c19193611ae2350444c882f06560ca493d94d7073239fc86082d51f3a39244498bbf2176225c3a090b5180e0c1c1788ba90d2a486c97682f505ce2fd46158a231d7e473c8fc91d311165dac8098c7b18d20e6c54794ab234e498c9628ae926ae2a848ee949f04d6099c7a691eb238e2f4c7f28ae515fe42ac8f091e71f5a47b4a1991fb271a384c9f791e9193244a43e38ddb111a2bc41b290072e8a38a48018eb32a764374a3a84a11796283c5ef91b72b9a41e46088bb318462f1cb62538dab863bdc894886310c23bbc7998e0520154d861cc832b065249ec728902926c24e3416a53619ca240a46b8832b065249ec18b8899105e0e64920806121820b5a6b8c6f9112d3506195832924f60c5c44c869507360e648d991a71a8235c416a8f9d1a820e641cd832b065249ec9b08317113246cc1c991a705ae486c17695ef2482452473c8e5310222014a518e4b0a563dd40f691269ae3225c9ee95c29a830e641cd832b065249ec9b0831711320b5c90d82ed2bde49048a48d41271b3e741cc839b06560ca493d91491cf241348d3536186560ca493d839926c21be444b536185ae0cac1948e491ca20bc490d927b062e226434a936105da486c18b88990d2a20bc97690bb05e20cac194927b073646cc9c68d710072486c34a92ed274640ac7048f452821382690d869503c2074c0948e0900721a5408d9403277e033c6b7901d29723bac36d86dd22521f1cba78d9105564bb4a368e4f04763ac4b224d7186560ca47248e5124f6498c9ab82ed24360c5c44c8695105e4bb48d990bb1c12223c01c95ef24820bc41948393073635c47ba84511c9658cc44b5361a6c244448039263005a4d5c1cd832b065249ec8d383171132486c17695ef24821a5441792ed05e246cc1c98d711eea11447259633112d4e3644c87e3083e4e326b8c8992cfe3a448cb8d711aca52e40939129248a5d3c6c8964528da41fc0a5580d9c9610b47424ea983e219347e657e59b4a5f92741ce83156647e47658a8f11c22ad2b64c891112a0ba43b84ea5912200ec752568dad1a2262b43c1652d0d5096a12889ca79f4f3c44b56bdad7a46eabc5cda52f155be644a87652df156feadf8888a64f054c99353b1a7625b22a71cda529c55e769d8979cad975b2c4475529aa52226a771cee311253a4e749889aa86b36e4a1a4dab9b563aa277bcef711153cce1b58f329c6f194471b57a58efe5e928b2d16511353e2e7c5889aac6f58dc44e5141a2822222767cecf11155cf6b9e888eaaaf555c44d575985fe5d62b99d73311113dce7b9889caed75dac44c56d9adb22252bb6d76d11293b6676c888eac5b58b444a4fb39f66226a841cdb721055c361db970cac671bdcb194fa5913a3e948c750f3913a44044a290f29f633ec444e4ef18aa63bc2bbbc7e92eed387e7ce8e1ea1c7438c44554f58c2653d287dd0fb111d581e37d9606a69b1bec9a64eb59d6a3062c05c89105d248baa35d46b11393fae6d38dad113a21347f558099a46347c9e058079a5234949e04d4397561b545d45221806e48826b3d051106256cc9ec5131a262359c0904d3d9a7a350cb3f5805a48a393cc01c6a127dd427e44c80cd213d5a262249688a13f0ddc84f580191363f0c46d911aafff143ca5c57fd91321df441892509cd3077c734517d8fda45f2bfdc4db09ba14bca0597f98fda1fbc9a857f791363f0c2979232ab2b226c1b49594af9f5f3c44a57f58efa51aa77ece1d1dfa201c8c74e339c66) (ReplayFast.packedGroup 6 0x3b24bd6930123c2607c44c948d280a330c64c91b3038a070493986210c52186c2e28801111a2bc4ac4953b28ea5484615977aa4e722747f3888b109a46cc7f590fd0e0a568cc128ba91e162b6c5118ebf239e47e4573889d1fce222c0448a0d11124e4c76497ad260249ccb95953b28ea226ca4691b31856213487e981f1132209441591d723ba4784a02901318f6330c64c8deb18d2185c3288c071ece4a14b158af12ff614bc95498270afe540abe9d0f328d618842e285cd111a2bc47a58c2b2b1254eca3a8c071ece58ac964976f085a4aa4aee84db2fa55486426888b111258acbb781152a2e49048f284db2b024c947278fc18a325e02bbdc899202631ec6348c071ecd60966f5889b11260e1caab56b7a6a24aa2939c88b24e65adac0bc88b09ba36c4310861b302e577270fc4552dc557e6afc8890b067222c33495c50aee5772be7c89500d20edcbe74d7b91262efc99491e6adfb224c5df93292df937ae44d8deb113a0ca4195944c9bd737ac312862f1136523464c8f0b15b6475c5508e8315ce4774c0f8c6911323f9c615808f011a02248148889141a222c5118cc328b64e4cbb791f5250a2fdcaf991cf1fc62aa4bd693012e5654ec8ef8d7b0a4a14bc86b8af1237e41e4a3b8bbf1796478c9bd8fad2b9a47bca1996db28ae308c6038c109af735ec6f58fe70c4a0224444976f1116213431a889b291a46ccc0f8899038e510cc1987fd1e9610b4b6992a91dde577485084db1c0a44a4a839390b067226c6f591b3291a224c6bd888b01122224047808d2052218c430884d0c3e189431a862f303e22647f38fb120a260cca4f842d1aae1f1cae2923327de1fb43518e1f2a6a60947254d57911610b4a4f981f113246cca2192851fce0224444976f1e1607140e08e4f208a5d5494f968928de1dd47258f9f1cae1a8ca2687b31aae15bcbbd4d7b9bd63f9c312808911125dbc047889b011a40a442686350c5e52348d9981f113236a46d68e550a565e2cb9f944d2886143cbaa929f1af65774a7e856f2a065f9439491029bd7226ca4691b3303e22647f38deb1b4a36a4295808f011a0224814888911162274334884d1de21734a21850f21e643f48228795304e3f02b9fc52b109a3bc4a21973e9bd737ac5d488911136523464c8f0b15b6475c5508e8315ce47748d9981f113207147f381c1011e02340449029111228344458a23113a330ca02939323ea19a4449884d17ee57cc61591cf15525eb4980972b23c254eca3a9521111619a4bb7889d109a226438187051e96499c21692a91dde60cc26d910125925742a90d46b28d243f4828888d15e218a47f191bf306641e42168bb31ec22efc5e69521178e395c8f18d892b9a51348f98d5717f605ec6a69697033e4ca26f5c89b291a32647858adb2366607c63488991fce023c046808920522224445889d280a19a442688952ede0ba46f58f4b293a10b416f92a91f3a136c8269245306937ae8d9888918562834511888b272657cc8fa8aa1239e2aa4bd68ae31da23a0c5739301280a19a4bb78bf7113a21346618c7b2026475c8ee946b28d243f4314861b306610b47b08893177e1a8c85c8c0727de3f6cac087c70f2649146f590d7208a4f7476b94231de560d639593eeb0675dbc426888b25523bbc26d924527de1a8472795c50b361fbca9a5831911613843ba90eaa35f222c3508e4f208a609cb44577baef605eac17d7551c9d60b6889892322313c2e78585b9113a226c195832928993c2e785808911114c1e334976eb05310b4aee582ba48a1eda8dbd1b71fc641e2785d1b3303e22640e3808f011a222c44d948d20522274418884d21e63c2c881862510c2218cc1584db09ba405cc14912921421ef444986a1070e4c3c822582b811a023c814889d0e0646ccc0f889910623c2c4458f7d291a02240e38fe73056609c381884d11163df444c88310c9a46cc6bb8d7b260e0d44a8395ed305a1f14aee949f22125d54c17888b0f8a49143d295dd085246bc7a5582f8f7a5dbc922582daa0e222c44c9113222e0dcc28a88911c961a4421695dca60f213489495bf2142114c44983872ede4914751930f260d60aea268e551c9610b49545829aa0e0dcc9288890a5534aa444558278e561ca4875582588da43aac11d7a91835608613b827d1a8d607e0469335011e3cd444d4d35819a34d27a8c4211ea156be06695ae9c3741441d98e1ab03b114c8f252e58c964b94a8c52958e0a4a52913c89105f600dc91355bfa15656fac0dc88d0b8a4fc2c0cc2252e055b8e26d87452dc5605e6e4919ab02b3f944289190b02736dc6d98db9112e215cb0b58118df21bf4b84580f9a9a44c2a2cd4591135509e4458f9d284e529283fd0a13001475655a8ab3160a2c1c8ea8615215d569e44883732b4d3596922877d22f556de1b98f35019a56da7b3cbbf1796478c5fb8fad11262ea44488bb326e24dec5e38c19183650b4ae687551ece37665fd96c12d2d4c860648d1d2d1e0ecc6a6505da0ba4c8482d4de381ea4cf28c5d18b1bc642a27c8c89b01f65062ab2cfe5109a5592706ce0d222a3e446ec4e6b8fde39aa888c42b0b263bba698c201070a34c2b22c6f91ba622528bec6f10b4645f2758ce1d02ce4a12a36c89d1fca215c8c881671119575e0a99008a6334c64aeb93c0a333056c8cc4d9183ca)))) (q (q (ReplayFast.packedGroup 6 0x50cc862920b240e46f455a856b0ada3864aa88f61302d551e3be884d27b6224cbd294db2b863d8444a90fd2a8e412484b83712b025f1472780cf2d123bc47254ed799863b5abd3c6a11c4238b474a5817adf6191274fd6e311255ea6c129508a18b31ec44c901323f631a45fe8c131846515c9ff8c8121895cd6b9a889cadb3225422a86950eca5b6482d86fd2ea56076326981ca77b224481c83732b4a4ef47264e619832306c1618e612f514d569aa88951d3e5cfcc12981f1132071c0e28fe7011e0224444888b2c0e199c23898172f4e215c6b7945b10ae222c8289753105e464477c939525f135be6b794a5112a222444595f7208a509ca2d86671caa3be416f933f2ede579aa52c8891c961a8c7f4976f1de935be216888aabef604c44a57a79116199c44a98132bb9605e445866726aa225404488892c0e5cfcc12981f1132071c0e28fe70dfa5d4c44d981726aa225437e9825038a1be444e97a71116199c04488892c0e607c44c81c71fce10b44498ee72dc657dc29494c72a061ca49a45817abba224c80295f72a0e57aa9cac531032a4fc29aad355303e22649ca877d302e0714c128d6f1d3e5cfc0e38fe70112222444588930cce11c48229831294a1ddcbfb852f2df617f4bb794c71c9e540c30586a3235e3e7c43095a2a72b60940e396e31125605ec0b8892adc7226c1c08fc2b02f607c44c87c526aa607c44c877d038a60946b781c72fed60566db8db324a2226ca839004a6ab0714c12929aa337393c95b84690bf934de7ce96d49d3f607c44c8fe72e7e188430d8e9f112a02242e08d371dce466c0e298251126171437e889d2f4e5d4c2e2889d0b86071c7eb95f7259134de7f3973f0c422254044888b0c3634dc7f381c5303e2264c12973f0c42225404488891126222c2d8861b0382395c346944d26aa3e74c0a9045302e577477a8e4f293e3b4c72d84552dc641448f285ed0c264e54448900f02f54d564458471112a52949aa90451dea1a748b34d37a85e604c8cdc88b11124114aee8dbb2335403e73980c5201d605644a869d0e82526c82898151fb53a7e2e29825038a4a6ab9fd73f11253806446866708e23802b9fc88b2e7e2234c1281c70cce11c442b85271c0246143148e0b11363a7c7e1573fae7e022444451478166451aac4c5252da54ba685a92e8a657199c995573fae7e226a6fec89d079e3e92a29c3c128a55a76b4e889ca4b3034492c570384465c0ab9fc893304a607c44c81c72e7e3f0c1c08dfca36314848d84dfd9f864284ae2573fae7e6094c0f8899038a1df494d573fb04a071c8029507303e2264b9f837315b637f444c889511221a54662882f0efa4aba6fecc2b1126022450691f5239e607c44c9825038e4014b9f8dfd14463b24bd691f923ae2b9c8ee958915e24c04c1281c7200a0dcc4488a231d7e473c44a8089141a607c44c9825038e4014b9f8dfd1d925eb485a8bf52a0e326498b8db91b6a31a40e287650d2a34dcb4086510c3e2a3ca3494ed226e2ea4c19972b23c24144417953b2322301ca3a83cf251231ec550937123d646eaac4c089141a37f475f91cf112a42d45fa88931fc66094c0f81c71d925eb4ac492891bd60e047e15681b03e226444a86950eca581cc1281c7200a5cfc0449507038a3f9c0e0983320a220bc8c8818b02f65b143e380cf2482417cb409172b067581cc1281c7200a541cc0f92af2bef607c44c81c72512222c7e190a12da2492a69bc895304a607c44c81c503821be437e89411a6e5d4c3e3818b20b64fd4afb573f912a21041b98891252e1a54ab84dfda726222a6f5d1d71d7e473c8fc8ae723ba2bf4589953b23be32645df8db91b6a31a444c8aa12be647ac8df907928ee2f2c8f1937b1f5a57348f794332db6515c6118c1317f64dd48de8a8f29da194428c854b0b1e5e04448582591366094194832b2899445ebb7857f0aee4914aa84f0b98320b0c60d5825b04a3c2c312889d011222247f3981f1132226c88b87c50f8e5774a4f8deb11260e1c4268dfd291a46cc73985770f6537f68849755304a3c2c312889d011222247f3981f1132226ca4691170f8a1f1caee8dfd0ffa41448d98deb0c5e2184431884d0c3e5dbcb9f98331aad60967858625011222247f3981f1132445c3e287c72bba15fc6f55117913a3c2c6fe889b1bd63f9cc0f889923661894431948d01122224445884d222e1eec2bf92a90fda54d288bc5791112226491b86a1306537f644d81c71bd63f9cc0f889923663c2c3178625113a2184431948d0112222444983872252541c426888b220637f4c0f88991e163f9c6f586250112222488b87c50f8e15fcaee5117913a46cc785862f113652344269103293a071c6f58fe7303e226431280891112224c1c391292a0e516c44a9113222e15fc44592a909ba136cc128f571f3a5f4a6fecdfd0f8a1f1c80b95dd304e15dc3d94dfd8f7a445caa886a1304e37f482257d38e52524c3db88911bfa1a4472758258e564fba785cf0b15b6475c5118ebf239e47e457391dd304a2ea444e8fe711160224506888927263b24bd6930123c2226ca46884d303e2264a02901318f6330c64c8deb236631a40e38893070e44a4a8397d3038e22747f3888b304a224444d88931bd60e1c8948f0b15b6475c5118ebf239e47e457391dd1752022450688892726) (ReplayFast.packedGroup 6 0x224c3a29529111614ac83f92c71b9a5102c25c899105e5bb4c258f611c9618c444d91b11df622446b886951126568c963907f2632456ac26d07f1e294b6e96d91111de95a3e7298f09112e611c44a86f91a36344cc2293e700be5a3c1d993d6b0971be4b7695c2b093520cba758479fce5c2a8c3c06927b1377e6ef8de9230d44c68ac91309eef41444178f77074d61164268896a2b3361c8ac584391360c5ca845841911e499cb9e583fa47e446c93290a125b15c0644594b72e01583e420960e9fbb225c37b8fdcab7749e434a95bab07b227437c88511f6136ae6d68f4b1b5552be1168373295d60ee1b580eb218d60e644c88310efa5ff4727893b2889460e445842d0cd24aa2a3dc889084251eaa7cc8892af23e3270ccee72efd609ea4e889ca40f34646898ee11d41458e8b1889aab9f573c5df9206af9f2254be7968e9ec7154ca8e575f9c3a5d7c44b888b08da054c7b1575f91363874baf816711164a1444b5091911a19bc2949090aebf222c70e975f304e213c0a9888cb04f0e6cc13815311194a2e445930f2516393abafcf091016480ac13c88f1c3a1994c13815330024b1c85083872ebd609ec009267304e0e042978e189c8722743829468a957222402f94dea86f22640b1968f045250daaf8c5cb2be13b1676294aa9c8f391c7228e431c821644a7c9182aab7215caad5837909a5ef27f7c89500c63fba779c295053e518444a57ff8f8e5ffa8bbc3c103de0bac8bb52bd81d64af29eec899105e5daaaedc32b2bb535360f69034aba33cd495057fb9e122272b15c069206537366e6842b0b19495e44c851524ad3d9e44c977b8fc659aac1ac72d306954867f2884d1f4949ce7f396d92111371e6e38dc31ddd3c762948f1ca84b183c0d2888c9ccb3994a7556db9932226c44e8153198a3c04b6d8317284944261a09108afa72efc44991e323ce58f4a3a5109868a442270bc37d1c2d518eaa49708a6e322549b89462abaf032caeb57cf85f65f3a6abc2832f2546668cc888e9bd73e7416c5371a4f2407a772c0eb1dca0dac3be8898ae5737741af583381e63eeab40d2632251459e55090cd2189403e98096a2a2d7139c8b5541d83b65072ad1d36f05ad3bfe9188efeab5f20bcad788989c1b22446d7841d1c1a44546e78582a35f347c6938d46b04b4d4cc1255f3abe646faafbc4df2fe152968288d46a5f3192432a88a8aaff55fc44d5395911222643b2869524a637e49578e4eabcb36e46da95e4afe75fcc75a5823b04630629edc77d27b535be1768e7ea3c7478c5df8bcab02f14a476a574790ae5d1c8cd520b91360e1c7e151c7a3ea471aa1ac64d08b22104a1a5401a8ea479c5e58fad28013b5e44c86910f8a60b2a88d5112cbd4316554969eaa8f22441788e7eb05b60b444c57e99b4a36a46d685cd2fd15e368d9832327dd3dbe3318f6eb04f4284c00553380d205e4b989532af7322547ea94a72f715b1642686f9104547ce0fc8201114d534ea698898a0f34284aac552b8aae54aab7ec0f52a553a7e44786691fb13c0e57e8b12a1374114bee54e58a465392747c88b0cde3a3a9a7c889112a4d3c9479462a6f734b488456d9af5a225a6fecab3156a16842d388a8afef5fdc44953f5a7ea226298cc77d1de214ac3c887baa8bb517488957eba36644b2a44c0cf29125faaa89d51326315cfea4696e2b04b609444451bd95b63f8c8de581f88b212f27c0c65510c23e029aad35511356076822981c9c534144ad99180a6ab0e1caab57a9a36642841a087bcaecf5d9c44553f5819e4fd44a49118ae2f222c92296912e2d6096bfe84db30395eb6bd698252512224ab25d64b1c9d5eb6bd6808911115eb6bd68891304a5422bd6c0892f5a0714c1297a925355eb65508e8323a6288c75f91cf15525eb457491dd26aa4e84578888b27262834af98e292a76477c0e2981f11326094b9f888d2f523f9c334976f1bfa225477a96d929ce4dea6fec89d1bfa0f3c44a919121361d94781537baf5260940e28c0718565cfc86b8cc51932607c634929b17ea2efc8f38fad23da50ccb6d945718463044ae68bdf179651d4a768ba8af532a8474191d31932226c9aa8af1111a5cfcc12981f1132071c0e28fe703825ea44488ba90112222450691f5239e2aa4bd68ae9274247748f0937b0c4a187c615888b14463a7cbb793932be638a43be884d112654ecbd3900528ea41147278fc3177e60748f28e5b070a0df45e58adb2482115481a837123c63f8c8df889517ee3cacb7e8fad20f257345d98bc72d2e2fec8f98cc305260edc84b94eb2d894deebd48ba9112202249aa973f304a607c0e381c503824decc1281c71d3d4dee44c877d109a5e9c4448c9911363f9c4458669112640147e194c7070a0df4aee9045085a4dec7a598272f194dee5508e83141a47d48e78aa92f5a2ba49d091d323ba47845788a231112222c9c995f31c5254eca3a866911321df442697a7177e2f2c8f1976f1c9e4114c0e8adb237e22347f1907926f63624baa8c2b15ca2be486b901318f631a4aa390c50eca55e43618c07112a2fdc1498bd51dad431650691f51542473c55497ad1446222444593932be638a444c877d109a4f6c56d91bf1fc641e45d98bc721fe19a4bb790d7112631a472795dd208a396c94f964f085a3e3481c93290eea2a3cb4b8d6923de)) (q (ReplayFast.packedGroup 6 0x3032c45d1112c2d3ae60348eb8b113226c68c8d1501de5742c43c89b070e6002b86cbb32e19607e326981eb10b4dbc8115883aaf65892914d2291129620644785b92e796076c0e8888a03f4dbc174901eb0ff2ed4840587d85e239faadec36b2b793d964278f64b0f7223c2dc927c9b03199c6c05733ae662222c3cd1bf2cee50acb4c50479116123c82355ef8eca57ba7eccfd9111d4686b3e8ab51566222c51191a129b961de1c0911aa9cf539c44890b911254ca69948892b0eb61bc6c4587381064ae28b3d1f522ce2a3abddc1a12f75478e55091e2b0e35734c37cbbf178d34d60ed8d34a8634904a18586da006229cabe97272dad61ae07981db03a561a672f961ab0cf4e14b1a58658cd2152cb0d4f2da11619a4796586382024d7aa6ed67d26d23b32a96c5532a59572e44482ed203138de1b58e369e1f108c78751f5a3ea5a7cae594dd238d6186b3b8d96b0bf4144418904e9ae71f1c9228ef508ae35cac2ed49d28d6225ac2dc8990d225632c2cd6d72a7e597cc2bcfe31f2d48a61769228a6db454c699936cb0a7222c5119852b0ab3d2ca355853a7264ed2c28d3152d3d5afeb5f8888b09f4c54b3b576981ce5da28adc3c329814c66b4a8d6127c55c7644b84672e3935ce44a884122c13f663288fd8ae871d0cba18d72ada71554b694fa98efa227496388929f4b225c44e8fa5231e22541508fa8a3635b640e95793af260a2c80d5599ad465f4abc9d7932b3137368649324af133dc49d053db911e1554b1f514ba84a452a7cbcaef2ced38ee44d83731b253f2e45394eb1f9538f64468af11fc62be4abe4e3f90c638fc71e8e3b1c823e5c9ed4ebf9d7e5a7cae594dd2e75478ec238aa92b96459c547973aaae355c444a52979d9a59f48668a8eaae31a544209571252d403e8eb900ea4bb3b447b891dd2742497288bc57b222d5f966d697e49d93611c76455cd97c257326b4cbe11ad136265f08d88a8ef51dc8f14df5a8ee2f32a3ad47523c55c36a3a8bccaa772c44a9d565f9622597a741ce8315cd3a9e7418ae8a3a73a0c8e951f9a3f22b9a7b8d1f915d13b468fc91d2a26f44dc76851bfa26e46fa766d13715c947d68fa8ecca39f47d48e74ebf9d7e3b328dbd5072142446a9d8d3b1236d4f3e30093cead035a0444d4f638b6a3d8a77fceff11395746ae8889aa83b5074447580da96e6032b5ed3b12d795e2e6d6978aa5c74b8c447560fac1e2252c1dd83b11353c762a48f1c9c2f385c44d55db81de576aaf0d5e111354af695e889aa9131454a4457f5afea22728d7cd25235d5bf6b7e889aa5cb07c497257d1afa22272714c82f1c514ff641f93fca8db2134a36548183de5202a3ed47d11315ef6bde889ca64f0c4c99354e38b92538aba6d74d113553a637d94e89b57369c6d55537aa6e22729b8d49f21164372af8c7012be15fa63c397e8a43b11ac2e1921ca4b3053c92c5127a366449a990cd1526414e367f3938caddb1bdcb7653e788564aa2a24c4e328914b6e3be969aa01f4774807583383c260ca92ed6a32a71403e80795389ed722345788fe323b5611e75f91ceac6322345788fe31e055f0e23888572a094e5e7a59396afff0b64c22ceb7112d3c5682883b31f6137161e694eaa2eb1be444b52e38aa6428ab99c1e12e654e168dc9384a133222484c92e322e95a061b99680aa8f551cb008888aebf200c3ff941eaa8f3f9c44d95472ebe224417882d706e65524802575faebe371444c877d1136224c7f3970b112a1a549ee8f15112e5404311863110c6218441795472c8a6114bff888b300241fc29583870b02162426584cd2016441abafcdc511321df444d88931fce5c2c44a869527ba3c5444b95010c4618c44318861105e5d7caa3888b296e395cbe18e93255e225ca5b8fdf1dea402c2158eee9e2b226c7f395470b9a371444c889311365d7c7f38f151cae498c2e2888d0b7220544018e1d0efa5c2c44a95bb2f62553caa581ed3002385c802838506e25f14a75839502fa568c9c14f15a96e222aaa3c32b2e16551c44a4dc591360c5cc25889b062e224c4458fe72e16225494c88972c8a125c24c8f09123e5d7cc228dc521420e0478a8e5724c64a8278ad30f296e3c5426696309b8b226c18b9800b097155c9504fc98a563f22723c65f1c8d5a3e17882d8aa8f0ca41cc8d712a8d4ece03483b702be4f629c2d38527655d7e44d975f2d1e0a7cc2590a71f3a394c6e28f09112e611c44a86f91b5a1734445891f09963c444498f6b24ba4b6a7b5c29f3096429c7ce9847112a5a3c4458893060e173444b971302d6611437c930d091e34646898fe71df622446b882d726de394c6e28f091ed622542658893123e225c37c9845106a4f9cc0092c70c6242841c3937108564c3c7b84f6b912636b417382f50d7a6004360837d1ed653ac7538ef12e1a3a1abafd75f11155a3e4458d191a263f9cc258efb1122611c44a8dc5113635c47298f09123e5d7cb478df51e664992b47c893309a0e1cc00575f853e612c8538f9d1fce6114a5b94a31126017c73c975f22914b6e7ff92dab097612c24c888ab0970a7c44b9847112a1be47298d191a2661147f38f0930960a7c68c8d131fce3bec448968f1f3a5e22b47d68f0c4618c47298f09053e225cc238895308a3f9cb198e4b1b9a39e480a4dcd91360c5c44b86f91e22) (q (ReplayFast.packedGroup 6 0x5f92b32d1b32cc950dea1b889c9ae735cc44a589bb136223a869d0d311394e5e9cb889cae871cfcba15855b0aa2272c39cd1930e56176c2e889c9e0b0a5c78258dbb1b6223aaded5bd11313ae675c8894abdf57bc44a4d579aae5e4ac3bd877113539167228e410dde182c7fc90249ec719a47b1578b9b525e2a8dacecd236948961489238b13f627c445589db13a222abb4d769111d4e269c4889aa26f3b3489b517786e245daaedc15f2bb5538e6d494e2a4e35eac93858d5b162224a766d1f51d9945ae7b4916aa24704c40f581fd015e448ab4fc64d0b6a4c7a8cac193031a465291fd23f11353b26764969eaf0b3eb48f75219895e4dc2c48c377312163766e49696a1c7222c23890e2b18f5c8c5fd523f912e48fcc63889731ba48fc90c91b311263ffcadd8841070e03acbc2957f255e5edc5119847151e3afc7b892c518d2222c85a8ed131aa0ca41958323205248c477c92251ae249ec63d92cd1636331480987c52e8a4d545d48c2b2e16552c73f90a7180e2fd4b07957105ea0c1cb608a0f1d9a2efc64c9627200639b2c63c89d0b72516abc2c89326aa224290cc317113a16e4a2d523fb1ba46cc51198471116225c44a8bf7202648fc6348893070e486444a98dd06520cacc595219913a330cc1b85b91062213464c949d2c8a43cc90c8c2b26c6429cbc298a310c621846038f9d18f6631c76780eb2aae55fc4488ba92bda63642dc864b1d3d6366c6c8bbf2ece52e428a98c5209a119cc6757679d9e404c511984711161f043e197670cc259d4a00523f912a0bb4c6e98d5112e0c5c19783192ad660dca4e923eb1bb621c4495401b0465002c6dc8630cd645bac6cca8f23e9635e7be9840ac1f1d1422b962d2c1e1bf4ad158d5911a16c444b92851115634e7f38eb6a43322747f384970932374c90c97bcaf2f09dcbcb58d19b925fcaafcd27927a9631ec6395f89ed7474c7b555b9a56e56e2c4dd26721455d661b89758b03b179ca5c58258db24d4a927c899108257ac922924ea2171a4c82d5575807e40a2c64c889091e36d4c64586fb0de35a288fd279223d445e57c8ecd1c3259f2905cb07284a2c12be7cd291a4e4ca26e4cdaf1b62539a6dccdb71b72539a690cd1f1a424ca2afcd5f9113a225c6e487030e0a5f3c4454dc9abf2225cc1bc89d0efa60da96dd2db11395f3e2bb842d2f2160ee44d8383062260ea76bcfc32afe3f148d98ed6a1032ea4b9190811ad13b7644a815f1dba5f3a6e7cdcf1b92445295dd457198a4aea6c0cd8111153866c0396baabf357e4448935511255a0eb418c22abf3226c44495f91c32482c4494e19911257e470c8892a41737246e78695070e03ac962988706520cac9e2927b30fa568cabf91149c330e1c96288972fc23864962970b010640a4c434e19b10e1a5442091b306520cac9e294452f6e39fc77a9245294e115cb074dcb87960e9aafcc889112a224c1c3970b0106021c8149800b18f506cc634dbb913a2134a9158c1913603aca0c58c79126226c44b98c726aa0e1c07592bd318222646e18dbb2afe57e2c60d8c7070e03acc6087651b964af444c86951082621cabf91b324a2534c28a8e18a247069c89158c5913a1df47a59836a4eb5b5cc4958cda50255fc92857ddafba52e2c65d5cf17f561465549850b18f631c44b98cb319a224cc638493089a16dc44b8895318215ec326829324ea22541498893318e124c2268897318215ec32698c5111611b49058895112e631cc65888b1efa0a4c2498db5076e46348d99116a417226c0758387241655fcaba91b31dae4a7c8855275911a49d4237888b113663140758387241655fcaba91b321d63b5c82258cd913a20c442687050efa3ec2c65c89311326316c62889aa4eb223442b9274b18f631c8098c07112e2fdc44a98c118f615ec4498bbf3196633444e8cc30b7220c4426877d1f625274381889b26aa506c1c380eb175255fc76b95ed111660949b19840b04b288cc23888b208a3264a4e8c6918566094c0e989b2b4655e4a73985131463e74a13940121d61c8460d58cfa9ce1c8460d9400b19b632c44a8897318e224cc6691b33182226ca0d80eb070e0cac19498b32afe3b5c44598cf318e225c44998cd283646cc6da9116b19f607488b58cd91360e1c0758fc2b197224cc62889ab19336dcc0e58c79132226c44998c581d65062c61c5b91139630644898a711253cde1508f36b12b2bc4c4a888caaeb3e7426382df214e55d2a00d78924ba5a8ca0058bfadb25bbac53d8a7113562f60ff97ad03a562eec5c90b72af962e6b3e8e3cad3b2274191969cb16f2fdcb9b58b5ad2e35a2c59d27b2e1562c6bb295ccb15f30641658c1ab15b2eccc385437913250dcb845895acfa6252c55d67d2dad62a616393c0b14f0e1caab581f9cba4ca2c38cdf530e148fe44d8e7f063648fa869cf0921a54cce44d83172665372e6e58dc9303d5f4644e877d2fa162966d88db51b7260e2c51cb1d2db22c6a791cf2311216286724926326cd5e1e1e19786a9bb2a848f193b529b9627e8f1989d9542288c4448a0d27264ed48d0589b911228349c98ec8accb0c5c1919665113142c62c990b0b13322345788fe32d615736b9b93792b99505e7f19416b12f1fb42c4589595f2624e7f1953eb12308c4131588f9f621e4c9f756adad5a5c8ac46d0b51812) (ReplayFast.packedGroup 6 0x283456d916715c64e4c5118aa1151e471c58d9275112a57c463d889b11320dac6358c2b2dee3d64a0f96050caa218cb2a81532b0d59565fa8a0d239e47e48b3900f26025a8cbe98fad177e635444a86f9216a2a8444486491a9263ac5fd93752caa4e145598ab525ce169cb7c882725f1380e4458471109e19bc8488e031c964184aee8dc129dd59e6297884f0b8a606c78a97c3034a59e2b34c5a52cd14716446889b1132471444d8c2b17ea2b6c506916715c6473c8fc93011c7a47748ef888d1fc6288c547888911164e4c89b8af12cb6365ca3b8fad18f622641b5889518d6123c3349401062e326444b90b52ede4c8c0798d35180e41ac8f6976732224b3a991ca231856226c44c9401062e326444b8895216a2fd458d9323111a3f8c5118a0d15b62a3c444888b272644dc578965b1b2e459c57191cf23f24c0471e8bf51542471c58d990d176a61c444a876511320c5c24786692ede42d48ee91df28ee3eb463d8c6b2842218c8fe98eb26ea2fea8e2c88f01e6076c7dd808d011e5742a00c88b0cd22224247888d112a226c44c8893309650049518f5903e2471471795bd02a65d7c6c392f72b0e39f499f901aa38b2fd456d8a0d22ce2b8c8e791f9260238f48ee91df111a3f8c5118a8f1112222c9c9913715e2596c6cb94771f5a2a848e3889925462c6cc868bb530e2225464c8669091e225c85a91ef2ede30ac63d8c6b26461d94a10886323fa5d9c60392cea67f4cfc3b295a4a8432c6c63d9420a803574c44a500186220e04c0056f7a4e23ee2991cc6b15b628348b38ae3239e47e49808e3d23ba477c5788af915422a3c8e38fbd28ee3eb45d598ad23de30aca198bb3111a3f8c63d889911126434991886310c25ab45fd972931d6515c6448c8b2dee56843ea87d9069a1f5c80094012cc64714b75542198d62fd456d8a0d22ce2b8c8e791f9260238f48ee91df15e22be45508a8f238e3ef4a3b8fad112a42d45df98d523de50cc4468fe31132224c444990d26ea2fecb9498eb28ae32246459421069a1f5c3ec8fab2cc641c4904920ea64731ac56d916715c6473c8fc93011c7a47748ef8af115f22a8454791c71f7a51dc7d68bab315a47bcc868bb32d5a2fecb9491f728ae301c9915623904e588a991cc7b18d656848ff888d1fc62bc45508a0d151e471c44c8adb11126434b568bfb181a3eac6378c7f26464734afd974b1912322c8e587d7069a1f64842966320e2564c90951fd9112222c2478c8919165bdc7db87d5253e494c3ba92f8a123172484855e395b658d4be78d212652578c8fe55cdae6e5734be78d212bc654fac88cbbf31a9596e506965b1111390e5068e431111643e01a98909c87222c5118e42b03f2b6c50688892d2e3b8c6dc95f320e250acc0f51fda8564712c29ca0d30a62222c67d737319d586656d916715c62a8454791c72c3164265478aef32122232c33d3c12d82619a9bbd5c730ea42e49bb586195b65f3c6908db92bc6598cc305603ac06393ac71cc7b31c5642eb3b936932155a167f18adb1b2e288cc85565b9116288c9c995f2aa775cdc95d5857aafa615ca9d510f90c2443a993d32711360dacaa49388b2136424b2d507da3e231ac44c8c0d204a41f4bb38c19183650b4b42507da8ae31ac8f78fab23ee41f2856c52521595be677a96f89cdb5d2c73691fcad9732249ef832d2f930684be4565b9542596ac85ca0d1112642cb3b51c1aafa4704abe953b25e65a64b3b4e43a7264712a34c5c528d21c0c72196cab21b22347f18af115b6283444498992b2e642e97391bf30f236dc83852ff98d25d9ab2dd65b25fe565ac84d3612b2d57b67d595ecb09361247d555edad6a404cc6c590598de39b4c8099052bd9641e5fd98f6b20b404c6485275ac323ef493a9903a6d244dac80d01327fd63fe26d91e49d13223c0ed8e889f7b624cb0c507d98d622646378e6d264641f48e58fbd2e9563f61a591349fdf225414a8feeb1f747c45fb98f72ece2fec96796971a425fcac7cc3c3111e0534a8f941cb1ef301c8f88c0d204a5d9ab0ccaef15f22234a9f961930b1459e8e79166aa4722744289522b1eb3a9c9d055fba7fe57eaa9bc89d10a23d2ca9b58f3a3965d2aa00d1ff31b247246448c8b2e960d3ca0091caa3b72feca2b8c0d23b53a6e74d8e4eb1e348fc8cc5739977e5ce26eccc19285a3762a9ed64d2fe654f2c77d8072651638ead0901331c544e689c98ed857e0b1445358e3a3f6638aa00d74f280163ae8f797292ecd63a698a90c4b1cf5f94ba54ec9a62a3b226ecd8ad176647c45e3943323f63904ba597e520fa3244ad09457259e476c60d8c0d0eaa376295dd1ed259e50cc95d58e39c823244c71974ab1cb4a5472558d9a3fe6362af6d1c92bd948fe91f88993182224ac71d07d2fc963868e5974a9f7b3ef4c6fd1ff27fe3db463d54019f5641f46379322a00731bc80156758bca4e6a8fecc9123f9633e9679767a866515c8fd95a131b3472464895edae9647f683e91caa427484c64752dfa5be47f2736d2df19054ffe9ff91fca0074ffc6415025982630928f8cc1123e1476e6088c249da33b448ed51dd9da247728e9d1d323b9475e8eb91dca393330c8e451cd998647328e5ccc32395390666291c8af2733148e657e5998a472a874d24121d1485e90b8892ac1f583c44a4da99b52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x459cc4f93b515664c04c2c95132d4662b47d69305111222543b28421291e45d44178e251ef54c1644b90b5180e4aeabccc89b0646223c07996e311255fde6d88db50a4a502c8509800a8f72244a3d889b2ee250547f2980b25361df41db88892a8a51c4445888f01e6424c0ed80cf02ea522c920818323ca223426e84db248a5fdaa3dd80b11365dc494d877d0526223caa287e3111251c4849908b1116076cc17980b0fc622242108df922e651ec72792412b563a62c17d55f1d32225cabc976f305d476e85095c4b1c70ca4195944d1f5d544e5df91e72fa65f3c6dc951331f142067f2978cad5b404c63d96ad210247c495d9433216a638c5fb91daa0e731ec80990729ef720bc34a87e30efa3deca6993950ab24442b44cf531e965a22bb0cc0d204a5d84bcc572f911a3f8c5788adb1d8246fcb9793049c6f47b4c6756519112123c3289620ac27584c44758cf98d63edca7398ce9e333c6484e57759a425dd483d4fef912a08c47f757959ec26392adbc5cf0e0a43f2c7ec185031a522aac7c317231934d67b09200a85750ac89b519380ce06e41649192a72f4e5c44b5869911247d47f88a8eb1f7039c01f808f267963766fc92a703e263729a2c7052689634669098d0af1f0674bc758dda4824bdac05c8933016630444c4f519ea22222974d2e931ba63ea982cadb2d2e5ab4be793c13131619e5d48891177e224c60c8c1b285a0b1c3aa9866af335684648979926093b8e5df965f26363b8ac77d63531de390ac7ccadb2dae615a7e7c6f928d5424670e9284a97747e48ee51a983e21944090590f84fa643ac30d8d530c25cda8e2c6a327dd3fbe1748feea5574aac725580bb016471444d88992352602c8e2889b11322224a5d909106320c6ca268fcea35322740ad8f86a123602c95188989f9f2234445866f1f9e213c7d78f9d112e4cec8488471085a528c72554bb9132226ca5d831930160c6ca2688ff112647144448faf11160c1418391a906320c6ca26814d0786547c07981db2f6663e479a8fd31e5a46bca0d854b30c63934baa9868a353053444c83c3019a03cc0ed91a922ee5ecc69a958f29d608bcc7e54bba976602abe3c269292541be2338f92a5d361bc97454bba5462262c05c8931136602c8008898b017226c8e2980b113222747c381632fce498c999580b91362264c05831711124714447941b2976222ac05c88b111e602c446906f08e2225ac05c89911364714444888f2836222c7f894bb06362a845068a8f238e5f9c1b580cd0cd24e4c63d91cf15b647e48b3930116365a8c80783c318d62b8c6158897144649d4c05947703e25f7cbec97c724c63924adb97952ca238dc5d48d2b17663ebc6fa9875180e5d54b4c93852e46420464c92e8b017283456d916715c62a84444888b1fe22a3c8e38b1b2726224c8e2889b1132223ca0d94bb144649d463d8669112e5dbc4268c2b2366602c1b591cf23f24c04b51900f18d63d642ab85530aaa49c464c91291e9644d45d494751fea218c4308937176637d4c3a8fb508da5a247c18fb717ee62b4c7b8bfb2e466434b90975123d53ed6426866924ce3ee435185250ae25ea4aee92a91f6a5bda7fad1cf15b647e48b38b1b201e4c04b51889311364714447888b11123fc4c05941b297646cc63d86691132225c7ac9135175251d42a985551e9632641b59271109a30ac7f18aa1151e471c6358ae31fea43548938af10b9e2be47dc8fbd0a4a15c42b48bb3156a37d4c3a98992e464204aee8e431b6e2ff4b6598f6adef137c7f651358aa615547a5889906d649c442680cd0cd22224a0d83c3046244d4bb795812c1a393c82295dd23ca15c422496f6a9775f9c44c80cd111e19a41e1984b20fe3d640f892a124c6394cbef888d297653bc784580b91320dac06683c31122569cc058231213e0ba479a9135052a018cbc38d531a7a481a974d1f12ece63dc97492cea38b226c44c91c5113a0c5c951888b111e226c44c91c5113a0c5c1b59005112e603c297885727e25524b84580f9132227418b83b3111a55248c653f19c3a054c9f84d87853e0a748b155bd91320c5cade8e2f1b0e0dac06683b302b603cc0ed980ea38b226c8e2889311320c441c09800a38b4714444888b1fe2382444a91c5112e222c98e888911323fc437c9679111647144448ff11136582c44c531d91324c748e2888b1112557c7f8531d993222347f18adb22ce2b8c5788af9112a471444b86f9109a222c98e9777163a54fc8e791f9260238f45fa90cd1542614cc4c8bb530e247748ef94771f5a31ec61596ad17f6301c83e577791121d942a597770cd235047d88f8d2b02586c41397f8a63b2fd48e78adb23f2459c98091dd15c638f48ef8bab28ea3eb45788af9111a3f8c615965b1b2e62b464c889518f62fd4603931d20f9578e56d8a0d111258d4af18db91cba520cb5c581f9766607a955c6a31ec9607e5df8bc7303d4e9e07981db274d582e337852f109e0dacc4480f303b638247e98fb31e825134215960b1f764aaa8e2c89b1126471444c8311070260028e2c89b11320dac06688951112471444b981b01e6076c08d888b1c1203cc297884f2be23f4c99c87b30f761a8c70186f91c1259e40ed8fbb1a560234ae8581ba38a14bc42788971116223cc0d85c52f860694444866f08e2123cc18976f1932) (ReplayFast.packedGroup 6 0x1d94446928508e214bc2e09189284a59fc9208063055a0ac47a8902924c60b7c6ee8e512afe3e74773947f29e55096a129308ab832244ae0941511165fdc44b866922ea22243b2980b0d2a20bc7ea910f0efa123c44d884d2f4e1d0cc6e831727ba5dbc9fb950b2b8a5e343f787250e465a92c6ed17511121d94c058695105e3f543a1873f109a1df4247980120fe476cb7c98dd1bf24f7497c959d90c643faae0d415301620bc8ba877d1136222444887650d2a5fdc445848f076e570407583872fc255fcbdb959d2a9e4e540f8817524824a9ca858896ab83225c334889b0526425cc05882f22ea1df444487650d2a123cb7495c12f4e54ecabc83172ede50fca858e4f2f1a52e488995c50a4a39cc702900731dd55e6c0596e90efa222441791750eca1a54ae08669091e60048ed976f2c2d63be93894fcaa7722342e29284a82b224ca0a889b2a760c5c634889522ee0a4c1db8bf71112222c9c9980b202631ec50691cf15b647e4c778f7307960f3444b8c072af203ac1c39627225230ac84b8a23313e229cacf978f022a2a3c7608bbf2dad55e644a8293282a63bc60388971ee60f341e5889b2a760c5c634917717ee222444593933016404c63d8a0d239e2b6c8fc8aa122ce2b8c9808c2b212e288cc298bbf2daf2ea48e78adb2976478464c889b2dae03cc58d96a324ea4042b6bcc9917522b6c70b986d114e51d4b938fad2dae3764c498b1b314647cc75d5869821a042cbe258ef97ee28348e78adb29762ea444d953b06520caca0a98ef25ea2c6c76391f9111661a498096a328ea3eb498a8895112e301c18b8c6911125fdc24793931932602c8098c7b112219a47f88c2b2af22a3c511976f2aee2bc4c4c91372d0a2eccc56972323e22feca198c0d23f64094bb09457241a568464890d92a7a34845df9634b1df225444b96e9180e226ca0a8fe32a760c5c63491b305262fdc44497f71116123c64c980b202631ec5d48891239e2b6ca5d91f922ce19a4bd38ae32602478461590972ede55e45788e3d15f2596ca3a8d971f5a50fcc5691f1286647ec5df8adb22ce2b8c57c965b1b2e288c6158aa1062e31a4c05901318f622247d798e331463fc4c0f9597151e2fecbb098ef241950feb7491b32f4e19a444d831722ee0edc24783072eaa4914727978d23b65714bf485251ce61a8ca1f924100c640a47289794a87f59fc0d1819d29d6355c8138e171cea49c4079975f287e162aabcd80b112e5ba48d997a70cd20a4c1db8889091e171423897c30a5e60c40d2967f2482018c9a290291ca255e47ce942729464a4496955799112123c334976f2f4e55e47d78d2d28de1f1c3e087c3248a411494f93b90eee4be2c77d8ef2bc6396c8f554159126222cbfb8aef113654ec44a8bf71932473c56d91f9112e301cb749415111a225c23886670b8a3d72a0ad89f2b3e2be45d48a0d239e2b6ca5d91e1144622343338aef062e31a48d98889091e4e4cc05901318f6224494297a72ede2efc6158e8b2afa51d47d68dd92a7e365c58d91bf31c6186c54797552baa393ab58cadb114e56c4b9396b0aa77224c44a953b180e225ca0a83cd0796602c94d877d1fca226c8bb8293076e2fdc44497f71116123c9c98c991752224450691cf15b652ec8fc988730022a848b3837d23b619a4bd38ae3260241148f08a232ede614c72790d7177e5d5461590971f5e55e4a7c8dc5114e61b4c518a8f2cfe5c9c0f394752ae649d49c2967b248240e47d695cd26ea3cac8f68bfb2c6a3034839553b912a4a6cbfb888b111a17149428896abdf22548ba95ee9c1b14bc44887650d2a48ccb3394092f565e8c706517d8fbe45f2808d5731bb251d49bb4dd997522244c568dd92575494e6fc92532022539ca9d55d58b1e14642a597809f83163c7e04dcf9b66373caee5073980e225c8098c7b21ae4b3ca2b8e7723f63eacb5a8c9121b241cc6389211241a2fdc34a9175105e5752c4fc88911164e4c5118a0d15c63b24c4f57f7911e226c07997712fee593c63d8b1d141a473c56d91f9222a2a3c8fa93012d462ea4511888911164e4cabb947b2f322fd4c5694bb1d8e51d45d98df530ea3264c05955f18d2225c8098895216a30ac60392baafef5b8c449564f911e076cc0597991112224444a91752bde490441787650d2a593c44d97712a8a51c407990930efa4bdc845889b2f46444c922976f112d5e66449980b2f32226cbb8929b282a3f94bfb91152126422c4478c992abe621c634889730161df4149901318f628348e78adb29762ea458e8ec723f22a3c8fa93012d4651d4511888911164e4cabb947b176637d4c3a954528e22244bb797a721ae393c5df93612eaa2f1c90b9579185661bc8f7943323f6301c96794572b42324486c907318de3eac6068bfb17ee1a548ba882f2b8151ee5478ecd15b649d288ad799301622443f188890842226c44593932a8a51c4849908b1446223c0798c99141a473c56d94bb17522c7476391f918f6404c6159771222a223c44d95452ee2602c44887e3111251c4849908b05264a6ca0a877d1fca5fdca3d8563305e602c44d9771253650547f297f728f6158c3be83b711222224aa294711116223cc0587e3113603cc0ed88892abe401474c8115208a50c40ba5115912a2fd434a8765112644549998fc3225a621c63496a7021e)) (q (ReplayFast.packedGroup 6 0x638c44d831706d65c24aa49004b1c7224c76b97af31c62014405889111322224a0a88972c024b1cbd395ef9112222cc6486692bbd638e76b889111322224a0a88972ae2226cb00888b319219a4bb78e4f2536222444894151dae2264350888b319255c4b0086692ede4914b74978caf6f0e1cbdb528fa51e2a3a76bc89b111e03ccaf088931dae2224448941531c62264af7977111353b5ea0a889725c2222ac7fc45331fd638e447955f1116223c44d80f3282a22444448899112e55c414992e131c6224a79ccf9f2aa15ebebd78892a0c7418c72555ef912a1164af7519b90ae14bc332919aa54b225477a876508b24a9472782a11f423ce2bd4d2451c9e5ea476b56bf9112123cb5f57afaf5e50546e897e10b722224326889b2abe5784bd5960122d95f86a0a97e11ba22264bd79065112d37466e898f911225f84a0a97af27d254bc4448765112e226c1b583171f0e4a8488d95491f4258049a786f72c29374644897e111321a54a0a884131f25ebc444864d0eca116444b957128363744a2f941511125f8422c88910eca5ebc32688992ae2506c6e893fd27d21bec37b8ee71e0a558c92b916f2e0a19ac445545fa8be3bd4a2291b3253563e6aaf889111325054bd796d9111254bc44b95710526226c0798d312526385cc7c57af911e557c44b97e12f5e505444488910eca45d422c889928be1d0441a86952efe223c445889b01e660e420e93531e7e51c475457af91225054a97888f112e557c4478889113255c4149889b01e6638e94992cb1c2e638aa97d415112e4b8444555b98a5e19bcadc4dcb95f25442a8ed0131131550eb799456afc3222cbf0889b282a2254aa1951d2ee3223c07992cb0526425cbb88dcaaa3b2224326941b0cd23d8c2dc95412a3a1554aaf889910624f1c44b554391365f84aa1888f112a0a4c94980f32596385cc71c0f31a620a4c84b98f931c6229c81382cf2a5d550e44a889b05265f8494995431a6203ccb6c8e1731f1550ea0a88890cd22244c64889b112a506c7c397e105263c04b66954327b65eac2db9563112e2264345924b11121a8cbd7976f248a5e34c168fe510a6211c3f087df30be4d44bee57af91122264c0097af2f463bf48ed92c921364072c7cd09705ae0bacb59529387520f2c82756b3a3e65acc45358e38526425cc718dcb81e634c41498dcb204e4a4c45382eb2a5f078ca974dcb8752372aae0c8992ffa502c850957eafc3225ca0a92e111154ebe2b895dca41f483c9d756f3ade640928c0cc0723e1363eb3f91531b1e46026eed49f25515056a0a92c71125497e0ed925eadff2c6cc5196feafef1a8c76a525fadb2497aa0ac893112e2ea450691cf15b652ec8fc94152fee226c6ee8fff151e47d498091e115c65f84634988706523e2c98a95c11932602c4448c0731f222345788e3d1fc64bd457c9475163654fc5d98df530ea30acb569577313163e66039415216a2ea450691cf15b652ec8fc97f7113637747ff8a8f23ea4c048f08ae32fc231a4c4383291f164c54ae0888911164e4c64c980b202631ec5df8a232aee44dcc7c94752ae630ac6ec889b1bba621c075838722520dc4b1395c1076e0a4c7b9909723120f340c58195032661a4b3f812d00c655d28c4d7f71116505444d8ddd2fc2621c42b88912366602cbd391889bb32fd47d68dd925766164c3090bf163537766ee88969ea3409c8944ddd9bba2fd45d491cf15b652ec8fc91672602478457195c1282a326444d980b202631ec85a8c2b1ea20c5c63491c11fc6640c5788e3d15f251d47d68c07257662b4b2d8d96b20747047f1889b1ea20c5c63491b31856505485a8ddd17ea2ea450691cf15b652ec8fc91672602478455095c1111222443b297f71116123c9c98c993016404c63d852f10ae2efca218c071446614cc8194752ae63eb46ec92bb2e6e5f3cb3196bd151e1944bbd9252b207473c56d91f922ce4c04571957d320663e28e0c89b1ea20c5c63491b3185637745fa8ba9239e2b6ca5d91f922ce4c048f08ae311165fdc3348aa12b82602c444848f1932404c63d888d15de14bc42b8af9177e510c60398532ede596c8e08e8b1b2e40427a8cc2b282a42d46ee8bf51752473c56d94bb23f2459c98091e115c6570444d980b111632648098c7b2fee60046038f511136518caf04f5198d23d4442b888d15e238f47f1986c9ea341fc85a8bf51752473c56d94bb23f2459c98091e115c6602c8098c7b11123d447f194f30cd222443b286950a5e581cb6895032496383435184550e8a50bc7258da920b553ce5788e3d30db2be4a3a8fad257662b4b2d8d969ea32234942852f2da250bc35195029c1b581c9258e0c9bbb225cae0889b1f0e31a494d832923663dcc7f2917705260edc5d491cf15b652ec8fc9167260247845718aa1282a222c64c97f71122602cbd38c2b212e288cc2991891fc60f2c1e68c071bba301c7f1889b212e30ac448980b1ee63f9494d91b32f4e3e1c6349177175228348e78adb297647e48b3930123c22b8c3348aa111121d9424793931932062c5df967f2482018c1568f5124c60b5c16f8a8f1c2e628cbaa913730da54fc8f594752ae62ecc9c293772d5937765788e3d15f2596ca3a8d97176637d4c3a96ad2b2e2c6cc5180f31d76385c8f951899112123c334829311360ca4bb791b3076e) (q (ReplayFast.packedGroup 6 0x6004bd680f303b63ebcc3593891d6e0644c7e949f20da044489d94669c87225c9408e39113a22444448e4324a23dd4c1b98c50e0612543be884d2f4e16e4444888b2bde635c8ed98a501e63f12b42cf753189494644992811112222c2478e430cd2225cbb78891319238e444e8f7d106216e41c0980123660c4492898372afe1c0c07998409c87222471c9281112e390c5788a0d2bda2a3c8fa8adb15c62be444695772d0a222c9c98a2329b2404c4498c7b19322fdc5d491f5239e5e2456d8ae31c7a62b45d98f7123ba4784a3a8fad112a45dc4468c07112e30ac5df977118d24af406697c915425cbc58d98a301e65964c358faf1c2e5bf2b97cba9239e47d47b891dd2f12478456d8ae31c7a51d47d68c0723e2225cb9798d8adfb0c148f95343a6865bf47244e4391264a0444b8e391c8653645fb4e43a50238e444b8e4315e22834af68a8f23ea2b6c5718af9111a2224abb96851752473cbc48e3d315a4a045d9888b0cd2123c511931517f65c94c8698a32dfe3ebc55097551f314c566159281070257b471c9801062231a45d48af1141a2a3c8fa8adb15c62be444688892aee5a145d991cf2f1238f46fa8f7123ba4784a3a9875180e47c4a198c99112e3034a6e8fab1832306c3aa931515423e64b918bbf2f3d390ea6c88949f3345dc444888b27262a3c506957714462bc4446990d237a2c6cc518ab3156a5c9cb4c81db30d63ebc0a28067206608047cc5415a82a390a98ad4d917ee223498a8adb18562ea49a396ff18d2626464c94332e462fec5df979ea9b32274426877d105e1be47d855ed911238e444e888b1fe24a04334848f11221944aea88972f5a5dbcb7c88931f5e57b47ce8eb729b221442168f4b1e7957b64468889112238e444e92810ca2575444b888b091e19a4bb796f91fe25eb43f18faf060e0c14baa80f31c9e57b470b8f852dc64e248d9811706e20454bdf98d0abdb1df442697a6adf3225437c882f2df16346a75948aa1eb252487a534185224d02bcfcc0d18d25e7ca6e963531a23eaac33cc0d18d25e7ca6e98671f5563665fd96f3181a515c73b98d92bda619c9075689ad12392ac63c31125454a0644992813016404c615888f03b62c745d48a0d239e2b6ca5d8ec723f238e44488889112e226c0798e8921da627ca38808f011a422cacf888b14465a8c9c99475318e5da4965820115425dbcc299275176637d4c3a977f112a2fdc8bb907b315a3264ae8973f18d231ecc7b8bfb2d2e2efc5e3577f811a023c079889d109a1df43b286f9105e1a54bbf950b2ba25cfc88997a72afe476c72758c7963a2ea48e7928115b652ec76391f91136223cc4f959f2d4651d40ed80f31446222c876908b1d120234047888928e238e444e8897109a602c3be8c2b11222234577847115f25dbcc63852f18f65e9c5df8f4919325744745957318d254fc9bb8bb3178e607c4478e89011a023c07995d118d232640ed90ed211651c444e877d20262ea41c39613040a55fc8b297752f6e0dc483d8bf72d2e641ac0fd65b303e61bcb26877d0eca1be441786952efe542c6f38e4eac9b2fdcb2657b78efa22443b286f9105e1a54bdb92af1b9e542abbac891112a1d9437c882f0d2a3f549578dcf1de941eebe78d2120f65dd41de948b2cfe032ca4354ddade65372c63c0f3291a5b8ab26cba92cbe2eccb2690d724164c5cacb98c731ed59367718bfb2c9a63aac66d4571cee6366b5a98d8a82b58d4c0392e71e554aae78492aa9b972bc45068a231d9a372aadccecd15f14a06940888f113662249518319289a3a22bb8d57317ee2eccc569770aea314bc42797512b725022940d281282a30ac71c889d113220c46348b1d111e2ea444891cf1112225cab898cd18f6629480995210efa224cbd3889b01e64b2c64c9289200a3f0c8b3989d070a3dc4acf91dd23c25a8ca3a8e8928e257046038af115f254445d98df530ea4d4c3b28bf7315a4604bb392cf1832306c78582cb204d63364499415111e226c07996e2a9bb515cc825281912e4b844455907b15a641aa0ad415112238e4c52889ca82b224c44488911132505444593931446326444d91b3185638e444e883118d22c744478ba9141a473c44b928128e2523463d9013109a5e9c07994dd1116226c44c8889271e63340f8876d0ec263fc727976f0ce6198c2be85751e7153768b394dd1ee2567c8ee91e12d4651d4ae08af115f254445d98df530ea301c9a9876517ee62b49748bbf178d4a06744889aa6a7222c444904511324d4c727846725023e4c32b865b0eee1dd47cf981cab83222ca67976f2b815e7e634889917fa5bcc6069457320a3eacbcf920eab83213c29795c11daf36dcadc58cda6a6226c447938f01f60e1c0f898cca82b225c71c889d111a16cc942888ab1ff63fc4445771978e4ba2adcc5b32b7138e671c97711b6a36c4a0a8ed72f5e414c44b8fa311365afc4058805264e149483f940b2c1a38bab5fce3920a6226caf095492e11414e71c831711354cae2d886010a4e4caa71cc89111322224a0a88972ae25dc476b97af1c72629494d4e3991322224ab882930a3619348d98e390646226a71cd5c50f8e149471c87ed113652e4a0d883f1076414c7f2888b2f1a4d44b5f86a3230611342ed92d2aee33b5cbb894151136638c18b984b1112557cc40888aaee3) (ReplayFast.packedGroup 6 0x52747504dcd8b2216546e64ec99d92459ab9ec373271152eea5d8892b13f5eac32696012e9138e607a8f34af3f46cc6dd54bb913652ec44b979f1c72222c0a992e0a9772224a5d8899112e627c447941b06d64bfc44e884d111e2224bcf864d2a8221844318e391c3a2244445973d31ae19a4ab392710e061a8c7d887b3246e20a429285712bde39b4954589f912e38e40a6989eaaef222c33486352515627e44592e12f3d52ee44b889d2976627c444979f1c72387444598d71b4e5a12c4fd79f1c72223c0a6888b25c2225aa5dce39029a222cbcf92e1112d5e7ebcf8896a37f2834444888b14464e4c8df579f9c723874bcf8153250a222aa6ed2c711253f1e2948fc6af3f224c4448e391c3a602cbcf94dd113a326450691cf15b652ec5d48b1b1d8e30ac8fc888b1446627c9c98ff1177e567c54796a32aee44dca3a95731f7a2ecc9bb8bc728d22a84c6c946915422224c248bbf1752602cbcf94dd113a226c56d8b1b313e2834445939314463fc454791372aee3ef45d98bc7239e52ec76391f92b3e5a8ca3a957326ee32646159001070231a4c0091b3307a22545fb95cd230250cc6038ee32cb62bbc7f1921730cd636663d9013250a53647f1889517ee485cae69181180e6362c33cbfb30cd51a64449849177e2ea44488e391c3a602cbcf94dd113a1994a34889b15b62c6cc4f8a0d11164e4c5118ff1151e44dcabb8fbd17662f1c8e794bb1d8e47e4acf96a328ea55cc9bb848f08e260c4bb78c9910c621447c08c2b257a3b94634983d17ee5734c7b8c2b3092227444494dd2f3e602c4488e391c3a199444d92bd18d228348e78adb29762ea458d8ec723f2627cacf96a328ea2efcab9888b2726288c7f88a8f226e55dc7de93771dca60f444a8bf72b9a4604a1980eb070e44a41b89627310e2ecc5e3848f2ede11c464c88511d663f446038ee332162bbc1a2818d031e4674821803f221204b4a1383052eaa52d42719193237163de63d97a720265f0cc7b93ad2cdd61264498e3930163874c2494dd163628348e78adb23f258c4b51888911164e4c44e8ff114462a3cabb947b17522ecc6fa990d2e4a61bca5d8ec728ea61d4bcf8c99113622347f18af11856602c8c0901329b22fdc5fd96f3319a537458d8a0d239e2b6c8fc96312d4622244459393113a3fc45118a8f2aee51ec5d48bb31bea6434b92986f2f3e602ca6c8bf717f65bcca5d8ec728ea61d48c08c2b28ae39dc71c888d029e054444d8c991fc62bc41c0934318d25054a6c8bf72026222c334848f2ede30ac5d4983b241e2efcb1a8d212fe63eac6038c0ca82b2a845df9415241e6412c66cc7b319a2efc9079415154203aca0c5849a8b62252a6ed79f1c7205340ad889d2a76222a87ac89d21ea43f2bcfc88f1c72053470e928511153b8e6348ee317f6301cbcf94dd181a482cc244e39913638e44495335a66a49947ac5281afe64b3aa95c3812a5538e64448e392502494444c980b313a222c44e836b20025bd44318861112e14bc427888b0cce123c2dc84712ede5f0c9959831233617fc96886a11fda1fb47bf56f5891e1934b7a8f630aaa559c9cb589d9c7222749409251301616e44448891111662749f48e45112d627644b925111322224940888b301638e444e848f0c9a16e433492ff17ee2ea495e8aa11ed628348b398f523c24e4c511989d1c7a51d47d6836b112263247be976f109a3fe444c889d25fe31ec95e8c99185661ec2a580f3180e3f4c74e8bbf21ae55cc71b4ff9951e3fe444c8fb725fe31ec5fb92bd15423dac8b398f523c251d47d68c99112a2bc44468c6b18565eb40798faf180e3f141328bbf17a655ccbb8973727624604c0492e72fe6633a7fcd73d31b645bcc20984b24e2559c7dc88610e061a8c29285711bae4fbcaf792a9105239b2722c89d1efa3c246dd4e6d8f964d4297fc38106226002a0ccc991856506497f4f8190561f847c0583ba5be3264c1d91c918d231bc736541594462834444888b272646fcacb8ba9282a22429d6cbd317aa4eb47228ff92d5222a2928c889250238e444b925129b22254721889328362fdc448889d10a21df4bd38c99177e404c63d85c50cca301c50691cf2bda2a3c8fa8f7123ba30ac5d4888b144655dcbb793932a765f0c8d08e8b256e0694acf8adb23c244dcabe94752ae63eb4bde8889112a506c5478c2b141a5eb40ed925f1f5e522c5509755019a47ac63491bb2ee15ef658d95cd28f647c45d99771178e31a495e8aa1242e6362928ce431112225c44983812502222c2478e39113a21442e2866511224944a969571300246ccbde87031e96635c21697ad1d6e3eba928c8891c86225c4498e39113a57b48008c69175228348e78a8f23ea3dc48ee95772342567c8f0838125021994445848f08e260c4bb78bbf2726288c2e28c071856224456d9137193260048d9983d112a2fdca9d97c3068a3f8c92881a52afa2c6ca3494752ae651ecae688631f5a2ecc8f88bc728665e7c9bd905125b61c0c382926721be5814b7d95b529154dee8bb8893070260041928c9915b6283444497bb2cfe018ca3392631c2e46e4baa937b1f5d46e6449838118565b04b4c969723722fec5508c0d29ba00fc7d58e711832306c78597f3059648ec69d579f977e301c44b95971dc62fecbcf583d913a20bcc1e52518702)))) (q (q (ReplayFast.packedGroup 6 0x31a49638c7b15e2022444b8c072ae242d4507911723aa51d4b088c2b2c1e3a6c8d98d71288a4744a739739259d3a6e44b889b0112224c9f18891111a3a6cb2180f32abe22649f28f9102ce2254b07954b258e07840e9820103f2422ca6397b1200a409cb1c88991082222c2dc95471c125b1442697fd302a18d4abb89172e814f96044970aa7c73a6c7c896431126557c44c8f75113622340b381e1011203cc0e9908b11160bc47119509006e0dcc44b91b32e1622549a688412b764f8c44c88951082152ca6a93e5222244746b982652af54f8e9f180cf203a63c436e86cd2c666032c78c373006e0bc4044911d04ca5a3ac45c54b0cd2622ab21ce9b113a16e44498e092c8622546dd8896ac87226c44e80f30112225cb22983711323ebcc3995d12c863f1274dc88d11360224c195293a5262272c79d8f311354cde99b8e9aa6bb4d74c7854e58a9616c433294e520495d76bae9280a04b14bc812542baa7e50aca9f989326d244da898c89906d6033489892eeacbb459c55093b52b715aee88b95109d9b59f4766980725ce5aea9b4d21b2d3156e6adc93692cb961e6550973b2be6486cc3c5117a22e4b9cb2e517d8f8245f2c21c42d1ddd4a0663d901323a1613e70e862f234d409696c9746a8fb51d4a3e4eb3ab3e62d475955239e1662bc8f94f9191363e449a5888cb1e34b3ca2b93ffa8664ffa7c8cf91112a63c444e85b3112e548c8d9928911256236b94988d20493e4644d8f91269622327c8c89711260224c788dd31f224a2444c91b31a41445e5118ebf222e222a70cca23111659dc70c984e9a4322744289372aa8755ccc6a931b1f5a550ca198d211b924a049ff4e1f9c3e226444a9843113a20d444b86f911164b840a68897113a21349d38e091f61387e44488973086227444a945b0df253642e88e1d106a526c3be888b1c3e224c44d889729762224aac91b11d12476c84594712bbd3bb644b86f91dd9610ec21889921de224ac21d843297543be44a88411116056c44d94bb1112116444b974d2a125564877954523660cac8ed848f2ede3bd4c41826b2eaa378c7278ef92b46442a8d8c1db01e646c484957c79e6a3b8491297c722353db6a5d889b26d603ccae8889b01e652ec1748f6caa873624a19966f2a864ffaa8ec89d0b7e1c14881547dac2262b475954e58f8e5392c7fc8990efa222432c98ff28f93ff644b8ffd11113db6018808f312244ec1338faeb1c3404c9ff58f3862e516289ec895112e222482290ab2279407e1918f010702361a89ecef5227949d6063948aa7ff56849ff9274a14b52ec44d83732b4a429493c901ea74f226c9d394baa10b3eb460692cf28663eac7559003210949d66b4927531e5421684298e118f63db4a8e51f1a3fe47c2c70d2df31c14216b5a91ff23925d2c8e592179ad24b5c90b930aa39b515cc3391cab1c347246b498e0a3e347c48e6974b23964214646921724254a768d9877d25393f46b6995c89d674b3c8e858f7a8ae619ead08d68b1cf50cca2b98e6a42f404c63551d3a0c2474ac65ce8323a5521675391d2a0c363a4753565fb0a23a9ac73d5a127fe639ac49d8ab31253e5e2ae905eb127624c7cb965e9c2b076c70a4f7db1465bbac6cd8d929756096578888d1fc63b42947cbab251e4812885c8951082442a89cd1391c993a3e747888aa8fb52eca3e98253071588642688892c42585c26d888908b2588477a8fdf111219647be9061290a392ac54cfad2c2262b460c8c1b285a62a4c4a506f9116136c837587fb0fe632a873c4dd21cd3b8e7b68c7b261546062669180a0cf419c4888e9ca303132c78858e79ad25e4cc7355cd9dea167cba150efa11619a48774ec1a39e3b247b893a115e23b04adc91d5b1724754abe562191121964b1051d1a8ae39dc8fd8e4123a25d2ac1ecc8d210936266038d889f8f50bc7e355ff9b6a36dcbaa95ff2c054eb644a8db51b6e5d54b0194a705bd4746ad08d692fc94a5e56d9296a70b12ac2529022aaef18dcabb56bdad7a4e145da91d09b7337246dc93ac9daf36bc76b545385f207bca2958739a2661cac74d1cf31d2459ac28d1e3308e61428e6cc9323994b5e64992d6a10b324c842527599224732bc9cc912f2535a664892d6a3e331c463f4df5976a37d2720cc991c81472664c91c8ab8f571c8f84d899b1247c27d6cfad23e147b6ae391ecab3f36248f651efab8e47ba766cecd2b3d59f6b3e959eab9f573c6b45697ad2e2ff2904d20911255cf6b9e888ea52f4a5c93a5469a8d222528cdc5b1233534d669a889ca0030bc473f4e61b15e398289ed39b2279631ec63889aae7f5cfc44d532b90ae4caa97fd2ff1135563eac7889ca3b70e048ed55d58ca25752adbd5b711393f3e7e7889c9e5f21347975623ac462272c27d84f2be56176149985ca52f3b2494b58498eaa5a62940d28128ad636636b86d122e5580eb0188949f8f3f1c725525586464952a59cee7275652ca82ccab3156a5c9c82c50f7913a209442290f6aa4f03acbd69526a8d3018c0a88d8ea6ef226c1b9926327113ef6a0d8888ae7b226c44494bb263e155cb9e4e6d913a1c0c3c28fb0a27308b489c5161a8ce49529b5c08d240d385615382a91c2a3b829b9c89d0b664dca747c42d1d1d523644783731d1252349b5513da27a4582831cf7d20c557be1139340a46f) (ReplayFast.packedGroup 6 0x225c44496ef11165d34a3892e1111e1934334933529764e9c44b889b11125bbca38888b2e9a223c334976f258e0dcc7ba924531ce2fdcba497ab0aaa559c93895e11dce493cae295512c2e38d48bc8571108e214c71896b6ae932224c738bf708b2225c85a94bb274e4d5444d96ef28e2222cba6888f0cd25dbc7db864d25c24e4c5508a23180e0ba41498f7d1856283483092c718f6459c1b990b9239e054c7ac97491f0e2bc49d0925d18d25974b51951128ee63649738bbf2eca5e4cc5a963d251e4c6ac6cd2452976226c44b8e4f22f21a84c6c827f22420abc8789081209d4cd644c8317266a55aac73d4bb274e4d5444b889b11125bbca38888b2e9a223c334976f1f6e4e4cb6a8f9d1446301c7be8c2b258e31ec506916706e6473cc7397ab0a96559c93895e1151e57149a48c691b963b0486b980524ba2efcbe988052b3d639e9d394bb11365bbcba6888f26aa225c4449471111619a4bb78fb70c9a4b849c98aa11446301c7be8c2b141a41849638c7b22ce42e48e781531eb25d247c38af127424974634965d2d465444a3b92d725ce2efcbb298e7263659cc5d592051f822a3a96bc8971112222c334976f1f6e435cb08943323f63904ba597e51ad25684a2b92cf177e6352ab6c89510824e9c44b88891c9e3bd4a4d8693054255b2c02d805112d4e9e44e93a711321df463492d7111e2c7460394bb113628348e78897111230ac4458a2327265e7c7348ec926aa03cc0ed938b1c2e55647b88aa118f642848ed92e130a652b47dd908b2a460244bb7975115e24e8492e95b92d465444a3b90ab25ae288c506888911164e4c76491cf163a4e9c44c889d0efa52ec9aa888f11364e2caac90a1112e076c07992e11f760244a56908b2ede5d4492e8f7127425a8c550985315e256e4a88947723b65e7c61588310a3a3e6cb1082970e063d2ca4990632eaa371c2b09390ac4322747cd8c7b11162264809877d18d2301c44b884d2b025884c7f8bf717562efcaa150aba1560a5c37c949317ee5d54b088bbf31624d72855d2d7111e076ca5d889b06e603cc44e93a7113220c43be8897109a222488195810bba17548228e4f21564794adf8e5b214a52ba9d3d2d7111e225c44592e1029a4e9a96bc897113a2134a5d88890b724b5cc6b92d71eda636ac6bc899306e20c473682970e0a0ba416b97ad3082222ac6dc88b113a222432685b9091e636ca5d889b06d2225c42690d531ae4c7c33488610d463f7c3c5952b24e238843d98ffd0ae24aa296bd79f111547368e492cf23995e7e44b889d109a52ec44488950df220d4bcf864d0b723ec48d9950f1c3e4c7abcfce1f111d4c5e44c8c69262e5e7a771cd691dc64b5a6facbbf1bea60f26c4cd892de65392c1ed7932c7b59ccb1e559faeca6354bc952df977e4b7aae7cbbf31a93aae8fb8eaaac7b62d4b1e95cea6f347b49bc959eaf274b3ca2b95a11ad25f94ba5979323f650cc6c493792b8d4c2ebc9930b3079407eaa49332abb3222c21595d92551498616c826704ca378c8149260b07b60f480f52779136224471d8d7524ed3c8e79193e5113a5274448922723a2226c1b488972c86223c44e85b9247e36ec42691b32ace1e2c3c6888b1c5619a4a5b964123065b4cac495d92625474644b8f2327ca2274a4e9643111e60dc44c5227912a489c44b8f2327ca2274a4e9643111e60dc44c53e59e46224c448889b2abe0dcc01b82f1053e0a7493d911d2d020994b4752dfb15a4c6c967966f28ae303496f545991360c5caa49458a5bf3eac96f4eaba3f63aac9f2555f91360cac81e52df9cee5ad496f955ea9cb50cca2b979fa3f64f96ad0955f9c82557a8e6d1cd2e953c8e44d88911e460bc49f2803706e644744499643111e22742dc970f112e5e7cc0053e591220bc416b8083010e40a401b837330024474b878892aabf35a480fd7e52e955aeeb21888f247e2a845478a232e76478c58d96ba9d632efc8f34f239e46226ab5dcaf12d753c8e4498895112200dc9ea8f23044e61ccb8796809f23590c447854b0c963af416b58e7ae6e59bc6c496f331cd5c7e4478ea12a1e5c7a9e8d67330fe58f4b3753f3824a527c9f94ed79f3a222c2389700a42b033408c50e185da5b94016935705b2222ca4f8f9d08e2438499d8f2129924852afec1d92bf9590eb21852f1136225c42b8ed70c0203cc9e8932b11153b5e76b889d2c86225c42b8c071136224c85b80891f222a844458a2325c211c475891e32cbe407ca428c7b03c203ccaaf94a903a6226463485b10326404c9f297c3177e22545fa8603216a539ca728a8f2e764744b21889b1f224b84a5485b101e619bc29790792d2a59a4ba351d191222ea4ab88c2b141e3b348f091e72c22474496797372ae655f48da8db30d425ea47d251b5954247acba291b4a9cb2264a7294d520f2224276bc89711360224b22964310ae3e44297888b0cde4b8476b8f6b279a03ccaaf8e0929523f4cb9a86352ccd4f364458f6b2c863e4476b889725c219bc44d80892c8a16cc42b852f113220c43be93cd2b023484727842b2952551c31a943d25513dae44b96430112224cb2292ff11323ea49638d20a6bb435c9ae53e3913a440ca4e92beac873e44550889b2c86288c449955f27c6224444c93e5112a5354547973b2b7621045fa91e331ea3dac5d491e12026)) (q (ReplayFast.packedGroup 6 0x11c4735527385260bb433285c5218a0c5ca6b88971116612c7f3847124e6203c7354f5585da19948628897111611c47aa854b0c9661ec78e8ebd296e0b647ce94a29eab226c44b98731eaa225c4458471218a39448268f9d214e52747709373311222627aacf551132622470f4f55a18a4dcca968f4aa47f48fc9d34e6b85be3e74941589fadb23a82bdac3c32f425ed2862c851112d5e6e4288896af4703ccbd14f03a3f24c04781979b218948a644a822b24515b56b218157230d54660ab9518a70b12b48a350b7a43a392a768ced123ba42dc56d91f8a28f00cc8a35381a7024dbc9c1519786e600dc08c4d8386d64d929dfc1ed112200dc1b993bf1b06465aa15ca8f2855387e44c97e73141471644a82ed1d71602e9d3980aa47f590c91f888ea9bb53744479307238a52ec70f829d053e0e6471d4e1fa976226c70f8373238a22548ba93a730161df44479547112e21344498889111619a49d69245300a4fbcbf495c523b61a8c3f687ef20fe49c41948f592d02192432a8e53213a392c9c291829c3f4e9cc0591c50efa223caa38897109a387c449889b297622241db96d5313e222c7ce9245300a19a4a9d8e6b27de3974ae291db02a65eec7398edb0fda0dcc73a927125523d547778f592ebe13843928e0b1cce4be28e2cb1b141a473c9d38adb23f2387c8b393012d46403cbe98bbf1542225c444888b1446614c9c99297238a0a4c44a8bf5180e42d4c6a9785259e5a828e2ca0d1112222c9c98e1f274e288c58d8aa130a64a5c4479307239e2b6c8fc916726025a8c80797d3177e52ec44990b918f6602c8098897238a42d46c48bf531aa5e146b48b1b141a473c9d38adb23f2387c8b393012d462224445939314462a84c299297177e36245fa98d5201e5f4c44b91c5216a5e14b668c69185650ccb6d9457180e4b3a6b4c88d15de4a14b8c88572cb638742e093db18d230aca1991fb1c825d2cbf28d692b42515cb9493d12cde565cc84931b24164bcc5d5980522f210843bf86c730195a8663d889b274e602c809901f18d247dc8fd8e412e965f946b495a11856515a6c4d1c51112223c445848f112e52ecb6a8f9d1b124e9c70f88932976226c4478c07260e602cc4f92452daa3e7417497d5212e30ac1db8897238a42d4b508b1b141a473c56d91f922ce4c04b518bbf1112222c9c98a231542614c94b9765091e403cbe98c7b2026054cb669293231a5ba4634905923665e34bc998051ce658f472e91db313255747674d89911a215c29791e91d1e5fda8e2c889111e222c2479307274e602c44b94bb112a5b54c4f8f9d248a47149d38e1f112652ec44d8895111e301c983980b313e4914b6a8f9d05d25f5484b8c2b163628348e78adb23f2459c98096a31112222c9c98a231542614c94b8bbf17ee63541db96a12eca123c80797d3217231ec809889702a65b34949918d2dd231a482c91b32f1a3624bc998051ce659ccbf991db313209f4767ce751d9d4716446971910ae14bc7478ed5249647129edc89b2e130c5cb84563fa4b23be2b66c89b2b1f0eccac75335a60e601270fd4bb26aa224ab00cf091f614e9e9d38892b17f49c4a8153a7913652ec9d398bf111e5d34aa258bf911262fc44d93a72c02226418b8e1f266a612cb66888aac032224b0098bf2976226c9d38e1f06e64b1cc5f889510823dd444484591136193499a889711164c1cb1f93db2ace49c477395c5293644f2c5fc89b274e30ac444864d266a52ec50691cf112e506cc5f8f7d313e0a4caa090d5180e222c51193072e3e16c42da85b71f4e4e4c970963f27b63b247db91b3062e2bc4bc4925d1c9631ecbd5854b113231a4b5186a3151e0dcc9aa8dcb225249c4550947723b6599490290d71be94c2ead0930a9b135cdcb378d88accb226c55a93030ad2599299ad3a7113652ec99a888f2e9a551299ac8892c02225c99a93a72976627c44a8e1f1b5e36dc6da919b111a226c1b99459266a4e9ca5d989f112a226c444864d08a60dcc4208f752c19516644c831728b2612c7d088890c9a114c445969f2c1b22546db8daf1b6a225c444888b09b644f48c18ee6b13f225ca5d888928365b54ab6cf9d20dd4cd699a8e1f111e4c1ca5d93a7113655b444c933301ea0c5c9639459313e58344059436b13f222499a94bb274e4d5470f888f113655b444c960118562c6c8b38aa12666627cc7a96a3239e49744468317309631ac9638c7b17ea225c9528bab28ea2c6c5069167154263d4b518af1111e22244458a2327266204b2e8c072a224b5ab06c89b11320c5c83f88972c1a38baab6d3351c3e223c98394bb274e4b1c44d8373112e55b4a1a956724e25712a1ad33529764e9c9aa8e1f1636459c5508889112a223cab6943531ea5a8c97388971f46149461591d32ae22eac76392c721723ac463d90b517ea226c4459853269a62040a99895315a5e1498b831728b255947e853179636459c5508889111e50d4c7a96a3315a225c85a8c6928664c5ca2b8c07259d4c1e44b88891116123c9834fd1a0fe3f42ab6d335185652ec9d39355141a2a848e98e1f1636225c444957117563b1c96390b922ce3ac44478f75112a21048098c7b216a2fd47278ef52ada1a84a4d8f9d1dda1bdc7738c071116288c9d58e8f2c224e4c57898f52cba5a8ca8892dea66b52ec44d8373274e) (q (ReplayFast.packedGroup 6 0x226c079815b113652ecaff929b06520caca2696eeabff226ca5d93a7314e224c7eb90b92cde5534511888b11124e4c5068ec915b6602c44b95ff06520caca268f4d29b62eac711954523b6123c98392a7300a215c4468af11fc6596c95a8d97177e4c6aaffd50929754a9e95395fea9b7222c7a6889b2976224c7eb954d2f5a602c44b96ed11121d94711954520f2476c247930729b653ec725852b2aa21f149229603254f5d54abd54fb9112122c22788970df6602c34a876529f64a9c806554da97646cca844d379a6e52eac53c893314e52ea6f8cdf1111a55ec234954c9b230ebc17a8d909bf74e942a58ec2a1331d9484c4de988d222543a2939b2eda37a46fd97cd1c955eb6a5d889b2f5a0a7cb738ef9205240f2b73c88b29ba52ec83c96e724725eb4b1b93b7113653740ad808f1e5a0a8479795450a96419c44a980b112e222424796512bfe622a797d6372dce48e4bd693b7113653740ad808f1e5a0a7c14e8897112a52ec797933d283a527c2a58f411dde1e9c3d785611f2d4ede44d94dd02b6023c796829f05420a7444a980b112e52ec444837303b64cf4018941d20f24edc8e1949f2096123c98380cf215a57fc95495dd2c2e49148bc84df09c2526c349885320a25fc4a368e3123664462b1bd7ad11365374a5d963731f64f127e6cfcd1ffe224ac7dd8fb112558dea6e928911255eb6bd696372472226ca6e8893060e0e148cf83290656513416a57ad9126226ca5d836324720df48945637a472226ca6e94bb2c6e224cbd698a3207e0754a28949721f140fe0ad81d303f2525c87c903eb147628c44b888d10ae222c6a792852f5a58dc91c889b29ba056ca5d832305ae525c6b590792739628e6a797ad2c6e222c16b92391126531c44b888d10ae4a14a6e815b2976525c7eb939d1ad55eb6511888911164e4c5068d4f15424ed49d388932c6e2b6c8e791f91d924c0491c88972dce225485a8bf529ba056cc0594bb2f5a628c80796a3252e51dc615909521da384c17782e52b6247cc577965b177e565cc6a93d12f0a62349d693db18d23f5c9404e13a472225c44d94dd2f5a4e9c0ad94bb2c6e353c449808f011a40a484a90ed211630ac56d8a0d239e47e4511888911164e4c764930131465a8c8078aa1276a4a5ca3b97b128e25b9c44a90b517ea602c16f8f9d060a301cb08903f03f22234942885708e247a42978e8f21d62efc3508e13230a3d4c82298d527b651fc9678c691b3140fe453903f2a1942560ea9451292e42526a7d4bb314e224ab1bd6371a9e53740ed9074ac6f52ecc538892a0eb225cb738895216a4e9c56d8a0d239e47e4511888911164e4c764930120ea2bbc95a957d23ba477cbe98bf5177e596c6cb98d52f0a226ca6e815b30164eb49ed963718d2301c9678c2b25014eb6445888d0cde224c44b885724725b9c44a889b29ba056cc0588890efa1be4a9d8fcd011e51c4046976f2052531c9d68d949a9f4e9c1d592392dce225444d94dd02b6602c44b94bb11120f2c0d18d4f1eee0e9c3be86f906520caca2696092106224c0ed8fcd02f64c1c06794cd2a2a42026a7d4dd02b60eac1e5904ea103602c922889b29ba056c44b88891fae44a48ed95e721021fe4c025081912a579cb0190512ea61a84840904ea473226c07994dc9b333ea494056e7913653749d3815b3016225ca5d888905265ba417483b7253a5b9c07f81011126222c6cc9471011a51340df81c305be40a4af79239044e5c0c6a78f9d1ce641bc9f7958b0f8e49148228e59273e3e4c726866f1cf2357c82a4d99adde52eab73d4bb11365374b73832906565134b7756e7a97653740ad980b05264a7417488972dd25bbc16f8f9d111251c444b94dd2f5a224c83794c71b2a5dbc84596e69b2b602c44b8d951fae57126cad80b1fae60126b6cd6d1b2a36644534e33913a431471957f5913a359cbfa4ddb8702376a6aec3732441357e6af8d5d291535866b095acaf433974bd08fbd2c8601a40ee8d632db15e8633285c5218a5e8444488970a5e222c983848f08e260c494a8889112e4a14247980b0efa4e9c44d94bb1cba507c98f960510c65bec81c923302a25a0414895ef29265d54c0256d99f7a5b6433285c5218a3ebc44b96451f3a222c2389283209a18dc24b8f5e9f7b5b6433290c529763ebc91b8fbd1f3a4c1c79e52958aae226ca5d888906e6123cc05877d0a5e171444b90c524e24e24c5f940908924a52c5fc52f0aae499c3518373271262fabd0c89b2f42587c7f38dd2ac3f1714bd0949d218a222c0f682ed0cca3494c3982d7214e225c0438f9d08e21c0c3828e8f1b0243acc4d92671c96218c43088091d7a3954294961f0ac6387c2fe97ed1bda3d0cb8b97a724663d56a339800af431714bd0888b03da01a43328f55010e3c747708897205e11c47ae4f1d9eaa3f9c862888b05da199472e8f1d112d3d5695f90c50b8a5e84445889708e207b403486651cba0a54148926321c240bc7ae57a1af423d54445849709323c22bd0c88b1eaa1714bd0880924064b8c7a58896af433d54bd08471112d5e8672e866505da4314bd09283010e5282bd0c2ed218a39ac77098892f413d567aa952d05260bb433294d72fc60b7cc698896aa5b3d5414982ed0cca3974862952d1eaa3974939889aaa5b2264a9694d7112e222c7f38f4b1e3b) (ReplayFast.packedGroup 6 0x50e46f886952812393c9c187ed2fed372644b888d0a5e215c8f486a31daa5d5a78dc88d10ae3c6c76a57f78c125fc2944d33311325d344458897251203ccbfb56dd91162234238904d1da95fde446852f10ae3b0ca6396d12fee540a944d28911254a6618b9298a66703cc9994dffa0fe37fa8ccd0a1300136c644b974d1b6246649a5888d2dba36047ce8893258a429c9e298869b635d34b218adb1446611c8fc8f47141e222c6d88db32e8a3b249808dc923ba07740448aa126064ed4c55985723be5c2c9d28dfb1d862a3cade86290c6a46eca3b9133299254c48a0889517ea2ea4c56970d112e301c85a95c7259e224c5df9671216a4b1caf08c7b18d2404ca808eaaa2675c2cba693a51d8618cc445842b1e2e4aa444b570b911610ac78b8eef2e9a590cbab80f32e162b6c511984723f23d1c507888b1b6236ccba28ec9260247749818aa1276a62acc2b91df0856372478b85930b4a375454795bd2d2a44cc86e91bb175231a4a0194772e1a22545fa8c2b2e6e225c60395c7216a438ca1992cf111a2bc4a2b91bd30fe30347d5990126164b1c449530b98f6404caa3930aae175d34b21975701e63e7456d8a23308e47e47a38a0f111636c46d997451d924c048ee930315424ed4c55985723be10ac6e48f170112225c6038893177e5f4c615968f2e162ea444a9573216a4b1c63d8eef222216946ea8a8f2b7a44cc95491bb202631a4aa3931b1d653c5eba680891e2e222a7a3c88b1e8e5d340448f171a6e5dbc44b4d37891e5d5a7a3cf47113203cc9994f47ae9a0224a6b8f471a6e36d4823974d0112222cbab848f112a56ec0ad97532c124ab47278d830f02579c44b535bae9a0224149935b060a590c8bb80f31d76056c0ee962b1c2e47ca6c1c8952e9a590c0ad975303ba03cc6c195eaa55b225422a92ad1bca416aaf5d7b12bd5411e6da8d371e8e5d3444a95bb2c8607740ad80f31b06222cbab848f01123c5c8d983290656411c19583291a6e2254ba6964303ba056c7a380f31b06022475d9051105e413c743852f111a060ca1c809b1cfd3a1e828832323662254add888b2eae123c78b8e87248a4a9c44b4e879fca1eec8508e871125411eb0490471c92017c80a8e79255a393c72f95eb1dd63a44a8380cf00665b3c0be8d6124794ab644584db25da4ab47c95047912a5d5c9ab802d293e3a44727904725da4ab67ce957a9d2357ac77595071d21579e44a888b091e3bd4af3905b1dce129c8c14db59a6e3d1cba688952b76590c0ee815b01e6360c0448ebb2eae222c6da92ad01e63f5c44952ad8f8e149495691b306520cac9579051105e413c7f294091126428474352af8a4a1f1cba6964303ba056c0798d8301123aecbab888b1e2e4abc8bd9507019e381c74896e1246a026404e88911c925dac3f090152d0e39e4446918510922154bb98f9d05c14ab629288952b7603cc0449753112e582483f95c50f023f0c09596d31dce4ab49254e879c2e44a4abf83712232033c74393fb21f235b269bc0f31a6e458c7eb8892a2c7225c14f829d112a222cba69757091e03cc0448ebb1e2e056c2929163112e222cadd91b3062e4f14ae2935721421fbc3f6949f2afe4aa495784e12bed458e83f95c50efa458c896812b1b360d941b888932da6492cb8c95fd2c72552c4534d37912e0a84ba688952b76222cbab848f01e6022478b8ef51da64144953961728da4f149ab949f2552129c25790229b07360c04c92f69e8f222cba680891e8e3c5e84586691e2d3d1e445974d2c865d5c247808901e63d1c69b88952b7637ec0ad81dd112e3f349539245253a57544498d37112e222cba69757091e0224953929d01e63d1c6fd82f12ade5a3c01b8373053a0a7c7ce926128f25e0488e55d5912257543f197811c9e45e42ca85910dd24d4415082d701364bdca69911923665d4a9a8c897112a526cc4588532fe151e6ba68089053a0a7c9d194790542222c44a93250b1e1654a4d931120a220f441c885328da4d449e293712c914a7669b8895019e14642898e4f22f21a4c44a8ef51c9e222cba6964302b60774044929d1c4a585c828946d27f65c440ba832905b240a4920809927463e7489d9169243251e294ec89511160a84773960905ae10b49fd92a920a2129c82d56ef834a50944464d37ae9a0a4c9b1514ba48a4c94727852522955d3644494bb1136225cba68895112634dcb77980b05264a740ad96e92362495483c908b2b8a6014983976f28e25512b77d06f28e25bbaba6d4bb2e9a557c8ba980b105e225c4268889111655346da8daf08aa1d14a789624aa9b225caaf884d2a9a224c44d94bb3016495483c95452b8a4cd2aafc15b113652ecaaf8bf525360ca4195944d2ddd557ea5d955f2e9a52eaaafd6ef2976557caa688973016224c44d94bb2f5a476caac57adaa9a5eb4c0588972dda629c449889b297622244458f4d01e6226a7a6cfd71e9a536ca84954520f2123c98392a71dea491472798052aa21a4c7f288570a562234c068e530df640a476993b724d56036445848f1c966034728918309463be4254926b20b5536ea6d8bab2bfe225c85a90cd274e2b6c5119847111622249c98a0d1d923dc498091dd23c2629c55093b53156615ca3a94bb11263f5c63d98f318d242e4c059013180e3034b088eab259e5cdc5df9572abff))))) (q (q (q (ReplayFast.packedGroup 6 0x3d1ca8f938f29ea5c9c55a8ab3028a03ccb2181db01125254aa591b11c66223410091af208222628d7c0cd2c763f2a719c89d1c1238caa8fd4f51e8e37dc44e538fa71e3d1c44e538f909a225aa7ad4f5271e226c44994bb3016225c44a92e7260621343be951f1c3a46bc7a3888b271e226c9d38893112a547c70e91b10402225c42694bb20f243fca29980b0efa0dcc0ed8ab5156616840a285a725ce4c0c9b590af112a0ba43be9727300e2acc72d8db708ce4f0476d822d31da098c8a88109052e6174a8b948b21ee20ac92096ef22d622a2857d699300a5eec8b0948d20a239447368f60a35f22342e291af274e224ca8f8e1d112e213444d94bb06e6076cc038e5b1db660228d7d48d300953d67a3889cb013396c9e0822d111a4c0cc048ab3111644eca7a948b02120ba4131551fb0161df444b884d274e52ec44481db156a2accbda951f029a46bc8578f4721ea538491b80912ada524aa8fd28511154e3e9c7936311293616a658d851c5144ee446852f0cde11948c2538f9e8e225444b90cd1136546414b938f113a1df4bfa884d29c20bb489d538f82b64e3c44e551980d2590c0ed88992fce0f0ca8c951f314144ee079806903b60224a4a8ee103a618b4445802d22765124a509370a71f38740a6938f21e93ae66c28eb8a513209444e5057913a38740a69057271f431444656cfa04e5b3aa14d4291c9562f607d98bd271d605e8bc827f112551260ee80892892450a960c88b112e11c4b80942f258136b64468dad302d3c4644b873f0eea3c427abc4671ead5d36ba6889aa8572a84547973b23c62b6cb0c8fe328553d1e44d974dae9a590c0ad81dd01123d1c944889505260edc176973100d25f6ca9891c51aa24db2944d289258e224a7a7c88b111a11c4b6e904d1e9d4a26ba692891126056c04480f32bfa34c444b8d91266622646fd87c72e9a56ec0798893251234c4b21815b03ba367c6ce8da107560f2cbe294f72f4646cc8ed957f22315e8ebd193f523213646aa58d909bf737ec448974d2c86056c944808901e657f4999889911264d6c6988db103ba222caa588971dea35741508d911b3e36741d581a32f8a05e406380cb24823be4811935f219e352c7ce8e5f2c953576aa582d705ea3c5c70b88a69b2303ccba690271b22385c4534f1787560f2c1d38d71209d37eeba696431bf603cc944934b112636c478b8f4702b60774044888b1aba4c64b70969520f252aca6f80372282225c69c806502da352c76d8e5f2d8e0884815949f215a3bd472784671e6d37eeba6928926964ccc44c8db11e2e02244458dfb298e47843c091b3112e5d346fd888b1d3a37fc85087ab0f5a10b46c3924b1dce587488251e1a3c22ea4ab7968f053a0a8414f8f9d2746372476151e1ae9a4a24a6391b302b64ccc44c877d2c72224c044954b1a62478451a8a33016a03cca0851e1ae9a590c56d8a23308e47e4944934b23c64c048ee91e1298e46cc0ad933311321df4b1c8893112e42d404494d717ea301caa58c2b219a2a846988fe3202631ec6348f47141e4ed4c55957d28fa365c70c8af101e63aec70b91952bfa58a2a63d74d11260224a6b8bf5180e225c6158a2325124d2c8f193331b62222ca63832b01e659ac77a94e708ce3cdc4488ba91ae23ba279bd74d011255bc79b968e9dd32efcba6964315b6288cc2391f925124d2c8f193011fc643347a38a0f154236c444993331856225c603808929ae2fd4a63832b01e659aca73921b276a62acabe95731dd25d34449808929ae2fd46038897216a590c56d8a23308e47e4944934b23c64c048ee8fe3219a3d1c5078aa11b624ccc61594c7065603ccb3594e724364ed4c55957d23be5f4cb08815b2bfa0ca4aa58d31113231a45df81dd06a20df46c894eb114e0eacbe2817900be3924940968f04d65032940c891175235c4ab99281259e5cdc0658f2a9dd342d48ee91df2fa658440ad95fd2a9634c444c8c6922524a04967973717a60dc408a90271aae3ba2b35c8992cd6476c9dd54e79132491485a974d2c862b6c511984723f24c047f18c69177e224c8ee815b0112393c8bc94e70d26563471693eb20a23f9442b904f15e23be495a935f2afa5bc48ef97d31a865844bae54c7ae9a225c04494d7266622646d88f1702b6222ca6380ff02023be477d95a32c3a5d4c448985b0d2a1f8c7b38e4f20ba50a483b92eca98f5d3444b9289269637ec99988991b62056c044888b1d86531c8338ef52eb655447f2884d127e51b48c79051054242eca50971caaa3222cba688971b624ccc944934b1d86531cbad84671bf6419c77a88992f62056c04495510f82600c15093111fd23e743bb87750f520b647b797f0b007225c44c888b2ade5874ba988912622413434a9802aaa35d34a6388970112535c99988991b62056c44595511be6417c29880cf22ae517444b8ef51fba0a8477c93111ca23e7472582d908966212a2ed56f2ea65172bf8d7f12175600ea148ee6aeb72264922975b30066192b78c899248a59acb78905eaeb75ec4bad946c9b93225c8d994c720ce3bd498894550f5e5b4c9255289911a225c42b888b08e24a248d99333113236c478b974d2c86056c0ee80890a5e4614a2196ef2e62372444584711ca24f14b0e904d2ead37266e48f9d0eee1dd4b0e957b05b25a3c1c8936f1122) (ReplayFast.packedGroup 6 0x200c3ff88312b66530446881532c56453c1be96c3214535466a8923f1e4616e433497a72b3a41fc7ba95c51f7e4a2c727855508564f1c77b886131c935469778895052635bcc39902905da5f5484b975902a60edc03481ed2c56421c8a758e58d465c5c9f74fbf911619a444b884d08ce3efca51904d31c9421e1be98009adf345468b8d6ea29728d4519921b09de452aaebc15304fa09dcaeb58438cd23ffc2b2855f0ac6610c8434fd59faa224c94c88989fab3f5444c8317300243047a3888f2a8e222c6a88899112e2134a5395810cd2602c85095d9261e393c2338def203e58726f7cdef220d529e407881521453f5644c83171e8e612c4475131b01607b48985099911e17143329088a1834b1c4495555ab3a225492093832aaa43043af87410e865b7aacec84d0fde56726a8c80b1026428aa35d0e921794a6e9778d131a32020c77d532da65a225a76ec89d112a3b7494d5069912a1d048344f09913a3c24a35509d9ec22272c4bc7411b9a625c84e52e38b9a4b8abe5d07f2515352e07a935eabaf406c0f695d71a955a662368896a06b40d47264d65819e03346b25763ae764ed45478ff1141d40de06594c0a2b703348ad526f81ea021c9ab56dfadbe6192b2bc3712cad450e05684e3228548ae91581ed01d649bc0f680eb206e5d8a9f0c2ed010e00b40f6806927c2504aa8fc38701d6033cabf94d2ac7f020c96682951df2536444a5727a47e07b444e972728ca40a4b1f5727913a017c14f8083202a05e40c4904ea5df3d1ca6e515991320dac066915925dd5b3ea5a96ceb1c331a444c8c7b31c14d9637c8896a7c7225c9f191eb26ca2244b9388950d1e547cb4c80651e8e227404492e726060774b2186f91dea5f2c0ab80c702ea05f48288d5121323f52be5d7cb26065c9c44a92e71dea3d1c44e86f927c647ac9b288910d1e433444d80f32a3e5a640329643294e46947ea889920a24f5c9b3836b02b23ecc72457cbae4e22547a3889d2a3e4f8cb4c806523d6022497393032c862acc16c8f9d2f964dfc446944f11155f2e44a86f9019a5f2ca4d8898ae4f226c079951f27c65a640328f47113a0224b938ab51566051497381dd2c860bb48bb88971126374caa5977d1116229c7c783bd280e5b54446979b21c14f8e44d93e31e8e2274a8f8089156a2acc2d081450b4e53d407994c51d1a61ac4308863309e08044458e5b077a0f04b598e631bfa4ac444b8f69108a119ca4e951f0112441c7ce8faea5634f8c72d83bd29ea03cca628ab515660514c27951f011261ac10083c12d660bb40348e8d0c6e07749588f9d1b1a225c83794469cb753d47a3889d01e6547ca628e8d10c6218431b86251cb622649f1905101122ad455985a10b4e4d94448889521924e6c44a86f9112d4e6e8d2939b1bd63efac27d4f501e6547c044984f1cb622649f1905126ca224479880f32a3e53147468f47113a223497396d89e63225434a8f30a98b3d1c44e951f01120534a62814d29ea547c044984f01e6396c44c93e320a24d9444888950d2a3cc2a62d2bf293a531272dd3e31cb64f04866951f0786225444d80f326ce0dac8c5814d02b24bac79a82252e55462ea8f889b01e653d4044984f27c641447a3889d1d1a18948c590cd01e6547c9b395d129ea3d1c44e80f32a3e3a344308863156a2acc0a29727011261ac8d78e631bfa613c06681dd2c86017cb438897293a21146eb92a2a3172234bcd852f23154f8e72d93e311362264866951f03ba590c079936722620c6479a92eb20614f8e44d936511224f8c44a86951eae3d1c44e951f01122ad455985a10b4e53d4079984f1e6260cc312863710c2218c86495611f3a3efc6fb939a9e633d1c44e951f01120774446979b1e62377c8608896a7c73d5c7a3889d11364f8c8bb80f32a3e0bb40348089156a2acc0a281dd2c86053492394c1040258ac08496b3015a36347d753e3911a1df49f18f47113a4b9cb6c53e3a9ea547c044984f1e8e4f8c44e54c581e6547c0ee808929ea22347988f47113a5e6cc2794c51f3a4b729f1d833111a5e6c9f14f579cb64f047a3889d2a3e20bcad988952daa0bb46c28ee1112e504c078951f01120774a6293571f3a527c4458f8f1ead48867ce944f912e11c477a944ea6cb225c44d90cd01e6547c01b837326ca22649819221156a2accaf281dd2ade3d1c044889d293a56bca8f94f501125a3c7ce82f1006e03cc0ee9371293e547ca7a80892d1e3e74ab78f47113a527486680f306e600dc9b288992fd6613c0ee8f312f36440cad9933b2e654dc64469833248e222c31b9371228251240329698ab5f378c77088951dea56ecad797b8a9372254417949aaa3f52eca8f91b32a11547e44d94f51126547c0a691b121164c0c07981db156a2accaf2980b112e52ecc038f47113a213499c98051cb63b6c769863701223eea769c8891116136c44b889b25525d54a4f856d1e514ce69c594baaa3f52ec9c5888d2a3e225c42b852f2976224c83c9303156a2accaf2980b11124ce4a04966304ee3b4c44b888d10ae226ca5d93a706e6076c445909130113b4e44a96f91dea1be441784551da6457488f551f9e8e2272a7ad4f52a3e225cc058f472809547ea8f889aa28313a426d9140aa3f547c44951afac86076c10091aeaa3f53d4a8f815b20ae056c704889caa3f)) (q (ReplayFast.packedGroup 6 0x5a6e86092a0b07f3874a80932f112a49de1489042a07b4304c438892a8e7226c8608089111e222c3338087218a38741688d452a020dcca399801207a38ec93b983f24ca42847708e571aea14bcb688589112a225cac897c32d36382c6f49616a183356c6be927aaa030a84c134f13912e215c78953119f3a0b6290ed0a1223542f644793a329294806792953b034a5f0a746c88f01e63a32a76c6fd06e635d414e959129da4804b4d888ea0133c94066885703da11c4c0090a12da23d6ca8281a5201242f478a9241243a5feaaebd643274d423e79193a69fab4e9c56d91cf23f15f96809980aa397472c6b897e4ac8f35c4b2357099ae25c22851d0a311393d867b0889caba7574c44e5175aba62272bd0d7a11139526ea4d889cae4f35c4b93532da65a2272910d2211139426684c889cab3b567444e50c5a18a2272ac7cd712b1d48063be889c9c8335c472056f9adf22272955d2ab11395a26b44889caa7754ec44e5345a68a2272b4ecd712d3961eec3d889c9ecb3d9444e4fc99f9222726d5cdab113957c6af8889cadb735c4b6d4e099c122272772cee511393bfe6b88efea7eb4fd444e57e9afd22272714ce2911395916b22889ca71b4e3444e5535aa6a22726b3cd6711393cee79d889caf835f0444e4ef19de22272a71d4e311395e46bc8889c9d7b3af444e4df79bee2272ac8d591113956cead9889ca81f35c4a07518d9ae24632a65d4cb1139528ea51889ca8cb35c4a325359a6b2227278fcf1f113939be6b88e6ea7334e6444e537da6fa22727cacd711f29413e6b8904e9fe33fc444e4fdf9fbe22727bfcf7f11393e6e7cd889c9e973d2c44e4f539ea622727accf591139463e6b8918e9aa31c0c44e574d8f16227287fc82711393a7e382889c9e1b20b444e4ffb90022272805c5c9113946062e7889c9fc31df444e52fd905622727fbc83111395b76430889ca963218c44e4edd926e2272868c78d1139543e2e6889c9e0335c47805647913a591c7a3888f1126222c33382f103da4a6cbea82d705be40a4a3288971fce3e74182950f21a23b748c783ab10ae11c475b90eb296239ccb6e970f30015b7673a90a106fa229c936852f0d465b747fb818b03264bf292cc32b24b15c26b84889cacc3598444b5067912e119c78850a38a9619a4ae98f61214637dc43090672222226c44b8fe11dea10b48c0900b1ff5428e2a58f3b21463c34a5b4fe18a9619a4ae98f611fc23bbca5b855f1d3d3d867b086f9112d3d862a586691ec210b477785952ba624dc79d86470ca65b4c83391111ae2225c996884d21fe3bd43ba8fdb11521ec4b114f0d9e1a14ac2ad8ff6aba7574c4495601912e5364c0555d39136574cb00888aaba7226c6b8889729b22264ae9884d1ca2382478a80f32e9a5742b00d6011ae2225c6a884970c6e18b49004d51912e1be442686690a963ffc8888d711aa23ffc2a5906701e63f4a6a8cef531163f747b08ffb2486402c4308d34ac0335c444c94d9112d3fee44b86f9109a152c334932d1dea622c7ce8fdd1fb63d8473992431ff653f2805c8972b3a1be44268d710b1e16442ca900b265a622c7ee87751ec222a492188272c015d36c0596431132056481851539fce02444474d719ae2226ab8dc891112642e45df8bab111a3f8ca9f931b2cde2b6cc4c88972d5e42d4b8d5661980e42d4b304eb99d72454a6b8cd712e9a223a990c89907660c5c9908d509ae3225c6b8953b1115354607791309ae3222c6b88d5122ea4bbc7a3888f1faa224479182f1006e0dcc88e908f1faa22446b89472a11f41fc334950f1126423caeb889722223a741ca884d2c3a4c427eac88b1faa354497795bb1ae25404417917521821df47a3888f2a8e225c4268893211e3ffc2a58fc920fe19a4ac0986530f63d64bb681f12aaa610c0a992f69ae33544977832906560e646b8987d1121423e44590c1112e21346a88fd50efa3d1c4479547211e395419595db24b214c4a21959d0cd241fcae296d30f761ecc3e087c30d46570c7b08e4b10c253a499b93e72815423e97781ed1116225c7ea8d512b7620bc8ba90c10efa3d1c4479547211e53fc1cc829f2a923be493d98a12bd649bc016949f0cd241fc95495c5299241149c09144a11f054c44590c125de225c4268fd51aa256eca80882f22ea1df47a3888f2a8e429cb0e8305060e4c3484782f126de0bd44489069270635c47999491210e48fc71f90651dee2184c0086690d465c5c751508783da05f484394eaa92335449778d7122ea225c7ea877d265a476cc00508fa5de587473f8e57065235448ba90c1112e2134445930d1faa1df47a3888f2a8e423c99691db3001423e426877d310e3bde6d9888b0cd241fc2158ef725153cce44580cf2a9e3ccc8db908f0cd2499494555019faa3544417917525de0bb41498d6f2a02054c1db8069112e2134449987305be222c8148f9d261a5244add93b32e2a59fcc598d650306061c0c581892e06396482a55019aa24bbc7918d71247e45d48608f47111e3f5471f85b905260bb43be954705be225c4458f9d109a5404bd3930d269a19a4430907f251663949334d51a5de43047ea877d1e8e223caa3889505da0a4c6b7889330e60b7c44b888b20523e744268d5125de22541498d6f112661cc814888b05da5f5484b97591faa3d1c447954720a2) (q (ReplayFast.packedGroup 6 0x226c1b583191c554fce93193f31c913c36066960103da226c786889724c6536472b97e721453c3644d836b0cd2152cb0093f32ba143fe44b944b1e0e3ec487f8f0d2b025674334854b2222574c7ee86a31dea1d1439f8dcd27de1494b6f8eef1c1e625c7ac84c11c8d34d644b8d350cd2152cae9937d0c8e194c44b959d28963c1c901842d1ec23bbc3f6858f1e32622c7ed90670f5a588c45458dfa82e07b456d94d5019a0dacae893f3a4de00b49f9500398d6226480198df1dc6472ab89c88b111a225c238866723d25c4c42b92490d461a8470094b72e02457a827c17311d205f29ebcef9202a3922b83d0b52e0d5e16c569784a3db225c60391eca29b03340f6914d27ad619e0329866a293054c02f8083053e4524b3f8189209d40b6c2297ff1eb6429aa94c88b08e2199424c842d209a5ffc7ad961cb04b3e748f4551b9f5a546cbc25519912a546444d58b7a8664b3ca2b9012a3f74b3c8fbcc6928ae47dc809cc7b113231a480991faab8f0c5ca6a57b9912a393c77a868f2f713e46aeb888f247e19948e455a9a74e0bb4aeb888f01ea03bc77095a91f21364e44d836b30e63cd46c951eda3da571c85a98b6ac732fdc6038faca82f22345789416acef4ad4b3b5229912a0a449144dad86624fd28e4c52f2ccd390686d84ad21d53ae644a8069076e0a4c1768eb8acef54fc6cb8b1b27c659dac33c1a102e55a2e0ce968aacaf4bbc17a9656b1ef50ccc7b51fba3f6619a915d2ef30e648aa80ad01525dd48ae9778293076e35bca32501581064052c7bd1fb31ed619ec3391cab1ef63dc8e54d199a320a4c1db815f28c94efe07793be9a3f347c9155527aa4e5da277dcefb25dd590e9d39643111d472e8e58e412391428e8518894a5834b04446571ba11e5c6ab59c14d2d654ef684793bc9d9b3afc7664f4591323d1444e4fc78a963f1ab07d60f211d6016c02980a9f234e9c7c8889c9c2b575c70a525ba4b62222943d287113536966d28dac9b0b56cc6c2889cb17b0534c5e4ddb9bb6226a971c88f25c62272bdac3b72f6a22728a3d14711114de69bc8892a03f407c44d50e7a1ce222ac20d5d7308160e68479839113948768d9921caa335464c0556bbad764e9a9b9d0c526e561eeaeb987a9fd75d347f54ed9abae3b6444e562dac5a423a6b8c1531ae258e2a1cd5d72871501eaeb9406a4fb575c93e53d1a7a2224aab8d571211d5eceaeb97b2a9ab53548475659abae5962768ced130495666980900f2b3135f644d95011afa54a4447829d218a0a4444a8d751d1a382470e9103265e41448164d7d8522225444b8d7d2976226ca76980aaa530a4444a829d2c02226c4459529214235f4c0055299afa0a4444a9501053a224c44b94d9113254a4c25852f1e4a5f0c33390c51aea3d6c96c85891c160dacb0b92212b22433c9784f5baa02454c7ad8d45052235f414e889529ba223cb9f88993016225c44584710cce226c792980106d65e0c85092652bb25f0c9e79008ae7f351414e94dd111e0a4444a94d9112d53766a28291112a225c6be80892976226ca76980a9a8b3d6c8a982d11a8a0b4ca8094dd0526431444b973f111252ec44d980b274e3f8485e8893299e14bca268d151fb2222cbb7916103b646c483c80c724ea510ca0498fd28493f662978fe1218a223c79292db2f423f64828937724c60dcc70b96812902031c850838524663d94aae87c91ce63ca4a4f8d2f1cf662fc78f978f2f7644e2a26d73f0a5e533c9d3889329ba0a4cc058fe1113652ec4448897218a3d6c8a982d32a023b84a268d2d11165dbc447953b1e52529494a889ca94b3c9496d97a104fa09dcb0294a4a84b509489d527583b649d285ed73f29764d54449573fa9ba0a4c7ad8d452a020224043927b1136223c93195d11132359c96d54dda9ba22547ad8c2b1a8a5cfc85e889aae7f49eca269601111d42f644a8897216a301c5fa8d15217a222450694bb274e3f54b008adb111e2c744458a232726224c5df8ec92172403c98091e72d4658449aa8a23112e42d4603929731aa4b3ca2b91ad27465654b9f98e0a17b225c85e94d931122262a6ec89b2a023d1ca6e888b1126225c238889524f63954043888f1eb6454c6a2902930ca35147a394dd010e40a44458893111e3e2c83f96d0b0cb3e2cc3295250d4650bc8d158659116224cc09889710ae11c472a888f0a5e498c83f986530964b1c44c95030d465904a178e4b1daa5f0c87480c703da06940be51a3a346392ac32d8650a5e215c23886670b124b64727932b1c1654148c281ed0b864ea4ae49320a52f2a849da9296a397472cba54f5b9eb63d1c14e94dd02be49ea7adce1d2a0243147ad980b265e225414895f5111e3d6c2979501218a3874c05932f112a0a447f09103112e52ec44491531a8a38ec9bb96811ab6428477095031b521eec72893070d465a249224f5b91263874044888f1116199c04390c5112e11c47ad983f1132430497f8c7aa183222c70e90c128e6022444788972b3a5f0c2388c070a5e021c81e8893177e2ea458d8a2323c62a84a428ec72cbe226c448866722a630ac1699501113231acc25908921be5b74708969b1ab23b8493d889517ea35e485a8f1129fa36e46a4974323ce473444e8d712c024c04c7a8adb0b8a5f0c79188352ce94736b0896a3286655cc8fd97372399) (ReplayFast.packedGroup 6 0x4f5c37b86a32ab662da9ebc8971da2225485a8bf5180e3d1c58d8aa11fae571c56d98cb06564f1480f832925de40045d48ec71d06288c8f193012d4651d4b08888b214e3e7418b91b311223d9c447854b0cd2444477a945511321f8cadd832327ae152c44c8d131ca23f1cc6f92c0a7af39249eb91491cf24144a14d04d28514f1680f81531fae0cac977832924f6348c9e2839131763f5c9e292ef11264b1480f8d231fae0cac977832924f64f14449935f0722054c8aa91b51542224c76888951fae0c5c44c869506564f14a80901f02a64bbc194927b064646cc44b90b517ea301c6918f471636223ca6a95711082583ca228a8f1d8a283c0f6926f005a3a9ca4291c71116288ca4f97b91d223b343348eef26065a4cb5191df0b4a5e7468c811cb177423c449935f22a946d65508fd706564bbc194927b278a224c9af8bbf1da2225418b88990d2a0e44a80901f02a60c8c8d98897216a2fd46038d231e8e2c6c447854b151e3b140f69155005a3a9ca42888b144655c4420960f288a5ee4748973b141e4c0cb4991b51d9a5e74c5d91df28ee6354b088eca9faf224c7eb888a9a330dcc896cba92f093f5e7e1838715420e147eb912d112e3b4444a90b517ea301c7a38b1b1a323a74896836b2f613a7656d98cb1d063a74547837106e62ea476398132f0a5a8c8b39300af0b51d4bc25813a03e35c47f18aa11e8e2c6c977953f302654048538a23060a478cb9d90593155604e44a8aa11a463d1c58d9167282e604cb3191c731253a7644a8bf5070e0dac5508adb3196407c6b88f47070a0df444b90b5180e2c6c9778e9d15423a0c9808a2323c53a76b5191df2a720dc41b9972d11222ea4a3a96111cee4b3c74e885722ce505a74ec3871e8e42849778e9d2a025c3c5e997389d3b223c2a586691d3a444458d96171a82283c5119296aa7342d4a9c94772c224b0663490b5185650cc8099457259e2efcc6a57b19856423c7e183871e8e223c55097b11fae44b444b8ed1112a42d45fa8c0716364bbc44c94d52ae2210434a8a8f141e534c1b991d320c2471c5d48ec7151e31a45118ecd2d4651d4b0894332026515c96798ad2d7616c42f097c29a33054c80f4ed1a03e0a4c7688329076e4632768ced11a2a3462768d8b325dd5e16c5697851d974b3c73b501f912e223442b888b15de407c5478ecb1da23d1c4478897258222342978f1317ea39bc85a94d71542224c6038d2316364b849f88adb177e3c0cb5191df2fa6584473b92cf2c32635273bcc2b28ae39dc96397092025407e44692c10a5e3c4c73794d71126225c7a3888f11164fc480f888d0a5e3d1c447854b2162225c6d28fdd0d461dfc3a2982a9b4b22342978f47111e152c85888971b4a19949778ed5296e10b49989845205a5ffcabd936f1be2585a80fc899203e5c22960c89307020c8cc004f139cde225c7a3888f111a19949778293111611c4b0e904d10ae36947738f13258139be44a8897111622342978e6ea9af224c44b888d29ae224c1c392ef01d64b144458fc3112e22347a3888f25de40a49e28e53214e587442b8f4ea9af225444594d70aee39be1498f47111e4bbc6b7922b1cde3f949f854d79e8e223c33292ef205a535a7a7d8250d463d3a691c8971a4622641d98d2311320c5c8ac502da2a6232c8164d239126301c6918d291d6a5f3cb8c829317ea2efc76d8ba91e8e2c6c94c8a2323c62a84b2f962d15b64c04b5195732e6e4b3c69394851d8e35ecb088c2b28ae39dc963562d9126301c6918d291d6a5c641498bf51a4e3d1c58d8edb17524a645508a2323c652147638d7b2c22597c44a9501177e30acbe78e5f2c5a47ac80f8c6929aa50cc54792c72e76515cb3e9682a58f4b1c80f9012ae334bbc8538f9d2e324bbc44991ed1ade61cc68c9702a3db3d1c44792ef214e3e7494c888b23da11c48268d291a4e2c6c76d8ba91542288c8f194851d8e35ecb2f8c07177e348c6158eb52f9e22545fa91e92c221a8cb478adb1c764d5a6ffcf75111619a4b4794b7085a4a6c6ff962e9d73222c23891e9209a1a8cb20571991163d1c44792ef111a5c6442b84711e9e3ae437b8f129c774c04b415357a8ae39dcb6d568f9eea59028f6c15323d95c0e6b798b320525c0a8f6cedb2f9e34a46938f4716362ea494c8aa11446478ca428ec71af62efcc7a96a32ae647b46038d2318563ad4ac7922b18d22fd4a199737259e515cb6d529b911619a483f95d89db7224c9778edb2536021cb4792ef010e0dccaa4935704d644a294dcedb053a4a6c9e28e3a9db7224c9778d291a4e3b6c94d82f105ae021c81496c7044238eac5bcba91e8e2c6c55098cb1d8e51d46348bf51856505cbc298ad180e62da94cd2ef247e3ae47a3888f11263ffc94c80eb1132595c0f695bb258a3a4c0a992592e4e3be482883ab214e547c18383052d9e52d40ce968b0246025c8274e93a5de224c9628e9325de3ae47a3888f1116223433384711f3a5c4caf48499092e5f9ab89cf4725de3ae4447889325322264add838701d655fc7ce888b111a199c2388893070e349c694971323d2170c2e08e730d46554ca5b8f791e360a1475b8dc31b7a4432749d0a7053e0a749e28e92afcf47a43518f1aa7e73c1cb008dbb1e2a453287fc8932e9a4bfc87f4f0d819a226c1b5960103da19a42a58f0d27e6)))) (q (q (ReplayFast.packedGroup 6 0x614cb7c96af2e365ad48f89211180e4832750d00b111a2bc49d38adb1136225ca93965aa017402c7688ea122a6225c238866f313e223c95a888921ce14bca5d980b1fc23c1ca498fc32eaa41e4a044fc39da2225c2388f072976627c4478893256a226ca498ea122a6602c7f0852f0cde22248739755248a48cc047808d2bde519c9d18fc2a0173b4444b980b112a516c80588892896526caf8866f313e223c750808f011a454c44d889329763f848b090792b8a60a49554ea19da2226cc4f92b52976225cc058ea1112a516c70e8e88a56b226cc4f888f1eb64ad4744589f9da2224c44d94bb112e11c4c058fe11e0e2224b00848f0cce2254174989f2a0235f414a8f5b26224a0c8ed9680b13f3b4444994bb2c02225417486671e4a2224247889b112e11c4c058fe11e0e627c16b82df1f3a5d546c094a3248a14bc90092851d1e48cc1b991292f5603d486f938d1f124d1472592d32fd25224c0295ef208542a670e814d21514ad644b8e1d029a4a1289bca2311163b449d38adb1136225c5068889272644dc7648a8f256a3fc48668aef31564ed4a938aa0a42f4f44b794e61805a00c4a5d567795b622345788fe32ced45f686b917d1cc147feb5a91ff242e472a768ced111355c1eb8388969da3224c7688aa11856301c44b8fd7203e3d1c58d888f25de552407780f5214e3e7451198472cbe478c8ee934d062e0c8c1949029113231a4c59923124f64004966889517ea22445d490b51d8e5cdc5119847112e5e249808adb1eea3ae2b9bd6a328ea5844a19901328ae4b3cb9b96c12652583c02f8d4cae6f5cdc5df9572a69b4d3472b901f1fae55248c690511da241fc7a3888f25de222c33490a7060a0c1c7ce80f501de236c78088972f56054c915965703da563c6b88895113256ec94d95831df63d1c7eb97ab112e3b449779549214e3e7483f901f231a41449a68e572b1e054c915889525363e547f2889901ea03bcb4e888f111619a45118d2316365b44295984d0f0210acbd394092d26368c24791e69b473f5caa4901f2b1e054c07a80ef2d3a3b447a3888f25de222c3348a23214e2c6cbaa91e6ada33d1c7eb97ab112e3b449779549214e3e7483f901f231a41449a68e572b1e054c915889525363e547f280f501de5a74447888b1446348c58d96d11b461becb4c8f2115b6407cac78ed11446478c7a38b1b111e170c8c74f219e4252cca9c969320295b467688f47111e4bbc7eb9549111641fc44b97ab269a395c8538f9d203e4634828958f02a648ac44a929b15b603d4077969d1446478c58d8e4b2da2463a77dc89105e23bec01b9021223a454c9c38e5d02725c3caec8ef5302e465c6df945508ce50a28f3d539202b283c94b518fa82e54e294dc899111e222c3348f75296e4a6c2ec85e721bd4d3644b8fd701de4bbcc598895216a301c5fa934d203e55248008ba91e8e3b4407a9231231e498c5df8b1b1446611c550965f23c64054b5195732e6e4b3c8ee8ec723ce584477f8e76a02b5e240cb9014a69b3f5c977954917a65c3cc00529b91324a6c4458f75211e1a549a696411bfe534c21695891b6e45e436986c51d093c067eb8ed11542301c44b901f1a463d1c58d92ef02a648ac44a8bf5216a3c040b7940f019a2264a6a9571151e283caa480f50196040c8b391d320c2471c511946525aa2accb3e979d010652acb5191df22593c067808adb203e054c91588951da2225c7eb97ab1e8e2c6c44792ef1aaa46cc7d487810efe50bcaa48fd6a85f563c8538f951f3a222c5118fe50cd252dc8f19539282e14bc747942f304a3b5c77397c30f5a4bec79e4f01819a2262a9ccf4716362b6c7688aa11d06478c98096a33196225c80f8153245622545fa8c072a7135567eb95491da22a8456d8e83112e407c0a9922b112a42d45fa8fd71aaa033c6158c071e8e2c6c977958f214e3c0463483071446478c98096a32c8e4bbc8538307203e054c780958f15b6033c17882f51e2e346c68b83291d025192b23ce7f1a36345c19494651d02591ca0b8bbf2b325d94c6a9379259e50cca2b96da9d033d1c58d8ed115423a0c51191e326025a8c807888b075e407c0a9922b112a225c85a8bf5180e22445d48e81151e604cbc24f17a5de3f5c6aa927b2a963b445508adb31963a0c44b901f02a648ac44a90b517ea301c7a38b1b2002288c4488ba923c63c5c76393012d46041482c8a8f2e76624cbc24ed181d63f5e7eb831711320ca419591b31da2225444b93c52b8e407c0a98d231e8e223c977923f2002224c4488fff0d2a4b140f697271c924144b1f805f1a3e40d2ae3d3c5203e054c7eb831711320cac977832924f60c8c44b8ed1112a42d45fa8c071e8e2c6c4478aa12b8e2a3cb2b88932002552c4488ba9214e222c5118f171f3a0c1c8f1965f2e764164a42967d1d8e5a8c8f48f6708e24134b478adb31265e127b3ced1112a2fd47eb83232b8e225c9e288930656407c19492ef200222445d490a71446478c5478aa12e76054c78b965724f6552c18390591e8e2c6ca428ec72cbe59f4b5190b5180e6254bc251e9a03e054c44b90b5180e3d1c58d86a323d26254bc255c795424f147eb832906460c5c19591b3112e3b4444a90b51e8e2c6c44792ef2b8e152c56d8e83200222447b390a71116288c7ce86692222478c77a93012d46) (ReplayFast.packedGroup 6 0x59bc98d8bab28461b2c8b857a5a44a223cc058fe1112e3c1cadb8889091e57bc7f894bb1b2e225417493a715b63f548eb900b2c6244dc4468fe32afa477c58d953f28ee2fdc5df98d52c72224c6158a8f0cd22bc472b829124ce3d640f8981918d250cc80994572de64f448df9596b0334e9c81c8d171a36226ca5d83c31e6a643cc0c8d46abdf52ec912888f1b2e225444d88932bde402c44697a502a24ddabd2d7a5297648944478d97112a226c44995ef07024e9c805888d11123fc48bb82e91faa58c489b8fe32afa2c6ca9f8bf7177e63541b98c2b15b6475c8ef9477151e225cace8669091e2bc4c058fe11e0e481cbd294bb244a223c6cb88951136224caf793a72016223444494c3112e5674334848f30163f84783905125fa4e24bef9051297648944478d97112a226c44995ef07024e9c8bb82e906e6402c446980b2f66446cb4091292e7a0cfc0318ef328b607c4b3f9517212e5f5413e8103225e53aabefd2e32b6e392c9338e51085a49a47ac8e490d9a1b240f88fef2fbe460c9fa84db2d21481e7d898271d3e5f5493391bf1eb2565c324865527a2446c97f9681240e425c6038347068631a469f9085224a3994c1157a5a97648944478d97112a226c44995ef070222249d3917705d2225cace900b111a3c1cc058d510d4639b482892fd2f4a5eccb40973d1fb605440318ef30c9259fc84b93f92faa3992bd2c8971e0e602c912888f1cda1a8c6a888931b2e2254444959d091e402c4468fe1274e52ec87e8e1d27125e9434586cb0d9a1b3cb4687c70a4a1efc3f69535207645c492081f12b564fd4a8b568da0162234912888f1b2e222444988971e0e602c7368d511fc243f470e938929765e9436786cd0d961a2c44a93a725fa5674334848f2d1a245c2338da720162234912888f1b2e222444988971e0e602c736938929763544bd286c7112a4144351889b29860ba426e90451fe63a526d3d03b22e249040f895ab2a2e5c5c9fa568da0162234912888f1b2e22247f88893112e3c1cc058e6d1aa23f8487e8e1d27125674334848f2d1a225482888970d4635446d3889b298652ec174980b1b66397c8bf95a70d8e3fcc74a55a7912a41449d397bb30164bf4a5d889b11260ba444b88892b4e1afc9de901b0d8207c4b3f908d1d5a490475298312d9245cab46d0451b2e225444b8f07301639b49d38d511fc243f470e92fd251252ec44497a50d161b2c3679171207607c432492412b56545c06798312d194e2644a94bb113657bcad3945b26ed3fce7f9938901ea3b849e55389913652ec1b993889d43602c7f088971e0e4fbc3cb9012a8b752ec44a82e920a24e9cc058ef328d148969128c6928b63a8480590789e1b3b447868e5321fe34d487f889b1e1a5804041805f1a260dac76e8df72dca225ca9d93f3243a428abf2ced127e53efe7688fbf11393c1e7688f069b2f3b44b0055a99da256a2842ced1210960fe768983ea4033b449004dad9da236b2868ced121a145d67689174a6cb3b449b2889caf433b44bd0532d9da24cb26c2ced11b093c267688f08aec73b44bb1889ca5c73b4497150999da24262aceced12b395fd676897f4a18b3b448624f459da23d12736ced11cd94dce76893729f033b447c0889ca1eb3b4487a565b9da254eab42ced12d09536676894d8ab6f3b44adb4fcf9da23f3aa9bced12a6d4b6e76892dab06f3b44c1b4dbb9da236eac47ced1311d434e76890d2afa33b44be8587b9da261eac2aced130a93f267688fc89b573b446d54e099da23822772ced11dc94fd676893f49c533b4471456459da259129c6ced127194a36768928caa6b3b44a9a4d679da2359a7f5ced11fd53cee7688f3aaf833b44be050f39da243ca7d8ced11f613bc67688ef0a9c73b44a7157919da25e4275eced11d7950167689404b17b3b446fb4fb99da23ee444e4ed99da23b62ad9ced12b65532e76894caaa2f3b44a8b889ca9c33b44a7054a39da2528aa05ced1281622729acced126b1609e7689826a7333b449cc537d9da24df2997ced1265d3fc67688ff09fbf3b447ef4f7f9da23dfa7cdced11f353d2e7688f4a9ea73b447a9509d9da242727acced11eb135467688d50ae9b3b44ba657fb9da25fea9c5ced10ffa227274fced11d3d3fee7688ffa9e4b3b4479251819da24602a25ced128954a2676892889fc33b447f052fd9da24bf2a30ced128c13fde7688ff6a2073b4488151019da2440287eced121f95b7676896dca9633b44a5857b39da23b72a87ced12a1d630e76898c2a0f33b4444693a715b63f548eb9631226e3f8cabe91df15e2602c7f0889b112e52ec0ed90792f664e2cc5e95c52cb65d3c6cb94771da231ec6158bf72fca573cb1c93ff28ae301c9675225a976224c44d8ea1244a516c7f793a32b2a023c7e28faf04d6378a912d4bb1126226c1b4831922363a84a5d8291244a09a4a49545ba01622347508ed12976226c44b980b28b658040a68fe11e0e2224744907923624e2ca38908b2b8a5dbcc029755011e3854a494ea19da22254805888d1fc6580458e8ea12b2e3b449d38fd52c6244dc4468fe32afa225c44a8bbf17ea580458e953f31aa4f44b79976515b6475c8ef97d32976224c85c90b523de226cc058889029a4f8c7f08c2b1d12549ca4690792362515c8a98aa118f6571484591ad2ede)) (q (ReplayFast.packedGroup 6 0xbb44478f25218a55a4449888b112e11c4be185df0bc65e2ca9b92b9271654a4a5190b6aa6f223c79292032a6d36069d3965b2f562254a05888f1e4a431444c8fe11126222c9b98fe71b02440487e97d122de4144ad993d3018e49ec72b94e31d3e225ac2dc8991fc21f8cc2d8f449b034e9c44c97ab112a0bb4a05888f1136224c95c90c51fc24dcc7f388971b024914445847121d6528c7ad92db1d3e5e449ea93a72f562254a05888f05da226444990c511363f8444b92b9111611c4a5193731fce36049228f5b25b63a7cbc894b9019e01a493c91132a0e48046bb988724ca46dcc3b91c8a7ab4e9c44d93d511323f84a5c80cf00d2225c792888b24024d047f090c52f4e3d0cbe15201a74e596c0f68087208648040be54b9a74e52e4afc917aaf234e9c29795292f213d6eb2d93a7112e3d6c17690c520a23fdc9c58e29298239ac93c8dad018e476cbf7921ea6e7596c9d3888f1136225444c8fe111160bb444b84711ba64ae468b987325b64dcc82894c124c6031cb728e6124b6506c74b54e1a74e223c17690c51e4a3f84a7082d6a9c7596c9d3888f1e4a5304067926729c64762bd5d40b111e5eac44993a7112e38e4850932f0a5e502c447889b218a0e04c6091b306320c6cb33854b1f72394cc5058c19c72502c447889b07026304850932f0a5e4314c2592d90b124724ba6961711155eae44c94d9112d6306a2588969c73502c4478e39274e225c792805f318138e644d8fc51c726002c60d65b289660048d997e4a65f4cbca258896a65f502c4478f25218a4cbc44c98c11125502eb2d93a7029a431444d888b28165eaca4a92471e4a18d42a986330aaa0614a1c93a72cb63c940a681dd2bae43149cc932f21a62264235946aa873225403497b52871502eb2d93a7113602240a6940b2142225cb228e891136222c90094ef2cb64e9c0a681dd2bae347496d54ef913203cc7e2540b9116225cb2d93a71136502c9a5852f0b124b6486294ef08e2631c44c92451fc21efc35086a31ea6393aa05d65b274e4d2c297858925b20224862940b288222648d9974d21a2225ca8c93a72cb6225c9a5814d3022585c4455519912a5464176932511161a84a7784711efe3d2ca5092b2ac2f225c86294ef08e2585c7a9cf531c165412c31d3a7010a618a68ed0512b6605e2b2dc89b1116225cb2d93a7112e223444584711a3a19bc862852f21523a326e9cdd3274d4ae67ce93111eb60b7a68ec88f112e596c4455215a74e07b41b59214a0070b747ce90e4acc3225cb3094d92005345e9d38d171a3a4ae286dd3a703e2077486d53ed913203349f64d13a74e344c68a8d1731423c344454d5ba74e356c8c353a7a74e222a7eace4928d3225414a9468a74f4e9c7ea900b2c6244dc4468fe32afa2b6c44b94bb111248944478b1b1fe2365ca9f8a8f17ee30ac4498bbf31aa4d54af78c071542515c8e396f3259e4f4460c8c1b285a6124c4c55efabde489444790d5113630ac6cb93a715b63f548eb900b2c6244dc4468fe32afa477c58d953f28ee2fdc5df98d52c7246b48098151029e224ca5d8373112a47fc07a97c724c547fe44d8889244a3fc444994bb111e365c44a8c0721aa4d5455095ef18f630ac9d38adb1faa475c8059631226e22347f1957d23be2c6ca9f947717ee2efcc6a9639235a47fc809815122ee0ba485c8373151e225cace8af12726602c7f08f07141a44a470b95d123b60e149178e611f025e9c8be979714463eacb319209181a5af4b4b50d5abde48944478d97112a226c9d388891fe245dc56d8fd523ae402cb189137111a3f8cabe91df163654fca3b8bf7177e6354b1c889329760dcc6158a8f0cd2123c578980b1fc2225c78390d52f664d546038aa1238e40e4b0297ab0aa6155493891291c2e3d2cae283851f6256049d796f3259e4f4478598af2d614ebea2b91ad20261e5c9d79232a0734e9c56d8fd523ae58c489b888d1fc655f48ef953f28ee2fdcc6a96391856225444b90392e9e22549d3903929760ba41e18fef31126084c488e611dc26064724574f98d250cc80994572de64b3c9e8974f25ce626286ad5ef297648944478d97112a0ba49d38adb1faa475c8059631226e22347f1957d23be2c6ca9f947717ee2efcc6a96391126226c4448c2b0cd2123cc058fe1112e3c1c97195b721aa39b4c2a985d24ce39447ac81f12072643c44492251fe2402c446888f1b2e4e9c7ea9631226e3f8cabe8b1b2a7e2fdc5df98d5151e2bc456d96f327a246fcacb590fa8ae46b4809823107863fbcc878f3522a2351c6c59778a1ab4894447980b1fc2225c78395b72bde365c9d38adb1faa475c8059631226e22347f1957d23be2c6ca9f947717ee2efcc6a96392976224c85c888918565674334848f25fa4354912888f1b2e2254805888d274e22247f890512f765e94c058fe1112e3c1cadb848f25c657bca5d82e915b63f548eb9631226e3f8cabe91df163654fca3b8bf7177e6354b1c889311360dcc615866903e240e4c1093bd2f4e3a849d38fd52c6244dc4468fe32afa54fc6cb8bf7177e63545478af115b65bcc9e891bf2b2d3a86a2b91ad1d42404c35180cd2fb23fbcc488e4b24ce49049318f0f1cc210b493491a923563bbc36595e52cd943567ac90d524ce3fec351988f27de36ac80b879718d250cc80994572de6) (q (ReplayFast.packedGroup 6 0x501e8888fe11131469e8d3889b112a4d8e9d3965b0112345c9b1954b05da5df403481dd280e45dc70b96b2a34f596c9d39111113202240a6889b234e536444b5111acb64e9c44d94a92cb64e9c772889b222236ec8ad88951a264d9418c8f35208640c444b8f2531414d96b2d93a726ca44446dd915b17ea225406681ed1dca226cb1d8adb151e222cc338e1d2b0a62f404188cb112e536485a914d02f644c48ac93ed012a068c93191551aea485485397d5060a430a792d365222236ec8ad8bf5112a2b6c547888b1dca42d6b2d93a7185653646358c07216a2c6c5508e831e4a58c4b5198cb23be288cc28941728ee5844a19944b1e0e2bc4bd991811fc6414478a8f092e9a12642aa91831e762efc25698d5141e5c1cc3c94572b2e4f44b3058bda6ca619cbd991811b76456c44a888b1dca19a4c5e984b20fe5e3c82888971e0e3f3c78484992b125b4caec9312af1f596c9d3889b2a9636ec9b298671c3a03340f6836b2f1e4e9cb2d963b22364a1c1c28fcaa6cb4e9c6dd915b112a3b940449364b0cf596c9d38ee5113644446dd915b112a344c5fa8aa115b63a0c06681ed06d62a3c4458b1b317a619c9d38ee5113641fcc258dbb22b62254c5e8b1b2c760dac445866915420eec70d96dd22364a1c1c288972e5a3c1c51197631e2a5d3486894b72bb257346dd8adb1dca2a847418a2330a24c04b51888b2e9a4344a5b915b112a225ca6c8c6b11362fd433497fb24865664bd58fb72cee546ac33d14d30ce017c88d95d124c6225c78394d9144631ac8ac93ed30a25cec9e08d75201e4c04c49961d2d4651dc98693df2a3536ee6dd889531124e9c176889b05b261cc68b92631b2649bc1358fc4b1134e9c6dd88951136020c0438f3531123b846b74dbbb1863b9444d836b111619a46dd91b32e9a434476c888b0aaa590444b4ed99db238ac44b95cd2c8136eec618dbb112d5736ac495cca2233b948888895111662247865111a74e222c44d82ed22220c64148822b112e4b0c7838069078648a415e944b1c4d44469d382ed11163b94334854b222255a48ba927b112e512c7ac8499092e4e64bfd950f28764c449964f59911619a4c3d915aa2eb596c8ba854b111619a472a93991eb2053c97253999116126424b94b727325fec7ef88970e223c1c7d85569aad256a48ad5363a74e4d8c14a93a2ab5356a444d5569acb6222c3349569274e345493d927d22b555a6c3d93a7112a0f0cab4527d9116126424b97fb1dca225c783854b0cd249f46e9846709963e147e99581219534569d38d151b2549f69d382ed111619a4c61927d1f36374c9888eaea45348a49d354a3912e3c1c2338fbf209a528c84e4ee5acb63b9444a9769257a536444b52bda57a2262772c89b1dca596c9d3923f22ee03ac1c3915b11320bb4bb4888b258a07b4aab96dd296261ccabf91292c4e600444b946729b23c1c6ad8fb1304e374cbea90972c3a5f5c7f383bd204e52d4b45926d28c33e4c3348467306b5c5cc1a4d5ba74e456c44c82ed20a2356c7708e491aee38a2aabd3a72cb648fc075838722b6226403482ed258a07b444b955721e64144a3094c1018e032c77097d51b0a532c7148d8f2cb64e9cbb4888b091e225caab934b1e0e3facadb989a9b1f363cb2d93a700d20bb4bb4888b03da451c69986691fce5aac2b992a89b1f363c72690432792448c1608d77204e431aaabd65b274e4d2caab8ba9247e456c44c889701d60e1c448806905da5da444592c503da387479291812a1e5f0493b92231cae0a4484e8d1b29b2363c828965b274e30ac91f976922b62264a6c8bf71cae52dc75a934b16362b6c511984723f258c4b51866924ce460c9be84ad141e3afcb2d93a7247e456c44c976929b22fdc75a934b1636611c56d91f923ba3b1cb1896a328ea301cb084ebfa3ee3afca0b98ad180e4b3a75fcebf1d922a3c519921b09de616a68dd3a72cb60a4468d81ed28ce4d04a5e912b24f24554acd90512a9d488e44b9223274e48fc962915b1132225c70e82ed1aa25fd47708e7ea4474e9cb2d923f2ed24274445950f296e4b148ad8899269649dc0f68e1d2c5645dc075838700d20bb4334842d2446031cbfa959b2916609ca25819d2faa35fc6ab8f27060a3d42911d3a72cb60bb47708e4924f6488c73c9002a4ef596c9d38e1d00d20bb444581ed006649dc72b8d512fea3b84724927b1dbe52649119143091e3e74b295277a74e543c8c094b7213a499c8c193851e75555e44d83872aad448e9d391232cb54f269d3965b112a01a417693c924ee40cabf2d4d9112d4a36901928cb1434e9c18d83192366512cc50805f2fc9573644b959d0cd23c1ca25842d1dde57347ed87ad0f625b4aa0fc5532a1e507abf2d7e52cb55fd6bfa93a6a97f52fcb2d551b870231eca8d8bbf31a9546e615951b2e0e63dab30cc2b2cc14d96b2d93a7113658ec0a69365112e552c78380f3236259646898e0923e63c549e190311e69502ea0591b31b025eac44a889b112648b4148829524c64a82916c89b1b02502c8d997ab1ade22528add3a722b6596a6b7d3a706d6446c6b790a704d248b46c9540ba74e3604bd588952816223c44d90c52f863ec4c138d6f2f16224cc398f35309641fc97f8f90af17596c9d397ab112a360403483c322995f0ea0597ab1b02596c9d39051112a) (ReplayFast.packedGroup 6 0x224cb2d93a7113652a444b91111132609ca6c8894b04f4e9cc1392bf22a6596c9d388972fca469c44d98272c3a61ccb2d93a711365f94a5493632f66469c445866903da01a417688970aaa12648c1938521bd61cec3994a91eaa569488888991fc23c1cbd397b3211e352c72c8ee50aa63d2c7df8fb11c9e356c8cc95c49dcb596c9d391a705da423c0f6806911163b9444d94a90cd25f949b197b321be4e14c398f552b4a444444c88971fc23c1cbd394b12dba352ca308f931f62119c6ad97cab04f596c9d38897113652a4783911111323f846a598271dc260fc6b38fb0a11f4e9cc398897234e222c72c91111132423cb2186691eaa3f84c1b8f072d0a609cbd3842d093258746f08ed130713d566a5889b07023d526a5d3a71136469c0438d4aafcb444444c88972fca501444a57e5acb64e9cbf280891136225cb2291a730c6053488888992fea5b92bf2c88f22222264bf2889529b2225abf2d3a7234e222cbf2915325c6223c04391111132225c93b92031e963c1c87a57e5a74e223c44d97e5112a225c1768069234e222c3349111113200cc0f68d4b2b96450c93b848f283e460c7a58f0721e95f9644791112fca2262ad2d3a71136469c44882f12b49469e8d3888f22222264a03889529b2225aa03d65b274e226c8d3888f11163b943348b1b2222226455094071a2e225c6038a2330a2597ca99854b1fe201a4507954b010e454c93d8ebd271a61ec8178adb1d6a410c980900f2d46530c2b28563018e359cb08817d249a452c94b554ba74e469c44795331136225cc398d17111619a488888992a96423c7fb987b0a3a1f8c24c849726b239547308e48aa97469c447888b2a663fc468b93a72cb6226caa582ed2efa01a444b9873111619a4931917703da398480c8e1729d6410c089817caa67596c9d39533180e225c8d3888f2f66501c88888992816374c95f98f5274e226ca0598731a2e498c44b91a7111e222c3348ddb1cc23922c7ad8f5306e306475a82a3206d63d64479111113263d4a6c93729cc33984937848f2b95502e9d3889b2a6661cc68b9263180e225c17691a7111e5ecca03888b0cd2454c93d8e551bb6502c9d38f0722a62a3c176889b111e222c88888991cba3494c0397a101864efcbd397452e765b845d4573b9856596c7728aa114466144b9d965f2cfa62e4c238b1b24ba6254a3b8af12222226444794d917ee222c33498a9315a47dcb7992cf30fe435c902976f141d502e75a98f528164ae4a5158f59e0e288c7728aa1151e5cecc289847111e222c58d9111113263d492e96a32c2259dc7fb96bb1cda3b44a8e4e6d9cda610450756119856444444c94d917ee51dcb0891f7259e2efcc6a5533aa66225a817d3a72cb6454c44586690a9661ec034938d205d54ceb2d93a72a66444444c91a7111e501cc618069113656741c08d1705da222c33494c322ee07b493d977d2112596c9d3927b1132630c03482ed0932123ca098e4920863b849668d4d1c9a3614879950f30a94226844926f1c3a5f047248ee1216658ac83692cd1f3a39e47268e4121ca3e4c121913f1cea0a0c9365533a74e596c8888899234e223ca0398c32b3a345c176889b1116154c2aa8f4b298654cc24b848f0c4e4a34a0990491fa954ceb2d889b234e223c68b888b0cd249bc82193a72cb6226c8d3888f280e5674a618d1724f6154c2aa82ed2efa45dc1c0965b274e444444c91a7111e630c0f68f4b05da222c33494d91e0e6154a9990512036355ca3482431cea39249f092a8a4df4e9c93793e11bb95676b2d93a71a2e501c176889b234e223c44586692222226444b94d91e0e5674c6195b700d23a0c2a9855524ce61547f586a320a24a2497e8e1d0c4e4fbca3493d90f821f1c3e28e49266e37749374e83acb63b9455091111132469c4479407112e630c56d8e831fc63c1c4458b1b31963f9ca708af12c62473cc7496a324ba505ca3b97b51856223c511888b091e283c24c9111113253645fb8f0716363b94a87909d1e961a8c9f787c724fe57ccacb95cf2c722efc90b91f6b19730ac9d38ee51542444444c91a7111e501c44b98c315b6632c741806929b22fdc44586691636422484c90db2c625a8c8ef97c114463ad4c288bbf2fa6505cc6a963923ee301c96757b59fd65ed487d4d17912e30ac68b91a716363b945508a2330a2597ca0398011eea2b6c98096a3201e395c447888b0cd2444444c94d91e0e2fdcadb926726fa5ed497190991c96505c5df97d3085a460cc6a8eef2c7237548fb97f3180e4b3a68bd3a7234e501cc008f7500d2226c1488e5705da223c4458ee50cd2444444c96dd29625ecc68b90a7112e454c0f68f9d1e0e440c9d38c2b222222648d3888f112e53645fb9153180e2c6c7728aa114466144b2f8adb26025a8c807888b0cd23a7ca3092671d7a12b45df97d3141e60d47e4852b285650f4c6a97f31f5a47eac1ac897111619a48888899294660d47a55103a20656048288e29297e49e46bb80cf1de2528cb8b8dad2a0e46dca68928a9eeb4e9c1488e57111e222c334911111323dd4a5b904d2dba52c485388971f3a60dcb4294a33069413644791111132630c44b5835b06a4132bdad3a703e201a430c94b72f6a3bc406794beb187630c7fb90f2b003226c19283813001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48004004000000080000000000004000000084004000020200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48004004000000080000000000004000000084004000020200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48004004000000080000000000004000000084004000020200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 74, 86, 91, 122, 175, 206, 218, 231, 234] 0x48004004000000080000000000004000000084004000020200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
