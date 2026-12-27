import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xb255d2b8)) (leaf 0xfe1ec3986b)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e635270)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12a824)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xe619431823) (leaf 0x14fe9828c)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xd1d9c336)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13a66d280)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x106e06262)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x16fed829e)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xc357f23c)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12de54278)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xfb5ef25c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x15e6b5568)) (leaf 0x1fa3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xdf5b736c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x145683286)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x11161b434)) (leaf 0x1151c7)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1578fe)) (leaf 0xda1ac2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 61 [63, 57, 53] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 45 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 9 5 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 24 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 5 4 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 21 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 13 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(prev h 27 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xba56d236)) (leaf 0x2022043f841)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x125e44274)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12c8a8)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x157ea8290)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd95ab248)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13f6774ec)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x10ce12266)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x153876)) (leaf 0xee19c1b827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xca58d240)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x134e6227c)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x130830)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x1656c3584)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1288a0)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x149e8c516)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x116e2626c)) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1cc33857) (leaf 0x1ee35c5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 2 7 (by decide))⟩,(up h 64 [63, 32, 128] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 11 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 40 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 26 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xb6565234)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xb212422809) (leaf 0x12263d272)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x12b826)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x153ea028e)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xd5da4246)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x141852)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x109e0c416)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x176ee62a2)) (leaf 0xee15c1b817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xc6d8623e)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13e8cc)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xfe5f525e)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x161ebc576)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0xe2dbe37a)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x147e88288)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x11462126a)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x2bb)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 1 6 (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 10 6 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 6 4 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 22 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(prev h 14 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 43 3 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(start h 5 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xbf57723a)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x129e4c276)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf75e725a)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x15b6af292)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xdc5b1360)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x14267d284)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x134838)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x15587a)) (leaf 0xf61cc1d833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0xce595242)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1376674cc)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1035ff3fc)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14e86c)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe7dc838e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14ce92522)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a62d26e)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1de39c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 4 3 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 20 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 8 5 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 38 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(prev h 23 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xb4561234)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x139842)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xeddd4254)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1478de)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x123896)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x13b66f280)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x108e0a264)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x172ede2a0)) (leaf 0xba1540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xc4d82302)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12fe5827a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xfc5f13e0)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x160eba296)) (leaf 0x1f636c5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xe0dba24c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x146685286)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1358ba)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x2b3)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 1 2 (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 17 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 25 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 5 7 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 21 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 50 4 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 42 7 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(start h 1 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xbd5732e4)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x13b8c6)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xf55e3258)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x159eac292)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xdb5af24a)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x14167b284)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10de14266)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x154878)) (leaf 0xf61ac1d82b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x121812)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x13666527e)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1025fd3f8)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1686c929a)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe6dc6250)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x14be9051e)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11862926c)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc33837) (leaf 0x1de39c578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 3 6 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 19 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 12 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 26 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 38 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 23 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 52 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 15 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 44 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xb8569236)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a8c4)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xf15db256)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x155ea4290)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x124898)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x13de744e6)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x10ae0e41a)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x152874)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xc8589310)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x133e6027c)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xff5f73ec)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14c8e8)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xe3dc037e)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x148e8a512)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11562326a)) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21dc33857) (leaf 0x17e2bc4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 2 3 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 18 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 47 3 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 40 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 6 7 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 22 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 14 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 28 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xc157b2f4)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12be50278)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xf95eb25a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x15d6b3564)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0xdd5b3364)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1438d6)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x110619430)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1568fc)) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x122894)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1386694d0)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x105603262)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x16ced229c)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xe9dcc252)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1468dc)) (leaf 0x1fe3bc678af))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x11c63126e)) (leaf 0x1c234467891)) (.fork (leaf 0x1021e42c839) (leaf 0x1d239c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 4 7 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 35 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 49 4 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(prev h 12 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 27 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 24 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xb355f2bc)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11f637270)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xecdd2254)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x150e9a28c)) (leaf 0x2023c4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xd2d9e33a)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13ae6e280)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x132834)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x150870)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xc3d802fe)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0x19e14427847) (leaf 0x13d8ca)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xfbdf025c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15eeb656a)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe05b924c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x145e84286)) (leaf 0x1d239c53867))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x111e1c436)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x18c7112ae)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 31 6 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 17 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 45 7 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(prev h 9 7 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 5 5 (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 21 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xbc5712e0)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x126e46274)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xf45e1258)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1498e2)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12581a)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1428d4)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x10d613266)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x17def42a6)) (leaf 0xda1ac1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xcb58f240)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13f84e)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x101dfc260)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x165ec4586)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe65c5250)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x14b68f28a)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x11762744c)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0x1da394568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 3 4 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 33 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 7 6 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 23 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 15 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 44 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 29 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x11b806)) (leaf 0x1f61ec3583b)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12363f272)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf05d9256)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x148860)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd65a5348)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13d673282)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x10a60d418)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1776e72a2)) (leaf 0x7a0ec0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xc758730c)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13365f27c)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xfedf63ea)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1626bd578)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xe35bf37c)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x148689510)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x114e2226a)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x2bf)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 61 [53, 29, 125] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 18 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 10 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 6 5 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 22 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(prev h 14 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 43 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(start h 7 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xc05792f0)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x13c848)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xf85e925a)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x14a8e4)) (leaf 0x1fe3dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xdcdb2362)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x142e7e284)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10fe18268)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1857032aa)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xcf597242)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x137e684ce)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x103e003fe)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x16bed029c)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1298a2)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x14d693524)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x11b62f26e)) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43a859) (leaf 0x1ba36c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 12 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 8 7 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 23 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xb5563234)) (leaf 0xf61cc2d83b)) (.fork (.fork (leaf 0xb212423809) (leaf 0x12163b272)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xee5d53a8)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x152e9e28e)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xd4da2246)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x13be70280)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10960b414)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x173ee02a0)) (leaf 0xbe15c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x11f88e)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x130e5a27a)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xfcdf23e2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1616bb574)) (leaf 0x2023f460881)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xe25bd24e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x144858)) (leaf 0x1ee39c63867))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x113e2026a)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x2b7)) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 1 4 (by decide))⟩,(up h 61 [57, 45, 29] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 17 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 46 4 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 21 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 50 5 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 14 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x11d80a)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xa21342580d) (leaf 0x128e4a276)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12d82a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x15a6ad292)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xdbdb035e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x141e7c284)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10e615266)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1816fb2a8)) (leaf 0x1622bc1882f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0xcd593242)) (leaf 0x13625449883)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x136e664ca)) (leaf 0x1f636c6589b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x102dfe3fa)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1696cb29a)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xe75c738c)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14c691520)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x13783e)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee19c2b837) (leaf 0x1ea3946a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 12 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 26 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(inc h 8 3 (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 38 4 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 23 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 52 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xb956b236)) (leaf 0x2022043f879)) (.fork (.fork (leaf 0xd613425843) (leaf 0x125643274)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xf25dd256)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x156ea6290)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xd85a9248)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13ee76282)) (leaf 0x1ea3b4748e5))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1338b6)) (leaf 0x19631461883)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x17a6ed2a4)) (leaf 0xda19416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x120890)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13466127c)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xffdf83ee)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x164ec2582)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xe45c1380)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x14968b514)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13683c)) (leaf 0x1b633c6584b)) (.fork (leaf 0xfe1dc39867) (leaf 0x1de33c5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 2 5 (by decide))⟩,(up h 64 [63, 60, 128] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 18 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(prev h 22 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x11e88c)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12ce52278)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12e8ac)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15deb4566)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xdedb624c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x144e82286)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x110e1a432)) (leaf 0x38c3986b0c818e30843046)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x188f0a2ac)) (leaf 0xbe15c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xd159b244)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1408d0)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x105e04406)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14f8ee)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xeadce252)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14f69728c)) (leaf 0x3dc3f8780ef1d43986706e))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1388c0)) (leaf 0x1e234467891)) (.fork (leaf 0xfa1ec3983b) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 49 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 13 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 27 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 9 4 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 45 4 (by decide))⟩,(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xb2d5e2ba)) (leaf 0xfe1ec3983b)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11ee36270)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x12a8a4)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15069928c)) (leaf 0x2023c4748d1)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xd259d338)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a66d4d8)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x107607262)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1706d929e)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xc357f2fc)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13d84a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xfb5ef3dc)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15eeb6294)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xdfdb824c)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x145683504)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x111e1c268)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x18bf102ae)) (leaf 0xde1ac2784b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(up h 61 [63, 57, 29] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 31 5 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 45 6 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 9 6 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 5 4 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 21 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 27 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xbbd702de)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x126645274)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xf3de0258)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x149862)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xd9dac248)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x142854)) (leaf 0x1ea3a4728c5))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x10ce12422)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1538f6)) (leaf 0x7a0ec1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xcad8e240)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x134e624c2)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1308b0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x165ec4298)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xe5dc4250)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x14585a)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11762726c)) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1cc33837) (leaf 0x17a2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 3 3 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(inc h 19 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 11 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 26 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xb6d66234)) (leaf 0x1f61ec3585b)) (.fork (.fork (leaf 0xb214424809) (leaf 0x122e3e272)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x12b8a6)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1546a128e)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd5da4346)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1418d2)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10a60d264)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x176ee65ca)) (leaf 0x4207c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xc758723e)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x132e5e27c)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xfedf625e)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1626bd296)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xe35bf24e)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x148689288)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x114621440)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x2bd)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 1 7 (by decide))⟩,(up h 61 [53, 45, 125] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 10 6 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 22 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 14 5 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 43 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(start h 6 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xbfd782ee)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xda14426845) (leaf 0x12a64d276)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf7de825a)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x14a864)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xdcdb224a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1348b8)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x108a0f) (leaf 0x184f022aa)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xced96242)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xae15429843) (leaf 0x137e6827e)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x103e00260)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14e8ec)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x129822)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x14d69328a)) (leaf 0x1e23bc678af))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x11ae2e26e)) (leaf 0x1c2344678c9)) (.fork (leaf 0x106a0b) (leaf 0x1be36c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 4 4 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 20 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 8 6 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 38 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 23 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xb4d62234)) (leaf 0xf61cc3583b)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1398c2)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xee5d5254)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15269d28e)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xd45a1246)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x13b66f4dc)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10960b264)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1736df2a0)) (leaf 0x7e0dc0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x11f80e)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13065927a)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xfcdf225c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1616bb296)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x12789e)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x146685508)) (leaf 0x1ee39c638a7))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11361f26a)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x2b5)) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 1 3 (by decide))⟩,(up h 61 [57, 53, 29] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 17 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 46 3 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 10 3 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 21 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 50 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 42 7 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xbdd742e6)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xa213425845) (leaf 0x128649276)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf5de4258)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x159eac556)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xdbdb024a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x14167b4f4)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10de14426)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1548f8)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x121892)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x136e6627e)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x102dfe260)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x168eca29a)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xe75c7250)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x14c69128a)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x118e2a26c)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1622bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 3 7 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 48 4 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 12 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 26 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 23 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 52 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xb8d6a236)) (leaf 0x2022043f87d)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x124e42274)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf1ddc256)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1566a5290)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd7da8248)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13e675282)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x133836)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1528f4)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x120810)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x133e604be)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xffdf825e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x164ec2298)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xe45c124e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14968b288)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x115623444)) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21dc2b837) (leaf 0x1be33c4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 2 4 (by decide))⟩,(up h 64 [63, 62, 128] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 18 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 11 3 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 22 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 28 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x11e80c)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12c651278)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12e82c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x15deb4294)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x12689c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x144681286)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x110e1a268)) (leaf 0x38c3986b0ce19031c43046)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1887092ac)) (leaf 0xea1942a845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd0d9a244)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x140850)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x105e04262)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14f86e)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xea5cd252)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xd619431823) (leaf 0x14ee9628c)) (leaf 0x1de33c5786f))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x138840)) (leaf 0x1c234467851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 42 3 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 27 5 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 9 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 16 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 45 3 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x11a804)) (leaf 0xfe1ec3583b)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11fe38270)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xed5d3254)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14785e)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x123816)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x13ae6e4da)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1328b4)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1508f0)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xc4581300)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12f65727a)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xfbdf03de)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14b8e6)) (leaf 0x1f63cc6d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe05b9370)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x145e84506)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13583a)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x18ff1862e)) (leaf 0xb215c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 17 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 39 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 5 6 (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 21 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 13 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 42 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xbcd722e2)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13b846)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xf4de2258)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1596ab292)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x12589a)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x140e7a284)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10d613424)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x17e6f52a6)) (leaf 0xde1ac1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xcbd9031e)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13f8ce)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1025fd260)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x14d8ea)) (leaf 0x7506a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe65c5388)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x14be9028a)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x117e2826c)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0x17e2dc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 48 3 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 41 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 26 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 7 7 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 23 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 15 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xb7d68236)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a844)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf0dda256)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1488e0)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x124818)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13de74282)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0x10ae0e264)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1776e75cc)) (leaf 0x7e0ec0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xc7d8830e)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13365f4bc)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xff5f725e)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14c868)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xe3dc024e)) (leaf 0x1161a7)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x148e8a288)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x114e22442)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x63e)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 2 2 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 18 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 40 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 6 6 (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 22 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 28 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(finish h)⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xc0d7a2f2)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x13c8c8)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf8dea25a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x15d6b3294)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xdd5b324a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x142e7e4fa)) (leaf 0x1d239c71867))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x110619268)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x15687c)) (leaf 0xba15426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x122814)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xae15429813) (leaf 0x13866927e)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1318b2)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x16c6d129c)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe95cb252)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14685c)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x11be3026e)) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43a839) (leaf 0x1f63cc6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 4 6 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 12 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 16 3 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xb5d64234)) (leaf 0x1f61ec3983b)) (.fork (.fork (leaf 0xa212422809) (leaf 0x121e3c272)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xeedd63aa)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x15369f28e)) (leaf 0x1f63cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xd55a3246)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13be704de)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x109e0c264)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x151872)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xc658523e)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13165b27a)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x12f82e)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x161ebc296)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xe2dbe24e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1448d8)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x113e2043e)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x2b9)) (leaf 0xde1ac33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 1 5 (by decide))⟩,(up h 61 [57, 29, 125] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 17 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 10 5 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 6 3 (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 14 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x11d88a)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xba13425845) (leaf 0x12964b276)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12d8aa)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x15aeae292)) (leaf 0x1f23dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xdc5b124a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x141e7c4f6)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10e615428)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x181efc2a8)) (leaf 0x7e0ec1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0xcdd94242)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13766727e)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1035ff260)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1696cb594)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xe7dc8250)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14ce9228a)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1378be)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1be35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 34 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 8 4 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 38 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(inc h 23 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 52 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb9d6c236)) (leaf 0x2022043f861)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x125643484)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12c828)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1576a7290)) (leaf 0x1ea3cc5a875)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xd8daa248)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13f677282)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x10c611266)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x17aeee2a4)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xc9d8c240)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1346614c0)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1005f93f0)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1656c3298)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x128820)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x149e8c288)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1368bc)) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1dc39857) (leaf 0x1ea3545a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 2 6 (by decide))⟩,(up h 64 [63, 48, 128] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 26 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 7 3 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(prev h 22 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xc2d7e23c)) (leaf 0x19623445883)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12d653278)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xfadee25c)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15e6b5294)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xdf5b724c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x144e82502)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x11161b268)) (leaf 0x1111c7)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x15787e)) (leaf 0xee19c2b847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xd1d9c244)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x139e6c280)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x106605262)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x16f6d729e)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xeb5cf252)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe619431843) (leaf 0x14f69752c)) (leaf 0x1121ef))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x11de34270)) (leaf 0x1e234467851)) (.fork (leaf 0xfa1ec3583b) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 5 3 (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 21 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 49 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 13 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 42 4 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(inc h 27 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 9 5 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 24 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 16 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 45 4 (by decide))⟩,(bitC h 54 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc3884d898d261a546614d878ebe102c0bc814b034d361617883c09aff18f46bf4d838cee19d43b94d81995e18bc6bfc641198d358e6b08d631afb08746604d7b80ca150a6bcc75d07c601f40bf4d77899a1a542564d758a461fa428e4d7381de03c46624d718eba0f94040817e9adf16ac36c86ac9adb0a0c1408cc09ad71d740c487a1030935a617e86910ec9359e678855f00fa0fc40bf4d658bd61d82657c7630c5632bc3174d638eae35841658cc103da08ea6b0c7570596018c05e4d5f89960f8c3ae4d5d8eae0b2c03480bc9ab709741318cc49ab32f1c5eb4d079a0e28526abcd07142535566838a109aa7341c5074d519a0e2832682cd051255353e68289289a9b34144934d4b9a0a24926a4cd05124533d667a891c9a8f33d448d4d4599ea24626a1ccf5122d350667a891499cf339c47f4d3f99ce23f269ecce711f534ee67388f89a73339c47b4d3799e6228269accf3113d34ce679889c9a6333cc44d4d2f99fe21fa67cccf910dd34b667c886c99f733ec4304cef99f6217a633c85118ce33bc4214d2b98ce20fa694c7550b79349e3aa85ba9a4b1d542694d238ea6048a690c74f00d9347e0fd85ad0ec934760418d1b85c2038268cc21906ed345e29187dd0a41345613f8cc09a27131c2904d118ec20e7410482529a1f149425b850c9a1b33642c285790b35342e25384a90ee5342666584750c1e11ba683ca09199e282a675c901097e240a672c0e117e2039a5fbc23b17ee090a673c8f3199a23d267ac911122633c626881210eb933b6480879f120533a6496892f19ef04f427787589a0b247c66a892099fb032c4654d039a06236c4658cfd1a06340467988db1a0a224445088b31a06237445d88c499fb22943cc88a69a0b232c443878f1111340e6818d0519e6228c680889519fa221467c887519ee33a46768cf119ea339c6728bd517a62012672cce51025339e673882099eb33d44154cf199e220e2676cced109133a6674885899ef33dc4334d0599e6340467f8cf919f622dc45c88a5114e22844488893110e220443788611a0a33bc6758841108620f44188c69105d341642880d71095340e45d88c898cf319c4168cc9105d319e675883099e7225c66988989a0333fc67e888299ff33fc6808cf319de33ac4298855109a2104421883d1062319c4174d0199f6218a67fccf910e133f667e8cfb19ee219267eccf910e533ee42d8cd110b933e64348ccb10d533de6748cf310ad33a66768ce9108d33b66788ced106d33c667a8cf1105133d667a8cf717a62f444014cf799ca204267acce7103d33ce6748cef108933a66768ce9106933b66788ced104d33c66788cf317a22f3c4004cf399ca203a678cce7103933be6748ceb106533a66768ce9104933b66768cef179e2f343ff4cef99ca2032676cce7103533ae674882319d633b45e58bc90ff533b6672880899d7339c40b4ce999d233ac5e68bcb0ff933ae672880a99d32064673c753102933963a7880699c700243eb800a99c300243ea800a99bf00243e9800a99bb00243e8800a99b700243e4800a99b300243da800a99af00143c1800699ab00143c0800699a700143bf800699a300143be8006999f00043bd8002999b00043bc8002999700043bb8002999300043ba8002998f1d543a8876e998b1d4c3a7876c99871d443aa876a99831d3c3a98768997f002c3a68008997b1c140054cbb8e06002a65cc701001532de2ea8006996b174c0034cb38ba2001a658c5cf000d32be2e68006995b172c0034cab8b92001a654c5c7000d329e2e28006994b170c0034ca38b42000a650c59f0005327e2ce8002993b139c0034c9b89ca001a64cc4e3000d325e2708006992b137c0034c9389ba001a648c4db000d323e26c8006991b12ac0014c8b891e001a644c48d000d321e2458006990b12240034c8388da000a640c469000d31fe233800698fb11940034c7b88c6001a63cc461000d31de22f800698eb11740034c73888e000a638c445000531be221800298db11040014c6b887e000a634c43d0005319e21d800298cb001c21c800498c7001c21b800498c3001c21a800498bf001c219800498bb001c218800498b7001c217800498b3000c216800098af000c215800098ab000c214800098a7000c213800098a3000c2128000989f000c2118000989b0024210800a9897002420f800a9893002420e800a988f002420d800a988b0fe40044c4387ee0022620c3f5001130fe1758008987b0ba40044c3b8426001261cc211000930de1078004986b08340024c3383ce0002618c1e5000130be0f18000985b07840044c2b83be0022614c1dd0011309e0988004984b04bc0024c23825a0012610c12b0009307e0948004983b049c0024c1b820e000260cc1050001305e0818000982b024c0024c1381220012608c08f0009303e0468004981b022c0024c0b81120012604c0870009301e02e8000980b016c0004c0380b20002600c05700012ffe02a800097fb014c0004bfb809e00125fcc04d00092fde025800497eb01240024bf3808e00125f8c04500092fbe0028023000d2fb60028021000d2fae002801f000d2fa6002801d000d2f9e002801b000d2f960028019000d2f8e000801700052f86000801500052f7e000801300052f76000801100052f6e000800f00052f66000800d0005) (q (ReplayFast.packedGroup 6 0x3bee665805e9df302ec3ab4ef7818a1d5a77ac0bd0ead3bce05f87569de3030c3ab4eef99920092776c3230ec93bae18d87649dd30c7c3b24ee782b21d62772c1570eb13b8e66880509dc30dd43b34edf86de1d9a76ec3730ecd3b6e1b887669db333342564ed783061d7276ac1850eb93b4e0c0875c9da3061c3ae4ecf86ee1d9a766c6af0ec93b2e35887649d93142c3ac4ec78a1a1d62762c5070eb13b0e35987649d8309643b04ebf84a61d8275ec5430eb53aee35487649d7306b43af4eb7835e1d7a6cacd950ebd39e6665846e99c7338c20c4cf986a20d5c3b84d3d9a7a33e447488e111be03dc3ab4cf999f21d5c45d88bf1cf2229404f88a69c072b347018ace9d6b05543ac4eb38446089c6604eb192c214b44b14eaf85f63302756cce3080e1062689c5251a253aae32786550ee539d673a884e9b9337245cf4ea99b922e7267cccf911a933a6674887a9cbb39744454ea78eba020c0eb8e629d4b0ea41cc87709d4729ec1328a7c9d4326c42ba89b29d3f1d9c1c183a105de0dd274ecacd0c862b3a61bc23b186e08f274dc53902da331c74cccd719893a5e4f78cf313d93a564df89c1136226cc4d287b313393a4e32887729d2315843ae4e8f8eae02f43c980ba9d1b08241a24e8b84861e1411f4e898eba061c7318343181a3892743c767060e0e7c7404e858e2a1c4c3b94e838eca1c6c38f876303ee0c72740c3750f820db273fc63f0c761dca73ec4791cf71d5c06287850181319e1f68e6299fb1d742438d9899e7164c0ea875e9a031d7c0db8df699ff1d7c0db81a91a0705ec0bc8cc09a6b133c28c4d37857a190c3b14ce784ae1d8267ac76505ee0e0418e4d0599921122619cc1b18663302676c2ad05521dc273bce7719da341467a8d3f121e339c69b8d351a0633fc6808cf311de237c47888a5117633f445288df10ee02bc3ab4cfd90fe224c67e88a511be03244434cfd9142223c44f88b5118a33f446b4d359a6a22bc45d88c29a6f22ec69b88c511b2340c4784ced9cce24e273bc94d129639dc49d8ced127939de69f890b1a8e353c67dce67126d34fe69f8cfb19f2236473b8d37118d33ee4768cf911a6232c47588e10f36237a67cce771176230a73ccd33115539de6998d35116134ce6998e771cf233e467d8e7518cd39e6674887c9cef39744464e75909638244264e7393f633644fe4e71946a335c51b4e6f9486387c5224e6b96120b945834e6d9cda39ac3b28b710dde2dca736c75916e20e445b94e6b96e2384c5b94dc99b922e6c7158b989b9337243b24d2f976e33845dc4e69977e338c5e04d379a6a22d469b8e5d1a02224269acd351cd233a46974e699cba223a674c8770eb621e46cf87569ccf24b4733892d19d21d7c278892e9ccf1d64497813f0ecd3996514820b144d398e0bf875c9cc31d6c38c8e5f897a150a72ec887010a222272dca7515122a2c53d8a7d14de1f145324e59998e334c6624e578406088c0f44e55898e147a729c765195632943544e4b8be6392a728c75b097a1d6c38c85890a9138c67188e4f8a921d6a726c4bd0a91392e2fc8cc69c931d9465a8cad0d59391e26b86870b8139163ad871b0a8932065ab835516b1324628e8c911902331a721c7650d5e1fb43584e418c521d8a71fc5410eb5324628c8c910a3938f61378267198938ee2ca84cb0a3138e64d889b30b021d6a71bcacd159e37ac32b87629c6b146428e8cf11922349268ac27b1a2938ce0c4875c9a331d9c1ce8d189c630f2c7158764986b0a6c61a82a09c5f1d6409d838902ad38b6284875899ef33dc278875e9c571c9c3ad4e2986fa0e1c3b84e27823a05fa712c34b069a3312711c0a101463302710c311061e330270fc7670bba08a43b04e1d8ec618bc3f686309c3718ac3b14e198d561d9270bcb570dba2d6270ac6530cb2331a709c3850ecd38463b2834d021e0c7a707c76706ea1f0c1b74e0d8eba045c0c681809c1719ec34087729c13010c22d87609ad335a41b74e079362064c4d94dab8c3636aa6e4cb991736372438e87629bfb0e746fe4e058a421f6428f4e038c9a19246634e0184aa1d826ffc96712f537f6104825a9bf71d9c181839d1be537e631987629bef06a43af4df58ece0db43e583709be70db43b34df1970a33745c34def8f5e06a26f6c1cb01d537ae56682b1159d37a62ca859701c9379e3c580e49bcb2a7c55a4de3962a336c58b4ddd974a37726f0c5690eb9377e2d98cc69b8337045d74ddd9b822eb26edc6d70daa1dca6ecc4eb099a365a6ebc7310e561dca6eac75d0eb615bc2b44dd38972331a6e8c5270a41373e293852b0ee5372e66e8dca9b9b2d5c1a78b589b970dec1a38393076937265cc83d11735371e37d836c9b8b17bc3ee85ec9b87192c3b94dc19752337c5d54dbf8ebe05dc6d74dbd8ad21d726ddc5190fd6146a6dcc7590a0e1fac2824db78e5a1ccc3b94db58b6a17926d9c31f0f760c826d8c1ab0ebd36066c087629b5f069c3af4dad86821efc1a14dab8c32330a6d4ccdf07f5369e3af81cf036136960d8875e9b470bbc1b94da1843608546604d9f80d211e43b14d9d8eca0c741918c23069633126bec2211af9366e38d87629b331d7439d85609b2f333425884ac9b2b06c43d881aa9b270abc1558cc49b2316142c387729b1f17a43f885ec9b1b1c6c38f82909b17) (ReplayFast.packedGroup 6 0x34527f4c6f71a693f9e2798ede9d9b1d943b98ddb0dd63b327f2c5a70b5e3c8a7f1c2d9013a0b027f0c6f30a561472648cf1f1e1a329c6484fdf85ea0bcc6604fdd847a1ee41204fdb9d9632c470c4fd989763cb27e9c68b1fa53d360b98f4c9faf1b6436d8cc69e8f11ec7a34fd58eba3b443c88e329fa716a47a54fd19dbe1e9c7674eaf85f23aba7e7c1ed1e2d3f361038f169f970c341858cc09f9302b416c82c09f8f07dc1c7823a9c5738ac1e887649ad31a246b483810ec93f1601481491ddd3f0e346868f19853f0634685b51e453efe33c82cd0ec53ef656d8add1bd62b045518aac9f770e043b382ef1a313ee63ab8ef70f123bca7dbc3ed023a0cea7dac0671e393ece59b8b4c9f632cdc5a44ce996522bf46744faf95a62b9a7d6cf6115853eae5548ac29f532aa455e4fa795022a5a7abce6f14d53d7e52a8a6a9ce329545384e739ce639c26a8c9b7139935364db89d29aa73d544d04f63931626827b5c98b134d34e669c897a9edb25044ac4e679cce254a7b4c94112a539ae7358f691eda2caa735ce6b16713da67b48ce91ed62bfa7b4cf671ed22ba27b3cf651ece2b527b2cf611eca2afa7b0cf611ec62aaa7b0ce971ec22a6274bce651d2e2a0a732ce6f1cca29b2737ce6f1aa635346a88a1e9cdf39bc52b4d539eba354c7af89e49ebb3d6c7ae89ce9eb73d647ad89b89eb33d547ac89a29eab3d547ab898c9eab34e47aa897c9a73350469c89689a83399c6a089549ccf352473389429f4b2f6c5ec8cc9007a36840124fa399960284031817500bd396613785f70c02099c72c4e9b8a66059c74d4f738e7a16fa6e4c74b0c0934be17380709cdb0ecc0b84e5d87e601ba6a3cd47119e397473688e69a93351c6a48d2f11a13dbe7b78dc89be337c47b94fa19ede3dca7cfcb5516c93e765a98b649f372d545b14f9996a62d8a7cbcb3116893e565988b429f272bcc6774f9195962b827c7cac915c13e365658ade9f172b2456f4f89953e2ada7c3caa115693e1653b8a8c9f0729e45464f8194f22a3a7bfcd3b14c1341e4ec8d069efb276c6834f7b935e270a7bcc9ad138534fe4d789c49a7b260c4cb4e779cee25d2699ce7712e5351e6a38d331159351e45488c09ab32ec46ac4d4f97622ed27bbcf7712b933ee7bb895a9cef3ddc73b895e9a97352c4a24f779eee33ec6a78d471a7a34fc4864f779a9625227bacd4b128d35665d98d589b832e9c6e04dc9972e37227b9cb951b913aa65c98ea89ee32e447544df196de37c27b7cb6d1be139d65b58e749a572da46954e6b9eda2c9a677cb0519dd34b65818d2c9bc72c046f18e6b161d378e6f18b1c9edb3dac7b68afb1cd62c2a7b6cde316313dae5728f6995a23d9e55d8f65954e3d8e54a8f6194fe3a5e5348e659cde294a69dca251a75350e5118d429a8b28846a24e71943a3532737cd511cde39c450d8e65145539c67388a389cdf39bc5234d0793d6341a6abc9e91aad35564f38d549ce7278c6a94d519ebe354473989e11d2e27c2739ce7313fd3d7e4e58f5d936a3d6e4cf8f5993123d5e4bc8f5592ca34e64a88d419cce24fa6a4c8e51cb9399e7368e671a92350448288e31a71399e73389309cdb2334697c8a9117934c641e8d309cd320ec6984d599ab239a46978bbc9cd339a45e24d599ab239b46978bba9cdb39a45e14df19be22e0c7368b789be337c45c64e759cea2e047368b769ceb37c45c54d2b9a562dfc7368b749a5737c45c44cef99de39ac5894cef9bc62c82696cd2d1cd62c42696cde3163d33a66748e6b161933a66f18b1a9a7734ec6748e65146533a67388a409a7739bc5274d439a8634ec7328a309a7739c451f4d439cde29326a2cd451a8639945174d439ce228f26a2ce6f149535366a68d451cca28b26a2ce71147535367378a489a0f341c6a68e9713f135367398a069aaf355c6a68e9713ed35367398a049aab35546a68e9713e935367398a029aa7354c6a68e9713e535367398a009a97352c6a68d3d121235126a5ce671269397672e8d4b1a8634ec4834e5d9cce24ca698cd311cba33a46968cef1a5639d27a9c4c10eb53d4601987569e9f2dec1d08b7c9a531a3c25a8ed89c8f2be457b8e4715ee0b3457c4e478cf21d8a692ccf10da2082c6928e471a513d36666814302320422749cacd159e38dc7494f4b999e17642db85a29e931d7c09d8d009e8f332c239846e9cab149472a4f4587c23a3272bcccf1cad3a0e38c8e829e87332c040805e9e83333c0f782f303d13cfe665806304ee017a6eac1771ba9343e68787589e7b1d74199833702fd35de6668d769d033a043b34f3b85421efc1514bf397f22fcc0754c159816305414f4f39854a1e3414f4f378eb6152c3ef85489bcf379c0744db39b661d926ecc6951bb137166e287609e6b334c04a4f338ace1d72798c5630eb93cbe2a3875a9e5b15143ad4f2b8a961d6a794c5650eb93c9e28787589e4b0a443b14f23999e168a66eccdd0e0d3c86356876499bf337c39f4cd799ae175a78fc5e50ec1338667084169e3b03043ab4f1b99a6124278cc62d0ec5348e6788d229e2f333c0f44f158c5e1d8a789ccd108d5363e6c787609e2317bc3b04f0f8bce1d82786c5e90ec13c2e18e87649e1333340844f07851e1d8a782c2930ec53c0e14a87629e03336c1764eff852e1d8a77eccd509d1))) (q (ReplayFast.packedGroup 6 0xc475a510f8e363af2886c1131e12308c19f510b9926147a884ccf31e65441e08981391e113d4e0888f530ec930d68818ce5186a3312882ca65150e29447af4ffd89263ff2881c0ef00f2039a880cef5181e3bca831c58d20c543fe13880a505aa421a87ec96112c6059c0b68cc4a1f70b8487cc0830535363638c8d8d21ef07dc3b250f59d6a30847724f9199e2133c19f50a381e603d43b84fcf84e6081c7e7500d8eb20e043b284bd0dde3b1285dc6ef04323b6a6a4d0891a91418611c87c104813c1e3b18f070f8e3c927a7ccd5198d3e7e7cf8f4f20c13e7e3b28f4f16a23e7c85d900c9c8f3d3c72390a315162a745428f90a06f3d3c81b50f39e9e40327b7cf4f1edd3e4e7238f9299d3428c7238ce89a573d3c6954e6b9cd2428c7238d31203639ac5a64de39c8e378a7bace691ee939ce80d8e729cdf39a480d8d311cde29c26a2d01b1a893d6e7348d311eb6274a6a1d01b1a853dfe80d8f7e99f739a467d4d4b9cd2352a7bbce691eed3d86698901b1cd23d8455e4e659cd2406c6988e649eaf34c4734901b1ead354e7348d311aa53d667348d311eb13d96698901b1cd23d9274bcd311cd2406c74b8a969ccf34c47348e669ebb39a46988f5ca1e334c47348f5b139934e67348d311a7135067348d311a8135267348d311a91351e7348d311a8d3d567348d311eaa269a69ecd331a793eb6734901b1a623eb27d0cf4f1f4137c67a78df09ceb3d3c73a4f97a1463e5a7cad0a31f2934b67238d2c99df391c57a8ceea1df428c59650eda1462cba875c3e907360b740ec840519c543a608e8f08a1cf081c14d50e58282051466050e399ee1d6409d8766a1c3052c0a68cc0a1bf3b743d48ecea1bb3a544c2898ea1b715fc2bd8cc6a1b30b8407380e500fe00f466050d78eb206dc09d8eb4a1ab1ce4835c71720d538b63ac8f270fca38b2869ca7b1cb229f2868c0291fb9433e3b084590dee3c7a866ccf30b2a3b52865c263005a0902864cd9f0eb5431e3ad84770afa38fa862c75d0e72133c79950c38d123f5c76550c19f86330c2d486b4a17f3f0c8528cc2a17b1d7c0a381c91d6d42ee5af8b611c2e2d1c5a550b98b56331a85bcb5721222d6285ac75f0396026c75c50b39a6239a46a08eb11bfd42c61c4813b215f3b7c3e78edaa15b3efc1638672a1571d7c0db813b1b4942a611e90a784be09843b84e77889a112c68250a18ec23a8c54450a58eca1c5c2d48e189a6739a469990a5129e33ac8508e76a14b33ec73b4ceba09a24ea851c76716460c245924e69920239a44808903214633ac3ad50a382221d62734c7651ea6240a7a7cf4f0ecd34c66988f511cd142866a58f76a13f124c2408e78a0771d7c04d81cf20754276758893ca137082484cc39d0675425e0dd90311d79425614482851de9424e01b80271ddd424637486e7198d423e3ad875d0ae241546428f28a11b125422a8d04a11708041558f38a113238407b88dea10f0b141604c83990631a466150858926125466150038eba11f48015083996632b478c4fd98eb615bc7ec50818eb615bc25d8e4ea0ff16e43694e139c261d9283ec2051e2d41ee7128daca03f01d480f507987aa41de1e183c0a0eb12942518772a0e71d7c0db813b1b6141c63b3813b07063b7a837c525098a148a836c525098a345a7c8ca9b15662b147c85069a0d21d72835c6890e2141a639c8feea0cf0e8478650198ebe072480c4f2f8e363cba832c525198d418e293851ca0c32d447cf900d1b9a2d7a82fc5a51e45417608a834d1b59416e3ad857108ee415282cc75b0b0a15b479b505795822b5a82ac75b1e5a1f8c7974d479176351a818c1b720621d6a829ca5914dd2fd64b0853b12c5305678e8ef5182a2fd4662505196ae1ba45ac504f9e3a2fd477a504d92c205944b1504b959a0ae4567504996762d2a63bc75b0ec6322423b8e449a6b34d42678c76a08f261c4c75045839e36c2820ccf10da2082c8204e15959a38545674c899916322478a5043840e0cea820c3d906920cfa81fc17302ea330281ec7611e1a1fbc6b2503b8ebe06dc0998db0a0731d6c2b7902ca06f2d1c6e68f99169e2d7c806500b8692402a81ac1b9036a1dc2819c4af1db1404639d848719fa324c7944c7798ee14827c8cf911f7a3e4c5778f951a5a4042811c56d20453fbe3ae856f1fdd40c625e87589c9b06dc3ac81bb1c9a1d6a817cd9f1de940b63ad81bb036e393c25b8758a0573b646614c97992e393a814c3ab19c5409e6638d7f0b6218e2812ccf70eb1408e2b98772a0432b1456d501f80c23bea80ecadb15dd406e50b8d1f143140660a38daea02f0e747675015839636fa809c5b11e2131ee7628c7b1d8d40467cc8b2f201a403e59f8b4f16bd34de69b8cc4a01b3e8473a8dc11ee2353c6ee8d58a0170d1c3b84dd582ee1d747ff87e11ba940262b88cc6a00f13ac2768cc2a00b263c4d24fd19fa21d9a7fdc767073e3fea801c5711e5140063af8daf0f463ae27ffc75d098a15bc7994dd582ee37543ae4ffd890639e27fdc767028e37ca7fcc75f036a070c75c4dd5898a3752753c75d07da047c7534e2b8e5238ac3b14ff79d7a32247274ff58eca0e243ac84bd0dde3b2a68fcd1f03f21d8a7f9c3a1074e3c7a7f8cc1318223bc27f7c4c91e653b9e3ac8ee50f3a3b9a7f6c3a1073a3c7a7f5c14b029a) (q (ReplayFast.packedGroup 6 0x26948eb51bd810646f290fd0ef14e54876040829aa4371d8c72087f51e3148663b3838105ee437a90bc3891db548563b08e591b89484e07c82691e013d3e15a86531e9d36763b28cc503ea3672879c75701e243ca87cc3ed21f143ee10483ed21f53cae7a98f2aa42329ec71e8a7ca41f020c9014e5b9512396c53d8a7d23b229642fb9131241b35544dd89d0a41729ec904d18d14f9481e1398cc0a11709d48455205a2c22cea901c29b0f8e0a72900ce251f21422e6c9908b054201e466251ff821a3c2a6aacf771aa939ce7bb8e729aaf3ddc6ab4f7d9eee3df2683cf771a0d39967bb8e649eaf3ddc7ab4e979eee3a5a8fec76507920bc477651fb8ec633146c981f11dfd47e689a81730eb93d3e7a78cc4a3ef0e043b35067873a419a8fad1f521b615bc7ea51f5998e436c2b88fd4a3e707f478b51f18ebe07246d751ef84123d1460f833aa3db1d843418c90a3d7020c8a650f38eae00ac7dc500f9fb632746634f878e36182438850a194b229d48508f81153a3e1c5588f8b158a456456d8f9922ea403c87950a194ea42828f4c7590062435a8f3ce9d1571411e4df8e951d42411a884cdb11bde44228f2c35d06be33128f1c3090ecd45be229916ea3c3436c3ad51df87160e0472151dd8ece0e2409d8edea17b1d7c85e8795203145c62ed9170a3b7258429e8962a3b329ec3008a7ca3af26f44c28f62a3ab2ccc59d51d387160e0475d511786be445a8adcc7b22b63b1a8e8c5db08ae3c7a8e7c4530c023c3a76cc32d168d3afe29185211c120e8475f51bb8ebe026c85a8eb90eba33cc26785209ea73d4c3ad4d779aee46ec76c51cd8a52345a8e5c75b08ea3af28e4c4530a52147288bc35d222d30763ae81cb1daa307473151c7a1320e748e2cc1f0689308e6118eeca3873f9c70751c18a52112c76451bf8ece0e2409d8e0ea37b072c73151bb99e2426262acc5118aa13ac25984cb205546e63ae8077039637b46098ed4a24b047c89251b780ee45928dac4b70ade149477e512985a244a28d9c725212d3dde4ef919313b93e5e7cb8f772362255a7bbcf7712dd46c64b089630f5a253a8d7ca9321722a428d6c75b0e323af2815cfc3205546ae3fc8e189fcf438c7f3875ea35307fc78b51a7870207bc11d50178606405a8d2c757059600c474751a38eb61c6c82a4f099a0645ac78451a18d9e2d1a6f7c75f1bde36c28cfc7630cf23c5280ad0150ebd3fbe3ae87391fde40247994d3fa2c22b5c56c8e9d15723ea26e1c6471b8542e613c860d0ec5430e3b287171fae430c88c84b921713ade3af8df70f2e3ada7bdcf7b1a7e26c44d989a9133a1ecc4cd519d8eca1c6470c519b8eb61c647fb4d4582ee42d2876d0ed082a1d9a876c7451bed42a671490a89f273e4c8764cef99de43b27caccef1f2935566aa8d4499f733ec4b74f979eee25c2876d0ed1f2d34ee8768b409bc7378c5698aec9a87350c80d8d3b14c546666a18a5ea1df350c52e4de39bc643ba696caf11a59465e6f587631c2a14dc29a8e92a32b0ebc37d8760a327464c0de8756a3271d642c4875aa1831c5c8605121a2421d7c05381cf1b6141f65f0907ca187430c3b250bfa17e1d927fec60708ea3ff2806c3892019441e0859106a32306dc0dd90311d8d463e3b386fb05de3b3a858d0b10ecd3b160db81bb20623b12808d0110eb93fd61c08ff49f83185c7e04fc584423f126b7cd6f0ec93f3e10e83051f9d46362fb8e3d0c023d3a89bcb5716b2320489b4e019c021d7a86fd0df0ecd3f4e3058fd29f773eec3b3518ba1921d3c0354d21a19234827b6cf751ed93ed67da8756a31310543b35187882a1d9a8b6d16d0eb938ce67884cf1c66072c3ae518581d21e5c07151838eca1c5c7ed5181860a0c1c660517f8e36362a8bec6090e6e41aa8bdc7371b1545e63b38d7d22ef0e0476f517595de34b28b9c4590a313bbe01f8eeea0fb3f2c83e517188ae32428b7c5290a3d45b60e58d6aa067130c8194ef99de21e5477c516b85fe0c04660516985b60b028b3c0a901563302826c09f0ead45667c98f94a2ab45548ac87709a83350469c8dff209a253a8b2c0e70f0e03aa8b1cad722c343bc5758de2a2bf1b845ac50658a5241928aec6210c4638628adcc9b198d407680e8d2ca2b329ec1368a7ca2af16a4791515594fa09ac53d515394f61f1453e4faf9f5e33a2809c7610cfa404a8a8c40f0e921d7a8a7cf290fce3cc2715ce2b0eb545360e580e6a297402c07e81011c4930ee61d8cc4a2931d744cd8ea1228f26944dd4d498eae22ec6a4500fa1da403a850ce5b214145163ad856f20a936663ae84851b31450e30a84851cf145063ab809b01aa3ee289fc14d17b208840149138a27b00a411d4cf981e603d467c8d72986f02cc05a8c371ae53a564e08e951336269289dc75b0e3611dc71f4e019d6e1e546d74ce78ec2339c3de8e00a27333047118eeea26f0d6c3b851358eba0fb47135133815244aa898c9b121b626ca897c759036e3b92896c16902d61dc27a9cf53097e1d62895c07f1df544a61648770a24f43b459f4f038f6e3c0a892c39f0675448e1cf8342a243126424b8cc2a23f082c79c511d99b61dca88ad1150ec9446e01c8de6a2331d9438b8689222943268648756a2231d641c49110a22f42446688cc4a22b3c843f28ec2a227334415a8cc4a223) (ReplayFast.packedGroup 6 0x498654492589df701f477d51d994ca1d8452892a323b229ec53e8f6304ce4982959ca73151249547c592b2a3b34a8c92d91d91ebe44c491a52b394de49649518ac5256549b613a8ced0541355603f80e8a3af00e47714f2f958e2b6a74dce9b12c148169028b5a9f132d5c88b8b589a9f114428e4d43998e35fc78d4f0997c62f7c7844c5598b2315289fcbdd17b644fa7becf7d1a85341e6838d429eff341c7bf4dc19b82353a92ad2551f11367e92a8ab2a4b349545584cfb99f649627cbcf9724b1355e4eb8d56a4af25b492b4f3f8eb63bec79f8d9f1e5e1d8a919d03f246548c69188766a2e345c43b04ebf9a2e3afa93bd2770ec549963459264a45305dc91451cfa39e1d8280bd0170ecd47468e887609a8b35143af4ed1a3c610547704e73a32606fa952c60f25494a0604c9280a06713ac8195107860e441a693c20b1a4d4b469688e729dd73bac3b2511b81e2446a878d0f11ce530367318c0d1da14076563901ca59b4b348eb4f5b9eb6355271cc9b1136638e49364dff9bfe3daa930d2611bfd387633c82cb1c3940063af81cb02ee4002968c98521e14a1e34e9286a59f3aac78d525b950e496a93fc40d24fd3ad63ac81b7026e3ad2966d2c9137546be5288a5914de46bc8ac8b5716b241441af9292a4bf0b8490452939572444c8698adb150a45d492d9127155a4a4c92f52cb88a6147a964cea113394b1e4d889b3226206440c68e98a58b2ffc77a52c39a762d3a93fc2d5042e49fa960ca7b0bf629f26a8c5f704ce39cc9308ddd1aa13bae77487cd1dd54afe528876114ce3a8c93e4ce994f629f48ec8ce8a57b16dc86752bb8cea408a882c75f1c4634028a9d25b22a6441295cca6f25454ade5668acf05660adc3b8501b996a406a95ac0ff22954ace56d8aad22ea2b0467791631f3d4ac64ea8d56a55f2d5c8f28b58a44348847b450e787c233046b690e698772fec61d52ad92d6495a955c1cb1b494aa66d0907ca54f444c7d752098506482274dce9b12c54876141921ca54b11d484f507d9ada41f466052a3950a496a950c031225d4a7e6858fd6a53b092c1268e8aa25b3da46ff5269959a2b3c93482b7056644b2904c07f0535391e2b78efca35f29cc7c08de514a22ae452c91af14de2b345678e470cb229ec5398f811bca294455c8a59235e29bc82592091c8d3e9e6ff89909bbb37fc7b14f4f959a2b3c8258f4e9d533aa46ee5237a46e3e9a94dcf5f24163e9a94cca5b14dd3d3e32c8f4ea52f2b0494aca8524b62ab2930c96112c643f46699260a5272cec948cac122c54a3e4e88d54a51b37fc4c889a4a517020c60e528984063c5a7aecf5d1ce54a1e34f8df8a50b2d5c8488b589f8b00ec04c8fc4a50712dc79b4e579cae3302940c0291f4949fe13e82c7014a0b0293ecf5f1f4d49ee6548ca51bf149e663a851ea4ef1d6c23b8c8920a949d6163823a9cbf1d6c3928e5ea48f26c492389b2985336bc6148df6a4e73ddc7b28ab91d3a3eba938c1cb015a36ba8ded1bd0eb949be13e82c71fc5494e7768ee91c56494a720ccad1c8149b62bc8772a4d71d6c39284bd1d7942764a78e67213949a68258cc524cf2b3415a8acea13b37fc84e8d40a2272b34567904b22263852761c7650b563b0a932c5a90b6e3c8a931c5a91c35406e655901aa4c314cc29c8cc6a21732648854fc18b523f027b3ccd3198d39a638d875a995f32bc6448cc6a0ef0f5c83b4f579eae3e9a698cacd05662b3a71dc4591c75406e3b08d650fb63c42674c5f7198d47560e28db0a06f181c33e8672a1433ebc7bb8deb1545325e2b8856f204617d46634e579ada395a7b8cf711bb935261e183c70ee148869108d48a35f46bc64b90a09f3f325c69d8f9f206e47526a0c977244235027bbd1af244225dc7bb8ce9203634c47348f6715cd497e64b8f9e9c8f46bc64b8e46a16725dc91090b2a4bb325c81b4e6ba35e25dc9108f771cd53e9e8d78fa69cdf25dc9108f771cdd3d6e91089771eb53e268d78f889bcb46bc6f24f61a35e48844bb8f771ec13d5e91089771ead354e91089771aa53d6691089771eb13d968d7897724423ddc7b24e67a442399a7aed22112ee3d72878d22112ee43c269cd22112ee34e26a3d2211a8d37fe4bb8dfe9eab25dc9108f549a7b25dc69e4d3392ee34cc4c189989f5b46bc4bb92211eee3eb26e0cc971b81377664b8ddca4b746bc54d525992ee260292bc97712fd49568d78a9ca01315bc80452539ea63af274bd1931bdd39964bb91af244239947d392491d2d42468f28cd321214946678909aa49f347c745524da3ca0cf2892c3ed224935366a68d549d6b1d640188759021a0e3c75a4ce385be338a925c38f04714926532915314cd325e5d083ef17453a564d58e94993b327464b52478aea06443ae50dd8eba26744d490dca387478c8e14bf997f23312902cb4b15ae4812922c66b0cbe37e2921c6690cba37e2920d127169d48fe2ec85db198548f67a8823aa477360c6fc513d859644f2761c7650db23b0a91cc75f0396459c75c4cf58eca07dc67a52379ebe48d66a88e729f47020413b8fa2a46733047118d6d1e853f5660f8c271fa948c675790e11dbd48be7d48faea45b1d9436c9114a45726c40c689b2a453072c09d81b70136102c0d952279c520de2912c38b1db5488e6a49221914a413445351d79322)))) (q (q (ReplayFast.packedGroup 6 0x3c2638c8689260133ee67d89611f2e352c49e893b0f56258a7aac7590a5a05ba91dd23b0ec54bae97587589a9b35343ad5313a6261d7a69ccd391ea943965ee90e4993332643ac4ecb9d961d9290bd2170ecd2f6e5ed8f08a653354437e514fa29e1d7279ac0671e694c9e141817b0142407a69bcd3715992fa65f48be521f92fae5f78beb21f94c961f6829ca64733c40af851ea643087c3b3531f8aea062a77ac0331de940663af903f203144b63b38df30f4a3b3a5fbc38117ed380e1c090de99bb099466e52318ece0e049184cd599aa380a84ed09d22593f468708df2a3ef387c8fb8fd09d8308cc760531da07e3802604c3450f420d02608cc1118123b4a69bcacf209634da98dce5d22b54c663b085b11e1e17dc12152b59ea208f28a5d14b256a03ec71253178eb21d6c25e91931ca231ec804531582a6054477a4fb581de3ed2989c1cb207e36ba988c06322653d061038f40a5431d641c492a09cbb1d9425e87191fb539ce7398e5d03814c3e38c87109d9712f438c8eca9967156c7274ca9995232cc787530d9d9e437c985c7490ebd4b96972875a97c72f8c5ee8d6d07ca0a6a709c6ef1c254c263b3838b1dbd4c1e09d84f30ebd3f9e7f38edea60b0c3c18883bd220944b64a7875912763ac489651c5a38a0cea981c3930736428a980c1771b154bfe39c8d8aa5fb03d416980e6a5f71a243b252f99d3a2a928d4c1eb23514bde3ab802d01e23bca6dac67d1b694bd656c9160a21f443c3ad52f3823e075c0c5519d897a46727a5cd89198636ac7a551ffa3fe1d9291dce7f24753c167fb8c9d198d3bbe3ad872523963f0a872d0e51ddd3c0e3b18f031e09411e4c790dd1356411a978ccf1099e398a977c757206a3ee279ac2af00f203bc79a4d119c12116468852cd87da0a9a7aad2231eea255c95689911eaa4b343ad5125840e0c1489252ed840e43e2785c6bf168d2fe61cb8eda9a9b3d646a650f1933a43c287ad1e305ee1c42733c8cb2112399a60fc75b08ea49aa87ed0fd1d621d62613cc27183e3b4a773cee721ea2fe266fc75b0e323cb26b1cd630ecd3a167428cde9847308c7854c25984a307c0b052eb98f63b0a916c7650b5648b2974cde51f154b9e85d90bea5cb11d472f4c3b8eca12e436d8e429d9b1d9476687211875374e1c58ece99331d6c25b8ec719323cda761c7651fae3b2c7618dd2a5c70fac6715123823e448a970c14708220de296fd161252e2b5a61dc765222a1b5c76651aba356474a66fccdf0ee547be1f091ee9e0303d47804e7596ce39d281bd23f206d457e8af8b569c3339dc6614ecd8eca3b3437687651d9a1c8c70c526987c2426a8d7d235257d4a7e36a86d7253d3e7e1ef8ce2a42f04d490b5147a28e4a3a8dbc0ef236d4a4e3778ece9f7b0b5416051e985ee3b3a92ed22324b93ca62438f289aa30e843b34e5b9cb60e7c3b3517195124952850d2351d421d6a7b0cf612141354e3ad8d531d4248d292ecf6d25594a8695087589cb7183472d4d6385ee45e2838c09b20e538467a4817902f6477269ac75d099e34d47f74e698be6325a67fc21f24dd44be62d8e14a5b7385456b51dd8ece35f48ee5149931e452295cc76114ce3a8c95c4e5b9cb61d9a8fec34f23f9396e72d87590f9e1d143af841125b5396e72d8756a32b387c8584e5b8e8a1d1c3b38e5b166a1d943ac875f036e27248ca8ae3225e3a7449e8d4b129e255c4cd875d1f2e34cc67f839d0f9e04ec1c18b8f0ec229947348e110e7619f404d8b6720e241cc679871124463da492b899513523dec82392b11efa29448888221043a3ad48778d63198229cc3ad89851546332c7c08fff131e3794869914915124a3c92c8a591f1a29bc8ac92a3155a2b1c56d9175224e49742dc91d11b11396e8ca912f0eba1d6467f87670e761c5c1ce87cf0e220e243ac87670e8e1d7c3b0809b20e633cc09d8f490cfa1c5c0db8edf1cb619848888221043a3d4c60b8d63198231dc6658fc318e245c272dce1f0eb240dc33c803122223a3c60b8bff1af944be3a387590ece1d143af839d07361f3c67f893d1a96253c4ab8b6725b642c49118f6924ae1d5c52889c90eba266c49e8d4b1f2e26544d49047256243bc6998f7b1efe29945398f81043a2b8c3ac83890ebe04ec3b08b8f157206dc018912f21ea1d6c4c28ea1131e26948a48e5b251e495452c8a6f1aa2367c8f48ac515463e3c7de917519de4a4c3ae8ea1133629943b08a5114b229bc6a88ab91f7a45d4677803114e63e045c790d5168e3e7c8d78acd209649a45998c3b05a2492a949c765166a3ad494991271c4613142b7925d0e7244228f4c7590ebe0e2411091e90ebe026c6b1c0310ebe06dc1c48f49182e358a96ec07f1e754b6e10f91dc9bc311f46f04f5b87ca35b41e052c98ec216e434290ce9a9b35349648f5aa5b343247224d2d95ae34b28b4c09d22d14b5e8cc8a72a5ab2b646964fff8eba13142b78ffea25735b48954e579c42395a969ca6f246a296a6acd0811fb2464c8648e8e99ff1d1467f4d55812e355267fc7670eb245443ab87cf0ebe04ec8ee8221043a026c67f4dc19b8235626a8ca512546496c53d8a7d1aa23d7a90ec3e524393ffe6f087e11ffd476629785310ee54ace704851e9f3f299453787611f3e4acc8b08a7b14fa2b5c2fb8ac123b22ab27b5cd471ed1) (q (ReplayFast.packedGroup 6 0x43de38d90f6a5130854944502584ea40927dacfb50ead313e0e98c4ea1cb086c872531184ee4c42838d0710ebd3be677c8756a6a731749a94cff881233fa9b7ca511efd341e34492fea6933dec9a4534d836e4d32850c221043a40fa9afd35f139242844ca8d0725622614823536da562341a878ceaf22f14d269a48d069eff3dfc7cb92231ee93dfe699898513263dec7bf874513913a666a38f749fc709ec7f14cbd8eba266c7508cbca3b703bc03380c697d3491c5f491db1d31428669989951ef53f366a8839f0a313f2e7e58fcca54f0d7c9534f599eb2428289ec7cb227a3aba689c6f722dd31d67168c751ae93cae8648f2aa3931bdc8e48d13198d428685090f0a27b07dc89e51658eca45943698de7869e3bb299ec2c5267930d63ae808303964a2c61a4d73998a35cc01a8de6a36f026c0e591b6997f32fc6ed511b8136446a90bc767073e485a788cd51073a3c4263ccc791e3d4dae8f18e80a2a725844b18be90a724a1295cd2b922a64a8a9b4c3ef07c21c427e8c76708163f429b3c60d21a93d7e8a883030781496e951925b24923d7a8b4c2c722d14d963b3814d1bf54d8e3ae8595099633f29b0c075053d4d7e7cb92231ee9403610c814720194d7667884cf24d30c0c934535ba302426a87fc41121fd4d668e487e722dd4d5e8c985831d714d5620a8dc0a2431d9c10f9120a6a731948f05351959a19445674f21a3c60bbc790534f99661c4277dd03f1df539fe36a8e7e9c4f1d741f18e269e531cec7944e1b9a3e386a9a6c13b1bdd4d2e4a78eb1267d4d2682392b09c872614823500fa01e390a639cc9b192a147a709ce131a3131ae6358c731d9134de1c9839b0ee1350630d8d40a13b42747b15225a44a1d9a66accd51a6d3ce63b085b90dee474287dc613217243ea7c1c2751982340c9884f819f023e0c9248a72a1170f848454c398ec21a0c2db923f1e3d2f8e170808304062f8a8f9c1fd23e630e479c4f69a4463da29a3c4870d0a12829a2c3e1268733b479c534181de01e407651498ebe27248a4928ea57b4af43b0533f92ae4ab26abd2b11aae45244e3528ba5161d7278bc21d1e2d37462c68dd0a67b4c847f1533b844244f299cc1c3039a1dc2890c767082242c2891d12318120cfc67891209dcf3bcc8808ee6a24335441ce91730ec14bee3b186071bf132f64d489bea36b13148da4fe9a3c63b7a7b3d1db1ecd38be3ac8163005e38ba85ad20b2545430e6ad825aa53f1d741f291bc997f32fc251929e9e8f3d1c8614f099a3e090263ccc791e214cde3b3839d044a37ca8e1c25d23853c0e8648f029d3348ac74c9130a2cb3544770502587923612806c381074e0de28bbd1770ecd33e667c835306b2428a647cc8f201944b689690251be541360868324a01b324c7274c6d9c4637ba87bc7631c561c6487b8f069fe7045c1a14c6fa46a3a969238ea4a38707c41204da38702368a748c393068e3022643c5d91b693d161ce83031e8945ae8b58cc11ada4a260f792889b0b0f846c24f339e66321c7484e9f8ece04ec74f4f9f823636b28f4c767070247a28d5ce1323553a9675091310eba33449158cc4989711442948d749c8f12dc72350e5814600a48724ed387021d9a605cc0b18263b4a7b3cbf51ece43f2626cc4d18963a947cf514982ee1d6c4c291489b6b36d43b04ce183723382774c765021a0bd47744f5184020aac14f52b599e6163c6d84fbba0121d6a970c21f25c1313e1718eac98e314b468b4ec58d722d1a83dc2ef20f53c763ab8f1d1de200cc7624d058896113c6824c698cfa31a42ed861318e219cc3b3821f0b72314c62784570dee3c7c2f882651f761d9434492b507160e243ac90071a0a1d5c7a890ad0482347c8ce875aa56b115c2ed867d0b721bdc634861318e219cc3b3821f256a115c2ed867d0b721bdc78f8c690c2631c43a2875f0ce61d9c10f8413029e0e7476d52b5a56a0b1c3ab4fbb88ae176c33e85b90dee3c7c634861318e219cc3b384131f7531c663485db0b7219f47df87470ece31c434487650702115c37b8f1f0432470c95a4c718bb616e433e8c7118de3fcc2ed8c7118de1d9c6368fbf043209942768759071208f401887569fe71bdc78f4beb97d6434a636c5b90cfa1bdc2f84c718ece3efc63485db0b7219f422b86f71a0a3c7c2f88f510432099495a8fdd20c20e2c1c48d1f0eb246743ad52b59e3e17c46828265256946768ce876498d319f43b3875718d231c463684990bb616e439b87430e821d1c7f9875d0106403482682190dee3c7a826cc5118a6421424c875f03961d5c636904d0bb6332437b91d10be209948b293370ebe3a2c86f8c2f207e3ae405a80b3047940363ad875f070240343b291931e1242d299bc251266d3fce24c875f0eae31c463685db0b7219f439b86130dee17c478f82191fe63fa4267858b19e6147c8388cbd0eb2370c8328cb50da63eec97d4ff398a2314c24c875f0eae31a46388c6d028e3fcc8908edb0eb6464c8064d8d80c6301c1658d8c9b8711fc6e18638a66f093c0705335a2c237ac56b4f099e121d6a999c75f207e42f2843c271210d4cc63b383071be53506238847b1cf13ede1048fb6a13b488c84e50b3a16635043ac532f8736402a8cfd19f1a3e08ea996c76318b631846bf86091e3148f610c923ca657382422c81cb01c1) (ReplayFast.packedGroup 6 0x30f68518ef0a1330fbc84c511da2be46c488e9136a16700cc11d4bf597ea42ca8fecc7f1cd14c6e98d8ff4a3c332ac6e24e419e1e32a4720533b83ee4cea6b2c7611e1e1fcc6b251fb80c647ea821d1cb19853c6e1d29306a32f0dfc1e782cf19c13ab61f38eaca6830b840209340a3b3340c81252e187024b82622d15f2362342c622535194a2414a924d249246938de71b935123b145868af91b10ee54b6e96d9160a3b347648cb50759d5641d478d4fdf9fbe410a63cd03f1d4d3e7e17a8f9ea573296c53792b8a2cb294493e4bed93664d4c4d84bef97de2fb49084cb198b6317467452ad98c631946744be597ca2f9c9084dbf94a24962913d003198d31165ab8b5922be42dc37290749bc315c46f052c58b724b127b9cf730dfd38fe2bd84b71c7d30b639b8f86987f496c5564d4792ae351a713c99d1c4d48263b287250b524452647cc8f1fee331a992c40125c545369518d9e9ddb0f347765237a1a648da91cd20d17d24a3a92cca5924b1389e7d38e269bff3e9c6ff5259a2d64962627c9851bb934ae10f82c31f913aa67548b671a552fae1a682f1022e0f8c19f4c1d82ee3072859d0b3246a294493e8beb1cc944d693e922b248e484291bcea5246d415e8b08ab920ad389e4d2928e993f0f741e987709ae702646b94c4d94b231329b9ce0926e530ae7258dc49ab71d746ad8c2b214d45467128cc50402302262cc17b21c139c652d8e70a68b4d1462c839f060645440a38e8098b31d143af4d859ada36129a2d3450e8a1d7a9a2d3450eba072c0bb83e318b2327c18191510ec2333c7138737237a45b4041913506720cdc8b38c4f24720b94341914d264a482461f8c2d188a43846be9226a473333c8b38083039605dc3b086f70b6e454495e8f1f0e8a382491c8dbf0eae37b405892ac9c4f4d143ae81cb02ee0f8c62c8c9f06061d8437b86930b6e4544667808325e2398c76a8e270da60ce48b38cb122ca31e48f091fd268a1d741f181cb02ee31643b080831daa333c7139167193e0c0c9788e630672459495e85b70dee3c7c7048ded185a4cac61e8dc5183a46e471e86930da632c463c91e11e7a347c8a885a90eca379c6278d4907861d146e5819520022fcc7368196a3fb1d8c8fe87650d4a1a8c13a8745247236fc8c990e11c7e432477d4e6d9cda3d528b2c69322a2333c172867d0536480c90483b90ec643848b2534598b2327c68f83030ec21bdc34985b722a2333c39c84cf0da632c49a28ed322a21a4c39c875b099e1d8437b85b70da632c46508c9f199e499436b86a50daa1a8c3b187450e861d041f082751ebe3f5c705858b0ada4314718919324713f5e3ad84cf0e721d8437b8dc518f239a47eb8f0519be464c64292391e613b4e3b28de71da60d3c8fe8e2b07720edc77587631ea61d6c26787610dee1ce436987450e861d04722875b0ec21bdc172867d0cf632ec3ad81cb010648e487c919306724c7c79b4cbb9976464c75b8cf721c234d40548dc299771d6c3b08f371e0a408c2298cbb1ac939166e28c791cd23c14722919308ee3adc3ab8cc719ee326c8dd4dc399e636926f3c7651da6379a9a2c76122a21a4c1818c590e72133c1dd8ccf02f643848b287630eb605e48b38177077e1bdc2db86d3193e35f48fe87650dae1b543a291dd1fa23b7c3a187410eb20e4c19a839b070e4d1426786930ec21bdc2db87390da61b546588ca1193e36d433e84531fae3fbc2c58dc2a68b4d1466c81c71c1636c47888c791cd239428fecd1f1da61a9c8fe51659a3e16dc2d487651da6459262cc76118a6315c62c8f4aa40f09dc903537ba3c63a041cf8766a08b1d7c04d90449b4b1d7c6d287a91d714c1e1f58c4ea4731d7c91c814b1d6d4bbe3ab90a301364bba67bccf7260e1d628d8cb570dca2d62674cce91d461d828c5d223269624f2907c20907da0b849074f7b929e3dea924cf671bb949669309259249229ba672c08319c939ce01e8d1c985701ec1ed818f1da9303e6078c2b1ce543468688249227d39ce739918aa4af464c2c18df69b5f33cc2c88daea12705348494e0385de0e7410c8e02a61b08641ce82ef07024c32783c0671e0d4ab60a6923299eb3d4c25e8765079233d2926c6bf2499488e91192ad24ae46c47b4528f930a1d6c906928f1d4226746ee4d47a55a33ac6a353799bba33ac8595377860a081484c5375873a3022610d2a118424442818d193206238fa64bcc9720454dce0208518a4bf0f84104925ea6e33aac8324d4d9ed237727c0c2e50cfa422a68dc0411a3539a67349008992f17f464b536d8cfa185431c52c59c3e08643b0867d18f1451e7d39146980b30149624d479a8e4ab492b91b11ed53dee74c895724ae4d2c49e8f6aa4bb1d6449d8eb124b94d2669e93489a6734cc7b18f7b21ba4db27a3c6111e8d496654592589b3f2a2c6cf5255951649528ccd1991f0145ae8cc8a74a1df43bc7c04c4da1de29d2947c9bd251d33ee67d89929edb33ec4ca4f979f2e264a7b1cf97132934ce7cb8d32a16742cc7b15223a4463db27bad2231ee9351e6a38f6c9fe70e2c6a88ece9f9710447f58fbca35746ac3b24be197c23f2a77dcbd91df530e662c8c38984f1d746138ff2988f311c6264da19b4245aa69ccd391a9943fe11290fea2db1d74041916ca2d3085c8b44d418926350299ec2712679))) (q (q (ReplayFast.packedGroup 6 0x45349ad917519de4a5466c539f94ca4b5c5fa539da47e38629cdcfa91bc54e669308cbba2b232ea7d0cf991f4142d68ba90b49e3345d49b5cc3926d532ee7cc935b1f433e848ba8cbb26a93366560916326163702924d2b9252a2fbc95692489da734ec6f8cd9f1be23b4a9b5d36b1b9a3362968ca5125a1378e6f18dc0a23f40848ba911ea5bf45d496f511fa522370296fd2df1b814e3e958938ea117458c6e050b599de37029b5cd3b26d53dc655192b9158244ac8ba8f931c1637069618f9d1f4237047b88d9f1cea326c824525594ca487c8298dbf24aa45647cc8fa11b823dc46cf9241216a45d265dccbb1ee1441e7d78acd159e499c8834e0b95464ae4560912ea6d73e846cf936aa20f196432991069c572614715875aa21b2d6c64d8fb09d831d84170925f04123b049544f5da52a3d7494c4cbba482367a9c7cdbf271e32ea715d1631c564bd2675cceb1ed93a6674c8f6ca16b40847bc8acd159e412c56086592169347686992dea56737fc947512f954644ba79cc7610cfa3ce2739c1cb1ce539be8a68e6e97eb299474a8a5120a52fa6532929917c14b469688be917e9479e2be8e84987f39c461f528985fe0a049445383a7064a527c6cf8d23ce495297acab922c64bd45668acf24ce3ea43298ea51cc9346e0418d1b256634726d0c17902f63682897d12f18c24a6a95cca6525714bc622c81cb25e2147a897caa30ec6458c897929b94ca4a6c3b04e418ec216cc72051079d4a481298dd04926aa2d6c75452938eb21d94767912d25264c6a637cbef255a31ba917d0491cea3dbc9aa8ea916b63ec491b922e97c3294492d4bd994a22f62735cdeb1f19351e8048cc7098a15aa7a0c2811e8139be9ad91749a7334e47ac8a5b1cdd40a60ed83e7205133ae7ba8ceb23153a667bd8e991a8d3dde7bb8b3d1cd539d65b08e749be32d7c6f84d9f96be39d27c7cb3d16953ece59d8fb2a2d7296c8b54fa196ce3e827b7cb671edd45c68b88f8ea4ab49547c74de59bca3e3a7c5d1711f153a5692a8f8a9f1b49547c64fa79f4e3a5292dd25b1b3d2f6692d8aaea5474a8c557510fa192018c88787629deb3bd43ab5283a5061d6a624c40318914cc69988766a6f34de484e4bdf97be2f625eecbdd17c13df67be8f9aa6934ac49a48f9a9893074c6244f819c9617f481151338ece3f3c13a83e1060644cc8708e811dbe35446be8f81220e44346dc820b0dda1bac7058feca2a7454c6ee92369f030f847c0908b1b260b8488f8f1ea4c71d8c39292629cf339e46614bf594ca2fd43b05135829a052c7e79207207e44cc87052d194ca4b4489a8e6497eb2fd4732519fa33e3c629cbc5d91f814e569ac91b5198d4dc6293852b26e148de5ab8b5920a248da9c9d22b22253e968928c78a2cf08641ce82e121c24cc476d9167198200f47d282351bf94e4610c84152161430e17080410432430a8b2cce922c9429e3b3839f028e0bbc7404eeb83a23baa63ccc790eb94e069c083d9214d3d5e3ae899b1d423d5a9c7d22b24194e366528d64a7171c647e18d8a9d6738dc749858b0a4145ee344917a9833089c60c8eb2a6b72ae46f59020983330649ad5389a2264082979c08307da4bca9c3cbe519624a1277dcbe51df54e1636f91b4a707389c82952dd84ee4b72683c7191a0d4e0610483ad06794be68b192f926694dfe7288764a6fb1d7423f8571229d3d7e1e283d31ebd336670b8764a377370c8ba4c9b9b9a2cca99acfab2669370e6f58f2e9e533ca43ae530ba30e4c2a69acac117ca4a52739c0ab1ce52fce5f991749a9b253c6a6531f98e6331a715d04b1c5543e687092c522ed32ee53287612562487c6df9261241a2fb48694d4d8eb224ec7588d4ca5734ae45564e458dee133c6dd5205957229943b08faf240a3d82775c2d71d594cc60a593309c57499c87e4f3194a23eb2695c271082234aa623cb3d188d32165668acf05760afc69b4e6594a23992782d1271f3a385c5a34e31a57a2d1a94dd16325ea412c94d8fa89faf133c37b84590b2a36ea8c5cf752315499639d8f86a1bb3db486e4fdf9fbe3302650c76300ce0abc77f4ed39ee24d52941ca7b14fa17fc960928319d149267529248a3ab06d48ea51f18ebe05cc8f84f5599d249f2670c3c719c12fe63b3837d17f134262498d0899c70ec46714f679ece4cfa736ce6d06061d9a671c1d119c53bee93e8faa9cdb1d143af8767028e102c1cf8e80a40b412c90552839b224a0a675cceb244533569428cd52409404e73490129c33421470c4bf39e9e4082800ce7d20a94a0e2b79282a0530b8c8144ebd89ea3af2675cceb267d379e5608cb125294dae7b88dc098732cec61c4f9b94a243ba6f1cad71bc53ec67d88b5c9a7734ec7cd4c479a762d42893d1271f3530e68938b50a2572b1c56e4f8f958a3e3a7bccac515b934f669e8f789f432e3c7d04df1971e37c27b8cb8f1ee149361f7924c97b32f6489551ab870246aa756c39b1d5946e68dc87649c7f38fc3ad532587464c926f0cde10eb9307660e875ca4e349c43af4c0f8162303a5f0c28117c1315e62b8c3898933124623519787fe465a849c227212542be85787669c07380c3b34cf799ee4daa872cbd921c94b86177839f25c138f66f28f8ca16b42d4556523786ba1b9c1af9236a37316ac3738eba993331ec7fb8c99198d) (ReplayFast.packedGroup 6 0x3362928d1751b7b1d9459a8dcd1e553556170809b0eba4abc7c480f1007215c46f48d55230a46040428dbd229d37866f0925120052fe637191b49d4f416c3ae51098eba131404d9108a6673dec4e4933298bb31946308c5d0b2a351a9c4d03319853a361ce8e8ca42f08249ba5147a28e414a999d20d22923d2469e525b8b2a41b25f9cf8d15724a5c7958be517e531be8a68c6f24b53ace6a88dbaa5972d1c9868dcd252e29948294be38e36416a739ce730136072c6a28be31b0e436405892329c6f38dc9658e14a70b4e147595297957245348b88f2b22ea4d6c7bc8aa3252d4dee59a87651b9a45648938ab91392253c49d8d4b0eb23ac499f92411b3e3dbc9aa8ea916b641248b18ac1252a414c9068985200944262b7903922114a4655c8deb252142f604d8e7326253e0e0a6814b1f0534f67bd894f0eb224ec7588f6b251939b66a5933f130a40126d1cda30eca39b43ae81c91a7a1d8c38d8767028e1d1420a90bd26f605d40b98d7d073e42bc9999217244a3fd40518759233a39743528db10b52464c9729007193148ae5f6922b271245d26d1ce6d0eba1d9c0a3839f1b46088410e903f1d4d475681092a1a2ea3cae3b391591be139b67368ea11a7a1d8c38d8aa30ece051c3a289c9130a3cac9508411014a47549b7821f26f62fe49328ab91a0e362c5a387350e5e1d0497091211d0e3fec8578b330eb224ec1828387097a416c82c8f751d2e294465e899b24464ac480290ef241a49646f290e514ca414c775911d256e4e843b08ac125064a529d0c7671ef24e82872c2c7014a439468a8fbca5431d9c20a87450ece051c743839f1d020c1471192a10e8a1d9c0a38f2b1cda341c743839f1d020c1471191d51a7a1d8c38d937b1b161cbc30687430e8242ac9b490a716662ae49b78b4715c626147508aa3139212f482d8f7520b23a5c4cd8cbd2562294488f920d200a488c81d893aa5431d64950815d20e5447e8cc92591bca456488f8767028e086467190af17f20e1c95b911d1f41447e3b08a6524aa4a0c8298b5716b2414494a835f2226447a853c767082a429a795c767082a3caa7bacf751f2d3cae85387649967456496f4d8998d23622845d1752096422a999c767073e3a0418293329d2f1d9c0a3937b1d0e362c7118e9719654d8615793609b47368c3b3524d99a63784678924c99772ae43b392e924b232ea6decdbd24a30fbc9284f1b8ece3c2c7fa90aea58312f453d8a7d2582482c2ff8f1aa1ef43dc7958e8297df24ec6a587591b7e49849068bef255a3d9c80253a98e3245ea69ecd3d275239b43a28dfd1a0e1c647e2875c9e3736448cd4fc58ece3f141658fa31e36026c0a38415208a47c480c81b9036a425c6be920703da43245fc8ced1dfd4cf6208933c9bfb1d9c3b28415214d308e3b281f721a645541e68c22a1874ddc81f53418e764c3a69ec767028e1d1469e8415208934f63b381cf1a7a0b84756820901364d04020839f028e06e40da8219218637f408a8c25270134f63b38fc51cda051c69e91110eca42ac7d251118ece4ea488890a7080e026c0a387451f8a0bbc1cf83811dba087481f8da7036a0bbc8cb811f1f8a0e7c1f68fa31fbe41747a64fa1a0423e82888c7671a7a39b40a3875d21561d9420a90a6a1571cec309930b26f64c3a69ec7672752026c0e787451a7a1d648558759036e026c0a38c2105963f148888fcf1c5e00c460b91db1982481c8fd4d3da752026c3b381470e8a34f48928f1b1f463f147d29019207e460466083ff1b4e4bcc7a681b50aea41749bf4d3d8ece105469e4f9fa46a4e8a908c2cb14f6484411691daa0bb0b2c1cf905d070207dc7cf900b062a0c6416982a924263c1c6ce4d3d8eba3a844cd8e6d1bd62ae45328b4727522a943b381470e8a2724822903b2326261449d8d3d1a963e5c65e92b11efa4ba492e82ef0eca2ccc25e87191c9a42047fb857519d23cd47c48a511a56487c5719398a4bb1d9c0a3839f1d014ea63b3841527521d9c0a387451cda497482291930eb24eb48be8c2d0eca478c349900d0ece47dc6ec871b028e1d8479c85b90cfa1bdc6618f1f1996472c28b85151ea636647a69178a75b39b492e871b0e8a026c3b38147208a06d40dc81cf1c024eb48f18c1b25fe362c3ae83ef1f463c6c7e28d7d2032481c5fc8c3126854eb63b38147073e3a0292ed25d275a1d9c0a38e6d073e3e1c3a28767028e073c700839f0e761d740ba93af1f8a46029d7c767028e3a027c3cf8723c63a0292ed3a924ba1d9c1cf8e6d0e3618340a39187275e1d9c0a38745039e38041f78f6304120b84901807f18323fec94091809ec71d144e493a91276352c7b18e43256226143ac8a6526921d9c0a3809b0e8a261482281b50372464c8148e6d1bd62ae45a3871b13921d043a193ab05de0c143b28b33097a425c7fb86271e42294464e8fc51a56487c674901918f22b8c7c5899b1d4241648ac9005241a447473753af8e22478c74053ad882a1d9a7d2cfa50eb939be6f890531cdd4eae3b38147073e3a029d4c7670e8a105481d53a19a5a4e828ddce6b22b24a548dd8df0a747299495c92991b8639ac9d153a78db646d29d2ca652472414c92453a3a2b23e828d7c71b22f53a9675291aea7433e546f8d241224e37c27aed0211ef2412c9338ac121fa3d7266ccdeb1572)) (q (ReplayFast.packedGroup 6 0x1d8c55187671eb242d495c8c9b158244ac715917519de3b4c6238ab915461d8c52892d11f52441a897d30b225d4e4e3b28dcd166a2ae45f98dbd253245d491a902117da4e4a897c76720ee368c4e488cb2536026c8448ae3269a24ec532894f1d323dec4c2904725623ac47b592b325ae2a8c6df9349225e22ec7ac4f19968e36f285ad159216a3c645a3512f966a2ae45518de522b21d946e68a650ec64a6495c8bf315822d1c895917526d629448975077a536020c04d81cb25fa1d9c1f687610ec62724205901502ee35141818d8721c605347fc9357037235b47ad9077097a30d43b3871b0816072c04d817726ae12f48e583031b0e40540a68f5b1ada3fe4871808307da31548d98f37199e087410392ed0aae1544661829f05c6115c6208e291f9a3b3a61ad16d186a310c1718d371c523b3c10e8d7d221e48ca83bcab91b46232c7bd894f1d322614823934915464ac47588767245224ec7b592b31b7e3794181817708163d6c6b681b90396026c9ab808325fa0fb43b090890ec6183438d8ae30eca2cd46e68f4120ee45649198d372192303c8f49307117647ac6f68e1f201635247ac82e51c124ae4560912b22ea449c60e87650702468c92985570aa208ac68b852d1b9530764ce8c1d253e45b47158cf11c7e30e48898d9f1ede4d547548b5b20923ecc5a38faf1b1e344c7d490832262399294dd30b0ec6026c94d87591d4e1d743068e8f21aa2d1c3b383890062435c09d81b71dca368c4a788cb127a4dbc4e48e99197a4ac47cd8ea113362ae47bd871b15462b8c7a490b1130a305c6be900517fe48346df8de51ea642243b1860d129e22ec98a8e7b216a3efc0778c771d353a3e94d87630eca4c2c8eeceb50ece0bbc3ac813b006206dc04d8f4921623a048ee8e5b17fe08bc7474ea78ece102c708529b93924a6c75387630eba4d9c5a38da326de253c4658e99197a4ac47cd8ea113362ae47bd908915462b8c4c290051176483473393791b7e48d46f2930b157229447b84ea7a53627243b28dcd166a4dbc6d1894f11963a6465e92b11f361d74750899b14ca3dec3b18aa315c62614802920d1b7e4b5c7538b3515c62ae49b78da3129e232c74c8cbd25623e6c551875d1d423dec4cd8985200a48346df8de522b21d8c38d8eb114ca1d8404d90890ece4bfc8c386b7236a22ec7338f1926f224ec91a81b702764a6495c92b51bce2b04722917508a64b6c9b54ea7968e2fcc5289052a5374a6c7538b4715724dbc4e48da3129e232c74c8cbd25623e6c55187670eba3a8404d840b13364ccc6df8de51c2224ec7b58eb121121d8c57189851bba22ec91a8e6525723eac7d4912b1c564b5467792c31f3a3ec47538b471546368c3b3875d1d42026c205899b11964ccc4e48eb1129e384449d8f6b130a377491a92b91d3232f49588dbf21121d8c45d8e651f5644ac55c8fa925aa4dbc7cd8de519de2b8c71592c31f3a1c6c82d8dcd1b3e3dbc9aa8ea916b63e3c52892049f632ccc8248e751ede4d547548b5b1f622d5c5ac9051254d4a6e7538b4715724dbc4e48da3129e232c74c8cbd25623e6c55187670eba3a8404d840b13364ccc6df8de51c2224ec7b58eb10ec61c6c5718765166a37348ac8f99130a416c6ee923525722b0489591752482367c7b793551d522d6c8248a5125353a9e6d187630e36026c3b3840b1c221d747539385274e294467487411c2e1d843a18ab926de27244a788cb1d3232f49588f9b15463a844cd93331b7e379449d8f6b1d6229948448ae3130a377445d92351eba399495c917519de3eac7158d3b1ec2311c6cf8f6f26aa3aa45ad8fb31eee34c459953858eba1d8c04d87670816368c3b0874315724dbc4e4894f11963a6465e92b11f362a8c750899b266636fc6f28e1112763dac758908915c61d9459a8dcd22b226146ee923525722b043a0912b22ea449c69891631872367c7b793551d522d6c7d98faf1f5222ec7324d319b46133c37b8767159a2b3c6989385056e3b8285ac98515722a8c3b18f5925722b048958e2b21693c664c28ab915461d8c7ac92b9158244ac7158f189c231d9c09d93051c21436601e913e98eb331c8328c7499c30b441c683fd19c1353e2948d4e986f1a6491d4c71a15a08f26f4d1b920c9498e3b18e7d1de63efc93151d781e2475a6ffc985244237fa771c02d04c600e40788ee31bd231c27a7c485204d34d655c8aa30ec640847bc8d351e9d4a2e3ae83e502ee0c3c1888e23081642f46a281cb25160d9461b90d8a367388c2058d45202a46cc0a690c92465475e016826323ad3fee4e49235130a37729bac24526e93a1e6d1893b1a964d2c758894f1ed2389a6d0cc3f1e5d4b864ce92e0a5034a249408da0a5c326148024bef999635f271bc033233d4e1e679859521b24e1c6d25385a70a38da7bfca65243e3dfc7cd8da31276352c9a58ea115461d8455c89c915c6253c740839b072637dc61481b9256e2614974900517de456490690211a9a45d491a92411c163e749174f41843a3d02940cc59250138462058e109dc30bdc1c0840b21c63f9c7708221043a0e6c1c98d03206a37da9c3cc0f17bd32c6678907a97e72fcc658929699772a8c92c90531bcf2a8c3b190211ef2379c70a52cb8ece27249588985243e4acc9654e959572487c6f590531d2a2ccc3b28cbb270e) (ReplayFast.packedGroup 6 0x34bc75f8ec7232233cc73d935722062ffc6904d53a61e497c49d8d3d0e821d0c701920d1666466445d8d5322d6498471e876321aa2d1c74e8aa315c6261482c8d39252a3cbc8ba8f2b16b246c48af8c369eb7020c7ad92fd1a9139ce94d8e030ec93f4694d8fd1261627246d1894f11963a647bd8767253639cc9448d55130a411c95882e1223646dc957809b1d622ae4751908915461d8c9b78ae3269a24ec7b592b32332422c4ce88bb1eb248ac9448da3129e2b8c4e488cb21124a6c75182e11ce635543b3911b236e4abc74c8f7b130a411c958809b269a24ec7588f6b25664dbc8cc908b133a2ae45518f5922d649846f292f51546294461f52f5930a3ac446587630c1a41ac97a8689039612f43b382190e363c6c78591a11c061b248718ecb1ade346c280919b20c94bd655c8aa30ec62b04895917519de4bd46e0522ba2d62d1c98692611666379494b8f2b245634e27e8c75924bf4e443b3508b930a3ac43b1876726ce2d1c98688bb16663d648b5929714a239c26aad18726de368c4a788cb1d3232f4958875d1d42266c3b1876726ce4e4469e920d233224ec7b58e0316662d1c7588ab921b23a8c8448aa315c626146ee88bb246a34e48b5914d1f1a4a545f9915915823554895908aa5134a6c70187649ce74a6c3b38da301361d8c38d840b1c2239cc3ac875d25121d9425e876726ba102c17090d90432026c1ce901704120c0c92f83e1266244b47e88ec121ce41f46b691f31dc601e468f8cc52356471a944c76726ba102c170821901360bdc1c092892502338490c91771fce43845ef8d51072a0e8c0a5807f18024e1c83c93732146461294dc09b0ec61d9c94d8f3d0eb206dc01883891d4e435c8ee8fe926164d328eec7671e7a1d6404d87630eca4774985934ca3bb461c8ee4fe98eb204ec1c4860d0eba4d048c390ed1fd23b4460b8d7d1cb608bc60252a19e5e38f49504f3da6161d8c94d8f3d17de46bc5a38e9d1b46232c7bd894f1d3227243b38f55130a411c9a48aa325623ac445d8e67256636fc71e809b21122b8c9a6893b1eb24ae4797917519de370496887631d3a29943b0871b1546416c9b38743168e37048b18fab14a22fe493e52d1a2c626747d5893b129e4b425f7d30b1e7a27246d1894f11963a647bd87671eaa261482392b126923ac494d87631d3a026c8448aa315c64d3449d8f6b256636fc71e8bef166a45644c28eb10ec63a74532871b1546416c93288bb1eb24ae479791751b7a2d1c9b586b722c646d48b28faa97df267445d8b3515c6456475887631d3a2a8c7ac92b91e5e45d46de8b4726d6458c9688faa9e7b27243b38f5503964a6c04d840b202a05dc6a28d8721c605347fc8f3d1b461d9c3b1871b0816072c04d817726ae12f48e58bef168e18343b0867d239a26745718aa3129e232c74c8f7b130a411c9588eb1245224ec7b592b31b7e3a7484488bb1eb24ae47979175269238f467781b906062994728909723364324939935322d949ce6748a5125a23eac8b18c4724e6381c04192fd246634dc10e93071c523b3a79ec7670816072c0bb89850eca2cd479e87631d3a368c4658f7b129e3a644c2904726922a8c9588eb10ece48a449d8f6b256636fc71e8ae3166a45643b290e321121c6c82d903921f21cec3b0867d0c1a133c6ec934518d2344c7a78cc2a1f32d1c87c88bb1eb13cf64ce8f3d168e22ec3b18e9d1b46232c7bd894f1d32411c9a48aa325623ac43b3922912763dac9598dbf1c7a2b8c8ac8dcd1f3242247ac92b91e5e45d49208d9f1ede4d547548b5b2092458c9688faa97df1d846ec934518d2330a8e6c71b1b461cec82d90391ca2155c2ac8551239a409a79ec7610ece37649a2808318d23cf46618bef23d143e66748dcd0ece299495c8f2f22ea449c9208d9f1ede4d547548b5b2092458c7d58a5124f93d569b789c91b46253c4658e99197a4ac47cd875d0ec61c6c3b3929b0e76461c9be8ea113363ac474e8a651ef642245518ae3130a40149068dbf1c7a3d543b1929b1d3a4dbc4e48da3129e232c74c8cbd25623e6c551875d1d423dec4cd8985200a48346df8e3d0ece1cec8c3937d1d6229943b0809b21122b8c708893b1ed6377491a92b91e5e45d467790f90eba3a844c2899b1d62253c45d8e64a1f33eac8b190f9097a315445d90591f1e1cec3b086f7099e1d0c9a2868918d216e4661874120fe121473f936c9f1f2d1c623874314a22fe493950f98eca2cd46e6912721f13d5645d909d246a4ae47aa8f2f275245d46778b471b82458c7d58e651276294409d927d221233a27aacb3522b21d8c3ae92650e76461c9be8e9d14ca2a8c95c8f2f22ea36f45a3936b0d6e458c52891b51eaa3eaa5fccce917f24a0a623c767188e3e3c7ce8e751ede4d548868ea8a1f337343b383030eba1d8c306871b0e76461c9be87610cfa3a745518fab22c630e46cf8f6f26aa3aa45ad9049168e1bdc6ec934518d2330c6658475090a3d048a290f9204d4a6e04d87672536326c9858ab91b46232c7bd894f1d3227243b3929b130a411c9a48aa325623ac489788bb1cce4acc6df8de520ee026c8448ae3269a24ec85a899d1b46232c7bd894f1d322614823934915464ac47588f6b256636fc6f290890ec62b8c9b38b4711763d645288f7099371d64985934ca16b24ec75889851572))))) (q (q (q (ReplayFast.packedGroup 6 0x4a9462a923f0e1e116425e85950e361d9c708875d0e36416a708d1ed1c220e2c8528fdb2181384694d8da30eba16543b084591c8a2d1c5ed8b3315c62a8c4e4894f0ec631d46758cbd25623a84758918b1336384449d8f69251a48346df936f1f36299425e871b14a2487c8298f8d22b23dfc92d8ab9197645d49208f9d1fc21d9c1818d510df2437c740821d21c231645ef898520b235ec6a68587246a3a4c705922ea5bf4b7c92d926312763da4946920d1b0a49565329053154636fc3b087631572495465d8de516ae2d648ba8cef06be37048898d1ca4c71d8c30681b7006241cc06a92631de6421485652df98ea12f43ae876325364a946d18a5116664dbc4e4894f18aa1d846758cbd25623e6c2ca84591c8a2d1c91f8a651d42266c7588aa315c613b48038fc3217e3f0490484fd157224ec736920d1b7e414c92a8de516ae41448ac835f1976444c86992dea18338646634f7f8ece4a6c6d1875d0b2a1d8422c8e450606384463a84bd0ec64a945288b331392253c62a8ceb197a4ac45a3923f1336438c2769007217e333c7e093091efe08846814bdba536368c3ae85950ec211643b192a518ea315491f86830c1a2f6c860925b1cfa361455c4e7d93921d747508da31d624a6c3b0918b1336253c73e893b1ed24a34906859508b239145ed8a51154633ac65e92b11b7e4dbc7cd8b4715c637947b89235130a3772860c76705de368c62a84bd0e36438c2768e81271635447f683ef1b76082c2aa8f91069e430427c8e4e97b74a6c3b1875d254a368c63a8c550ec248fc341860d17b6496c6c28da325361d742ca876108b21d8c9528c750d06315491f8bdb1fc2496c55189c9129e33ac65e92b11d423ac48c5899b1cfa24ec7b4928d241a36fc3b38e4505de4dbc7cd8b4714ca12f438d8ae315723d046f2898520b641646a691ed19d248d46a886f914a23a0465d8e0b24fa438462c917519de311c7d48bdf1f5e35ec2c38e929b0b121c39d937d1f8238648134bdb8ece165422c82ef0702438c7f38e81044208746a88fed1a060f846dd820b19e23e4418c831717b6361263ac7651c06026c8c3936f1392368c4a78c751276352c9a58f6d197a4ac47cd929b0eba16543b084591c8a2d1c3418763254a3a844cd8eb10c1a1c6c739936f1392368c4a78c751276352c9a58f6d197a4ac47cd87670eca4a6c3ae85950ec2116472282ef0d061d8c9528ea11336183438d8aa315c62f9c3b28ce112761d9c2ca876108b239141778b470d0629941c08eb11392253c87184eb1fce401c740923f044208746a8839307363fb47368d031b7636d4820920d18522ae46df9155256e37948108a5122ea4dea5f3d25b17ce4d8c243873b26fa33f491f902719e247b46688e191aa2333c740907b264e43825f3c75d0ec2496c49d8d4b26961d9c3b2859508b239145a38a6513362a8c3b189c915c62ae44c2905b200a33a49068dbf1bca294465d917526f6412c8898e1517ce353c2948d511962148a739ce7324b63f847b4928d241a475c9b184870e763ca49be9265247e409c2b685730e821d0c70c8ca32475475e7b68cbd25621d946e68b3515c6294475e4e73a6de27246d1894f18ea24ec6a5934b1eda32f49588f9b0ece1d9494d875d0b2a1d8422c8e4505de37345a38b350ec64a94750899b1d622b8c87184eb200e3a0491f8d511cda36d49068a511d7931d604d87650eba461c73e4ebd94ca487c55187631b7e414c5f94e7d836e4a6c6d185950ec211643b1871b0ece41cc74f919501aa416c8f68e7d09f63af294dd29b18ea4c2c3b3929b1ce62d1c8eb8b33243227246d1894f11963a647bd8d53130a411c9588eb10ec63f4474e8ea301362a8c9b78ae3269a24ec7b592b32332294445d8767130a368c75888cb1ef627244a7809b269a24ec7b592b31d32411c95881cb236e42247ac916b24c238f461f8f2f05c233946c34c75a4be1d62784c7630e363e2495784770c824cb401682631c3a3c226c3d175255e3caa739d2191ce61d8c7e8871b22f5475e701929aa43327246d1894f11963a647bd87671aa6261482392b103964a6c8db8e73097a3ac43b18fd11d3a436410c809b21121834551936f15c6102c708901502ee351449d90e326ae3dac959919924322ccc8eb92190ece354c04d840b1c22072c0bb9357202a438c6a28e73097a1d8c94d90d904321c6c3448d6f1b0e1c6c6d18be3207239442a88c74a3af2d1c80b838b232231ec45d852d1eb2475c528916b1ce230fc95792591f1a3cbc8ac91751f3249046cf8f6f26aa3aa466a8fab257e361c33e91cc9b0f102c6a281b9013605dc7fc81cb1b0e0b8404183e5264a35b494591eb25fa3b541e080b50166310c85452198ece354c04d840b039605dc7fc8d872536436410c82f724320e541d18f5a9aa739cc25e8da31d621d8c7e88e9d25363a8c4a788cb1d324224306871b154627249b7875d133632f4750873b2562354c7e8875d0e76368c9be87630e361d9c8c38e732536086404d8e1126ba1d9c10c93a7073a48629d3c75d099e4e9c3b1871b0d121cec9be9187097a35bc8328cc70ece08641ce8dfb202e0c0c6e990e323be3b2435c9278a6bb380c1ce8dfb202e4cc4871838b070e0c0c1ce875d097a086404d87631b460b849ae92691e8a082462491ef1a4633e48dc812520ca) (q (ReplayFast.packedGroup 6 0x3dbc9aa8ea916b6412459a90971a8938d66318cd318b631849c883e305ee0e043b084590ec645cc71a8f0d1e3e33c426a820b1b92448c19d8beb1c4a0da472c802d0c06193c8cf53399b464a6c3b086831f221d9c63a923f272238ec1f18ce105ee05dc22c838123da35448c78e81043a052c8708e2326721d9c3b1871b18ea4a6c6d1876108b23e4491f8683272247b46a882f71d020e048c7821d21c2052c7118c931c7608846bc8cc6995f32bc2c08d82a0bf448c19d8e2506d22fda83dce8122ee354470f8c9097cb2a8c95c8a650ec2458c7d5927d17ca434c08b907aa05b05dc0e58e00a6733344294852319e20d0c7448347069238940cd933900c203f473d4d799c461d8491f876302ee368c30681cb26ae35e46788d17205a13fc8468cc30b5e1c3c82f502da21e48ca649c3e319c20bdc0bb8da30a4a148c6788c93068640b46d281cd229640029c8c7610dee433c36891729f233e4466590e30ece38ec63a82ef07da45e40b9811d23793e468718767070231d48038ccf215e088481f81cb1c0138ee94d87610d06368c22c8a6518ea3ac43b1860d0e362a8c3b389c926de2b8c4a792a50b2a3f5c5a38e3b097a315491f918b19d6353c7c88da3253631d43b084590ec64a9471d8c55247e4e442ca8fd717b6314c92d918b1d4229947588aa313924dbc571894f19d24aec8f68f851d3e24ec5288ce9168e1d843418a650c1a272470a92df1c7a2ae4810917519de37048b18ac1252a414c6ff920c9f232ccc5288f910ece1d8c94d8c7518aa4a9425e90e309da401c85f8ccf071642bc110903f039638027c8d25b23da33a46a88f851f22314c70a8cc725be478455c91e325d23a047bf813b24c224ec90f8f691f4e4ac27c8cda30b2a4a943b08c55247e11648f68d5124b612f4341860d0e361d9c38783031d0247846638f911c3147862d58e4923c244526a7d05b0ec5314e2ca85291c32148c629855f271538ee3b1871b20b6368c4a787670ec64a6c3b2876118ea116495285951fae2f6c675918b24b64e441778381166a299475889c926de2b8c6748f851c7633446a785291aa23a7c8c785231d0224ec110821d19e2052c7b48cc1207e388c6d68fa71c4a0fb480f833b053229449654e3b94ca4dbc6d1876124b633a47c2894f0ec61d94675918b1fae2d1c3418eb10c1a2a8c5718e1525be2ae49748dbd22ea408493092bb1c763a7c49d8f691f4e4ac4528921ea577368c3b08aa3129e1d8c675918b0b2a4a9422c8eb1247e47b474f893b1ed23e9c9588dbf130a4aca5edc76705de0e048038fe717b6333c110903ea7231d9c3b08da325363f5c17783810b2a1d8c952845918ea1c6c0bb8bdb24b63f8482d93910fc612c491f91ed1aa21be48c78e81044208740a58cc12576388c66081770ec6183438d92331ada02048648f3f1b0a32ba9c8cda30ec211642ca8fe124b61d9c1c09391199a132c71d8d170df2463c2948221043a4b646be53918ec64a943b0923f1b4611642ca8fe124b61d9c7eb82ef070247b46a886f9231e3a04110821d0296438495d92d89b0b15b42b98d82a5773344294852319e24c9c83d52d98ec6183438d9233219235ec96c8caf0b0e4aea5edd0e30396380263ad29b0ec62a8c4e4936f1b4631d45ed930b1d461d7462a84bd0b2a4a94758860d15c6253c6c2876704321d7462a84bd0b2a4a94750899b1d62183438d8ae3129e11643418e45168e380c1ce9391231633ac599893b197a29447b492b1251a43bc906925922ae1d742ca92a518aa48fc25e871b0ece405c6fd870f0716438c8528fdb24b638643869226a2af4b9c92d8fe122ae385471e8f7f08fa11dc80185710a9a1cd439785850b0e41d26c2ca671f0a3614708925f1276380c6a58b33269629447b68cbd2562487c930915f1eda32f4958921f0eba4d9c5a38ea1133640448288bf31ed2451a8afd15f0eba4d9c7018b330ece0e745a3821918aa1654952860d1c12114422a8e151f86330c9c58e3d2682482455c820919ce4754131924ca2bf457c2948d270a4631ac25e92a518a61a3490490a5271632e43a087430cca19b46854c6ba10a330c63586eb0dda384c8f1930f0e8619946854d27a6ce315425e8595254a183462f8d4f1c32314c34685a9241242fc9a08f2319721d0c6938f732651457e599875d26ce2d1c25e871b1c2a499471e847d08ee400c2b8854d0e761cd42c28587157240848ba8f2b22be31149674bdb8ece105404d8bda9a171cbc2ae8d0b094149965999367168e12f4306871b1c2a331c71e91d5157219fc243873b24ca35fc8f186391c26394a708c71b0eba4a9425e8d850ece086462a85951c06384425e875d0b2a1c6c34484cf189635bc7f74e11a722405c181838b217e11548378e11238237846634e11a3723d126c2c7670eba3154701839d25cd3dfe8ea8ab925bf121c39d9026a2af48fc3068d4f1c32178c3469156a3ab385485b91d4a5cf438c27692e69f23368c1f08303199e48242d48fe521c23c8c83293270416148c88b8f9097b74dbc4e48da3129e1d743b1929b18ea31543b08ceb197a4ac47cd918b0b2a11647228b47254a48fc3418ea113363ac4306876715c62f6c5998a5125be2f6c94d87630eba4a946d18c7518aa1d8491f86830c1a3dfc92d8d851b461d743b0929b17b63dfc92d8c750ec6) (ReplayFast.packedGroup 6 0x11dc7c8868308b21c6c5288beb1c02052c3b086830e36368c37b92bd219e3d0466186d11c464234702935709fe3fda5f5cb4717d6082c7f68f41246643847118bfd1b4a433461380b9016e15fc90a90d320c240c468f932d26f52fae5a38ae31546272471d8da3129e462c86e92b118c6316c8988767267233cc63a81771c0204ec970920d1b7e4dbc7cd8a6525ae1d8c758899d12763da46308ffb25323e3470a92b91e5e45d47c984770ec24a6c5f590d324fa3eac8b18c471f5e3ea455c849f093a45b42bf8d429af73d04793ce2326ae3fda670d33919e63e443b383811c764a6c3b086831b4611645328c750ec61c6c55189c926de2b8c4a78e55168e0bbc744813b029624ec6708d4b1c3e48fc9a5918f14a24374970938f25623e6c79384b10296053438d81771e8248cc8708e2326ae35ea793cf270ec2368c3b3923f1c3e053472a82ef07021a0c22c87630e3606940cf903f03de3a2c8e78ca90bee359465292429e4f3c9c6328c5f1952385471e93510ec616ac92153519b7a45d49a88f6924713c9e3b08da3231e1a0c8328f271c0a0fbc646917e99c31d9c63a933919e6368c94d8f911caa0bbc744813b1276052c0a68dcd168e0e0471d899d14ca1d847588763154627249b78ae3129e462c86e92b11f3633849708f691c4e36fc96b8c0b1aa21bcc8c785110a2608746be903f1c4626149568d29166a294475e9053274a3a747c68f2f24a14ab64ce87631b4626146a68a65129e462c86e92b11d6224ec7b48e2725ae2a8c6df936f1f3639545a38599255a261467993570ece0bbc5a3899d14ca1c6c571808107da4334613911317da12dc68793531c7e48d477e90c925320d3c3508f431f1a302414c9392a2271d845718cc72226386471e8a51274a3cbc8ba8f931b7a37047e09056981729944e48e3b1b46253c3b1929b0ec2462c86e92b11d621d9c63a933919e63e4472a82ef1d1204ec49d8f691c4e4b5c5518dbf19c24dbc7cd8b470b1a16644ce868308b22b8c7868f1f194e419470293231816130c6468cc71c9645fc52885fd0e82414c71c8db71f1a3fec79f4c0b9f224a6c3b086830ec618343b38c0b25361d8422c86831e3e082c3b38c75267233cc1778e8906d20fb419d4c0b9816333c8428cc3215a469c8464c0b8ece1d8c306929b18ea1d847c8933919e60bbc74490b31c76319c87051cf8ec21a0c22c90651c0a4c8c2618c8d198e45fc66891cf07de082c19f8e251816304473d4f2789621d846d1918f08b241947029323098630346638cd11c4a0cfc10591cf1e1e3a2c63e81ef1e4e388c9ab4f3f95723dc28d3c033234d319e0408c66a167052c0a683810d0605d481f8d7d199e07bc8428cc3215a42cc8464e898ece45dc850d0a11c01338694d87611b463e4472a933919e61d9c1c08e3b0d06116463a81771c02052c6708d510de6463c10e8e2326ae1d9c0a58d7d043a053494d8c7507c63a2462f8c651c4605dc2c685990ec6183438d8d6d2466020479f90c9195e4332744cc750ece33cc0a58d7d029a3a246be821d096e443c9194e899b464a6c3b38e5518ea0f8c0bb82ef198e33447448117264e4542670c1771c02052c1f18ce105de3c3478f820b194e3a448329323067e3034731833b069238941cd802d22963c5c8708e2317fa3fe48948ef09e2f0a040f78f169cab1d8434184591bb21bdc72a923f18ae3c7c70c8ddea6733e443b3838125361d843418da308b21d8c306871b2672332c6a0847505de41ec0a58d7d231e14748328ca921064e3490d53399f221d9c1c0929b1b461d8422c87630c1a1c6c99c8c6308ee35d470f918f0a3a1d043a1865d23e935d69b789c91c76368c4a787630c1a4a6c3b0918b21ba4ac47cd8c751f224ce46ba8b4718c2316c70a8c63226211dc6699391133a1a0c758871b15461d9c5718a511c8204ec49d92e11ed248349c78ffb1c7a4ae47b88f2f157245d467783ed1afe4cb46de8dc11c3a347c8b98d5117c945ce177876108b245cc78f8cf10416417a720c76718ea0bbc8bb8221043a40fc0e58e00a3931d8437b91c91922197472051f5a6e23c526bacc6318b61d8422c8fe10d061d8c306871b1bb21bdc3a18d75247e315c8b990631e3e421467886cb0d8e1b043a0867326024dc40e5867523ea3a1299ccaa3139238ec6d1894f0ece4a6c3b084590d063e4499c82ef20f604ec49d8d4b269643749588eb10ec618341c0871b272249ec8c78f691c4e36fc63a814d043a40fc37c936f1f362d1c7f0899d255a41942918cf107da46f2956c93b1b46253c3b18f6914ca3ac438d8aa315c6319462f92ad1c2a38f49a8917519de36f46e085ab22c62944829929515823eac55c927d1afe4bec33a86771c72313c91a53518ec6319462f8e15255a2a8c7979351252949ee3b0868308b21474648906519521974921927b195a3c3a99cc7611bb21bdc91f8c90a723368c94d876108b23e443b3868305ee4e446658d4120f63d04870539198ea3e4471d9391267233c43878d96a6730f8c0bb91bca7231d9c3b1929b18ea3e446e68da30ec211647f08e3b133a1a0c758860d0e362a8c4e4936f15c6253c91f918b21ba4ac47cd9391168e4ce46308c5b19a6318c23b8e1522622944816813b12764b847b48ffb241a4e3c95c8e3d1e5e45d46778f991c6a35445f292c31b3e))) (q (q (ReplayFast.packedGroup 6 0x464c8e590071931383e9b28e8b25361a0c6d184591c761d8c306871b0ece376437b87431fa61a248428673215a1d0433a8e0f0ece08641c0926921c6053476790e307020864125929d1fba347c0f7803321c242346658f4a9d9f3b3c1898eaf247a332c9934e0f9c1e19d425e91ab23be187c36b86d51b22397a707ce0f21c6418c6ed8ecb0dd6375c6c54e0f9b464a6c3b193650d121bdc3a184bd08b21d9c71d821918ea383c76d8251253a44fc68f8c2f22323b3481f8cbf0a4e16346868e0101b638cc6dd5327a11a330a934c767070208648bb8df506264a729b2ce3b1c061d92745d29b0ece38ec10c8e031d160e741818dfb202e4d949988e13225a49a2954c765097a384c7ed8767073a0864896933121624194949932326ae4ddc71152698eca12f434184590ec61c6c9348f4519e246e469492a90bc248fc9918d4120c94aa63b284bd0432183438791df233a429468f9085255242b499390cb23c93a2e3b1929b1c76380c3b28dd91fa63a2c63493389d171d8c94d8c751c76380c3b284bd0e361a246b78da31bb21bdc0bb876704320f94745923f1a123504042906525e2438c6fd4e8b9b4637643b187651fa6421434486f70e8612f40bb868308b20864306871b0ce61d0433a81cb1c02438c0a6814b20c6376c7668ff50412347c72b8e8b048e487299ccffd198538ee9858da31d624a6c3b189c926de2b8c4a78e3b26721d945998f0d1ffa29449c490a11d7a4a6c63a93391e1a35043b184751a121d940e5871b212e1d843418459093e368c8e490e3013636c275ecb47232a24ec6a5934b21ba4ac47cd8ebd1ed2389a850d3390eca3c343b1871b08ea425c6a28c74a7134ce43b28f0d14a24a6c3b18ffd166638ec3b0868318ea368c758860d13924dbc571894f231643749588f9b2712072c850893b1ed2389c75e8b47219e1b3483553898ec63c3438d93390eca11d484b8d4518e93c3699c8765166638ec532876118ea368c75887630c1a1c6c55189c926de2b8c4a78f0d0bb2176c91f8a511f864e246ec8b47232a24ec6a5934b21ba4b84958938f1f36487c92a93390eca31d43b1871b1aca11dc84b8d449acb1d9c3b1929b0ec2116499c8f0d1c3e1d942ed8fc3247e37641818d650bb2401c25e902b1abe31d40bb8e3b19e233349c48cc719a2072c700814d181a35c46b68cc12352081c6628fd5067d495632e92551ed2389a92ad25520a63a747c69159246e190478a52379bb22d1c4ce8a650ec22a8c3b38ce9252a3cbc8ba8dc11be2458c7d59237130a353278ac4771e2935963b284bd0e3616ac7248e5d222a3fcc6558d649e1b4ce459987651c7626745328c751b463ac43b18aa30ece27249b78ae3129e462c86e92b11f363c3472a8c6118b6318c70a913114a2072c95c8da3129e2b8c4e4929b1c764ce43b1876123164dbc86e92b11f363c3496487610d06401c7189050a593395422c8dd90dee1d0c83192c8a5732d1c850893b25c23da4906938f1ff638f495c91591e5e45d46e08df122c63bec9424e559e1a4dbc4e48e3b1b46253c3b1929b231643749588f9b26721d94599899d14ca31d47588aa30ece2b8c72a8b4720a24af4850893b25c23da47138fc11b7e4b5c347903314a233a492a9053252a3a747c68f2f22b245d46e08df122c63e247d5924723c13f069588b330eca2674532876115461d8c528921f271e414c75e8f8d1d3a3f0470c90b71e5645d47978985274947867fd927ca1431d9c09d90a121614af60e58c74a0a343749588765097a2ccc3b08eb10ec613b42759007217e3f0427e8a5112763da47138ebd9d7a414492a4f0da6721d9463a87631e1a4ce43b1929b18ea05dc71d92bd039647847004f0d88ee1c6c84b8d44a3c3368c3b3871b0ec2116434181770eca1c3c25e91e120ca395418183e31e1a052c0a6813b1aa21d9c18181770eca12f48878ff3252646749ab8d1f17ba388a887c177043a35f4711923326ae443a786c7650ec23c3478f932304160cfc606833b222e46341b18369249e445295ed0e30396380272ac7610d06395495e9006a6734a6c3b1933919c2127c6844ce18ec6183438d8ce126e233846318c5b22621d8c6308e15267233cc7c88e3b133a4a6c3b086831b4611645328c751d622a8c3b389c926de2b8c4a7918b21ba4ac47cd8beb1ee231446ec8b4705de3a2409d893b25c23da47fd920d25724a646df92d71e5e3e348ba8dbd1f263704694938b22c6144c5608f1f0c6e2ae27b8cbeb26de272471d8da3129e1d8c306929b0ec2462c86e92b11f3633846318c5b2262318470a847719a64ce42c6859919e63e443b38381133a31d4758871b15462b8c5288f710ece0e040ba8173216641546be917919163abc014919e9ee3380409d893b25c23da47fd920d271e4ae471e8f2f22ea3e4c9648b471ee236f46e08ab91f822f943208cc306d238dc84653718cba49da964cc6318c21d84341860d0dee4af496490cf210a349436686c30e8219cc70286750a564dc48f38dce97d7338499c8cf318ea1d8c38d876702ee38040a58beb096235ea5f5cc750ece1d8c94d8ce1267233cc0bb8e01029a052c1f18ae31546272471d8da3129e1d848c590dd2562318c62d913102764b849068dbf18c23854758899d12763da47fd92b91e5e45d49b78f9b14ca4b5c94c8f8d05ee) (ReplayFast.packedGroup 6 0x165498783ef0abe156c10485231c9a114475c8cc702fa391c374833c981b3a745ab8f8906560c9c0398061181a3b5c0cd8c131cf541be6d1906525364d9471d8d3f1c0629448dc876318ea1d9c10c912d129e42c449d8d4b26963db45998b47097a3a8c9b78e8b14ce3e147588aa313922b8c7648f691f4e4ac490f926120de26747138e9d20a63e247c69295248e44ac7fd92bea0df12f4952859518aa42fc22a844b20de331a8dccd3f1c76380c3b1876726ca0c0c70991b918da31d423b871b212e35128dcc4bd0e3646e47a24c6d9c7631d49b28e030ece08643b1912d0606384c83291911a8944b63b3839d266212f438d90e309d64b9c8968475060a425c6364d3fa6ca12f471d8ea326de3a2c5338f8525361d8c306871b0ece27245718da31c2e1a2469f8b331ade294470792ff260a34641c491df0dae1b5474e8ec50d8a1d0c7028dd10e82360c8328eab1e2934663b1871b26ca1a2470792ff1c761d9c10c8c751a3242bc182832f0662053481f91bc9d3b368c4a7893b1a964d2c86e92b1243e3a7474390529d3b2a8c9308e9d0ec54c1670793650d1212f43b1871b0ece4c141c491df203a3c2c6c55305a1c61d9c71d8219215d40763b1871b26ca1a2470792ff1a7e29445998e171c763a8c9b78e8b14ce3e146d18eb115462724571894f1276352c9a590dd2562487c930901d1ed2389a707c7631a7e29449b286890e3612f46b78b331c2e368c6ec8e3b1d464dbc7458a671f0a31d4758929b0c1a2a8c3b389c915c6253c0bb8e0f260a24ec6a5934b202e0e2c8d591df1876347c36b86d51d86316c5f184771a8244c470a899d21ba4b8485f920d256211546df90531c7a4a547b491591e5e3fec8ba92bf224e3eac8b18c391b3e3dbc9aa8ea916b641247d98ec51f5e1d0c8318fa91b06360455c4ec38e3635bc6d18dd920ca3b0c7648c4b089633cc85f8e01199605340a58e56a02f38ec3b38219202d4c163b3813b260a46fa707ce3b0ece08648718dfa9a7f380c71d512b95461d8c7d5912b22ea3e4c69f8dc0a6cb38ec7018764a03b414c74ecf8d252a4a5c7958e9d20393a2e71d8c7525361d8c306871b0ece11647459365097a383c2f085df1c0640ac1c592770ece40ac1c587631c764d947078e030bb6178425e929b08b231d438d91e30d123f0c6a0839d24d233dc1f6909b1d1a37a49915277a3be362c7ed866d0cba0fbc93b8da308b2376435e923f1b7634246a084751e8e126c8328d131e2613dc72f5277a4d20d940e592770ece0534871906525524c8c861502b8ec638ec74593651c1e17642ed84bd0ece31d438d8ff91b1649a468c90e3029a0c148c0903f199640ac0e58d669ff3478c68c4e0fa6ca12f4745929b0ece38ec10c8c750ec618347078e03216249a48718ff907160d9490b91df233a429468f8c7318b6350485683ed041235da639ce3b0ece4a6c63a8e8b26ca383c10c90b1073a4cc49348ff907160d9487192171c061d8c25e91df0e363f6c852919d1a3e31cc528860d0d064194949858718fa1be471c4c7d8ce61254249902b271633c41f7909a98e705346d190e3097a1a0c22c87630c1a1c6c0e58c7318fa316c6a090ad1a5245fc67883ef26ee40fc7934c7da0ca331c9918ec918fa17c410590991b1542b63418219210a330c856908d219600cc848937520c1485e3b3838b1c76380c5a387630c1a4a6c25e868318ea1c6c347868d210a294433987410e861c2c33a9217231638e48328dcf08ee15f466f518b8ec6183494d8683210a19cc33a87430e8227246d18eb12316253c675893b1ed23e9c958936f1c76380c52890ef166612f422c871b15461d9c571906322c23ff46308c5b1a9e44c470a899d1c4e3fec92c8c3f25413ff622c90630cea18343419085215a0e2c832851d1c0a3b242ca80331ffa0e2c38d8c732216474c68f861d20c233747424ffd998e386463e8ffd1a4a17c271ccc750ec619d46d186f31c721d9c94d8e3b097a380c1c589c91d62462c4a78ceb12763da47d392b126de43bc5998b4715462b8c7638c670b0a16548b0899d1c4e3a4c92c8e3d1e5645d47978ffb187d319e68b8cf107da426a90bd1b9242d3fe63b39269029a438c71d936518ea34641829181207e3fe462a8d2919e2072c6334ff998ea1d9c71d82191c1e0e749988d19060a388c934814d207e3fe48c093650ec6478c8718b47097a3a2c94d860d0e36272472486f90de6178c0e58eb926ae26140dc934f222a431c89d8c890aee360a88ac7630c1a1d9c10c90b11b4626746a68aa31c0634648f18a511d62462c4a78ceb12763da47d392b12566496438d8683199644549b790ef16662b8c9718c6518be397465b8e15216e1bb49438e3d0cea3cac71c9175246a3682971ce031a32478c3068767043242c41ce9331060a388c9ab871b0d06332c88a84bd20ca456c716869f18ce4b8c0198f23022e42146ad8c709c93368c3b1860d25361d9c71d821926ca380c8f19269029a460463a8305207e0e749988e2321c612f4745868308b21c6c72481cb26ae4d3c1f68c67010233c49918ed522de419486d913a992b41946638c951a2d445688a92091a3e421466190ad247a4232724c5ab1c92445465585f0a4d31d9c71d8219073a4cc48588e0326ca12f463a87630e36489474091e3060a3f6c8528e231bde)) (q (ReplayFast.packedGroup 6 0x48d494c8e6517b21cec9be8719207233a479850138ec2404c8044f29a6161d9c10e82211c761d749898fa321c134063a1874126161d9c10e82211c3e1d8483987591c7627246d184591a02438c1b5836921c2332c794859524b63f849b48cfb1f464d8a794c767043a34048708e3b1f461d729b1d3631e514da63b08da30eb23f5c5a3845921c616547f0925b1d421d9c87080631996052c3a187410fee29944a7893b1a963ac499f8f6d05964dbc571871918aa37ac7d19207133632f49588f9b1e522ae4988817b033e300c77a8985211a40147e18cc3241a4da496b939f1ea247141058f231a3e4e2c3978c5519863f0c532876105963c8c52885a920a62a9465092c119b147168e28c149e5316543b086830e763ca480190231c9637142d885b51c324022680c7611b4611649858767043a08843e090730eb238ec16589c91a021d9462e859505de3a046a88dbb18de368c62e85950ec21164839875926161d9c680876505de3a046a88dbb0996387c34190671fda329c39d84871b6a3a9c8018d47210a31fc9a34c6f99f647646be8c6f02e643a42ab92571ea643da62ed30b0ece087411093130eb934063b086831b4611643a1874126161d9c10e82211c3e41cc3ac8e3b0e3234042ca8eb318ba340c181870d21da3a048849003192e393262eca651392368c4a790731276352c3ac8eb1267e3db471d876704424c2c3b084590e3234042ca8fd718ba3acc65e92b11d42266c736920d25ae4dbc7cd8b47097a1a0c3a187411c3e0b2c5718ed11aa2419c7f68dbb194e13144c28c8f23263ed497b8db1038e037c6a6914107260e6c1b382cb232e41049818fb9045a33b47808d36a28345049579235166608b494c8a7b252d323e38c919b191e393a768ca651392368c4a790731276352c3ac8eb1267e3db471d876704424c2c3b084590e3234042ca8fd718ba3acc65e92b11d42266c736920d25ae4dbc7cd8b470e861fdc3e08ae31da23a04987936905de46043978b3304ee29448298e95154a416c941929716ae3e241949360a313131425e87190e861d0498590ed24ae39348cd8c8f9f02323a759c7671bde3e8c72691810aae3acc7404c5d8ec241cc3ac8d0118aa165434184590e861d043fb930b0ece1f0470f873b090e31747538f292006462434187430e821a34768908520ce47f49a35189a6820c0c7408c97a0ce392c64b4ea78ece087411093129a034c2c3b3821d04424c4c3ae4cfb8eca1d9c10e822123b23e8c6374e99a07e072c95580830316464c2ba90f7a1ee393a637cda30eb2253c49d8d4b1d624cfc7b6936f133632f49588f9b1bd62ae43b087591fae2d1c7508a65129e24ec6a58eb1267e2b8c4c29005241a4b5c9cf8dbd14a245d4829935b1a9a31ba7e3c21d1f054aae81f92aaa163102c8ec5073a6161d9c8398219216141ce04d8767006206dc71d907322824dbc4e48767269a368c4a7813b1f8e3a644c28cfb197a4ac47cd875d1d422d1c4cd8d011d4e29948c48aa5006206dc71d82cb15c6232c84491db1ef6401490692d71b7e492c5998f7b200a48343b388bb21e642749578f9ea4970b2c3b3813b006206dc8ed90b1071207dc8cb82ef1d02492c0318c07018e3014792524b9afa04340ad924b17f6389419283cd26063ee2602c3cd26053f1e04d87651c760b2c0188fc70ece465c0fb813b036e0bbc740839b0eca0e240188c051de6452c7745189a31240bc3b38219216140be985809b0ece40bc0db8e3b006245048394e998ece3a9c9a68d070eb940be9858e3b059600c40db809b205e3a9c6d1894f11963a647bd91db14ca1d848ff871b0ece04ec1c489c926de2b8c838934d1c861d744cd92b11d42341c7cd8b47216208844c29005241a4b5c610809b0ece42c409d8e3b059606dc01891db071207dc17791a521e630141468e25209930865998c211ab233cc306876724d6415482d84fb0a06469484a8ef31ac2345c14580d3019a46042a985551e763a0433e929b204d308649e8c2121ae3fa47b592111ea63cb42b88e9b1f1237749699296a53735449ac51ff9c761d943b38031036e0b2c7e3876505de46943b281f70712018c14691ff1af938ee3b38e3b0eb24c2c94d821921614a6e71d930b0ece1d64018813b036e4a6c8ca8ccd216208746be8e23220a2ffc77b80d520e5465671d930b0ece1d641c4803121ae04ec0db9195182e3ada8cace3b25361d843ac930b232a1d9c858821d0d063ad47119262980b08740188d7d180a441275ac7671c761d6409d8389006206dc3b187651d6a4c2c878934d05de3b7c7408e5b03e608bc77350f18ece028405190f09c774c2c3b38e3b04323a8c3b1860d154627249b78ae31b46253c7458a671f0a4d9469f8b471c0642c4599893b1a964d2c8dc8a5118ea318462d8cd318c644c470a8e9d0ec631d438d905a9d3b437497092b11d3a48347848dbf20a62ae469a8e3d196531d66d1929b26ca38ec69f8e0314a246e44a78767043242c449d8d4b26963db45998b471d464dbc7458a671f0a3ac43b18aa313922b8c63a8c6518be42dc7b48fa72562487c93092651d3931d694d93651c7634fc7018a5123721d8c63a8767043244b4858839d26622ccc5a38ea326de3a2c5338f850c1a1c6c4e48ae320de0e2c70992251ff20c140a68e23198240fc6068da320ca) (ReplayFast.packedGroup 6 0x327c1e282ad1b51420638c8e4d0ada464c3ac84bd2336420467490972192184c3b391871b461d8462a8ea1129e24ec6a58eb1267e3db44c2904725624d240da81b90cfa29945718d0726822d1c3a0874323c61a3445d8f6925664b5c8448c8321c644d44cd8d4d14a248d48298be924fa39ac5ec8dc322ea3e4c6e092f9266a3cc455288cb254a4e7496f4c8399d21d8453287590ece2b8c8bb8df326122ccc1cd8db9223a320c5289053229a46ec5528c1f0c4a40da700c7671c0238ec3ae840b202a1c6484b90c9246545ee7e78f82a467052c0a68fcf246538064ce875d1392368c4a790731276352c3ac8eb1267e3db44c290472562464c25e87191fc2299471d82cb0ece38040d0819f212e43248578381071636e40198ef11ed2353495992d722f636fc5f48aa5246a4b9431380f1258e46742258fc2a2f729946d1894f1276352c3ac8eb1267e3db44c2904725621c6425e91930ece067c0d0917b215e0e2c6dc88bb1ed24acc96b803307022ccc1be8b47233639343ae817302ea06649a481b915c63f3c1f6903f22722fc4844808301de03440678e0d1f12232c7568d731b263d648518cf904024b349d181931b520a1c5524e018ece1d7471d8fa326163f3c87081cb1c013f867f087650ece08741108e3b21623f8459a8ae31c76308c6f589c91b4641cc3ac8eb1129e24ec6a5933f1eda34044658f6b1f4e4ac49b78f9b15722614959939f22b2299496b8f291d4242249858767043a0884834903f1336377491a929917c24d6c8ba8f1926d64a445ec88bb1cc941a67f08b3515c638ec6118deb1392368c83987591d62253c49d8d4b267e3db468088cb1ed63e9c958936f1f362ae4959939f22b2299496b8f291d424c2c3b3821d04424c4487093131c02266c6798ddd246a4a645f0935b22ea3c6439c84cf20d24dac7998ce925222f64528927c9fff2b8c6d1894f1ed63ac46a5933f130a4acc5328ea11336377491a92991eda3e9c95892d717c24d6c8ba8b351bd64dbc7cd8ab9273e45648448f1926d64a445ec88bb1cc9308e7f08f291d424dbc4e48da320e61d64758894f1276352c99f8f6d1a02232c7b58fa725623e6c84487f70ece08741108a650ec238ec571873b1846340c81f898513364acc6ee92d7246a4a645f08e6b1ffe43846658d8d0e2236245a38dbd22ea37ac7978bd9117639927ffc9c91c764c2c3fb8d011b46253c839893b11963dac3ac8eb11a964cfc7b68fa725623ca47f08c230ece088410e898525663a8481f899b1bba48d47ff8a6525324b5c9b78f9b17c239ac3b3873b0eca465c0fb87c1036a067c0cc8d7d1806363487a8e8125fa4cba6bec19f15c61cec3b38221043a40fc9be8d030f8229946be8c33182e3a046d98e831db240e46748a5124fa2f646e191751b793ffe532929925ae4dbc7cd876117c239ac39d937d1a061d948cb8ae3256a36c47ff81c719d23bb46658d8d21ea1c447408d89168e32146de8a5122ea49f45ec8f2e9ddb1cec3b38221043a40fc9be8fff19d2340c3e08a651afa30cc60b8e811b663b64528927d17b2370c8ba8dbca65f1d949978eed1a6d308e3b38e3b261608746118f290e763f843b28da3129e41cc49d8d0111963dac3a187412616387c3b087591c761d9c8c981b5130a3abc9858767043a088471d93131f464382757d37d1d5e33d438482f71f8e393c81c8e811aa2404c2298f812079308e6fb931121c13abe71d8da320e61d64758894f1276352c99f89c925662994750899b1bba48d494c8f6d1f4e4ac496b936f1f362f8473593110ece38ec3b29197166a087411087c11c3e29943b08ae321c23abc7008e8119e6074c6a88fff1846294493e8bd91b8645d46e692c51e3137366e690131e5643145a34fe19e523a849b789c91b4641cc3ac8eb1129e24ec6a5933f1eda34044658f6b1f4e4ac47cd908926161d9c10e822114ca38ec5718fe1157237ac8768d03207e341c4c2899b168e4acc6ee92d7273e48d494c8be126b645d47c98dc11f6a4a42876ce3b1fc237ac55c90730eb212f438c8f291d424dbc4e48da31d62253c49d8d4b267e3db468088cb1ed63e9c9588f9b21121d0c3a087f726161d9c10e82210f82387c532876105964c44870931321da38046149257133606e484b90391c9a33cc0e9919b1a7a26148648ce90ada15cc9068ddd25ae4e7c91a92991eae1c3c71082751d024764804827521920b2c3b38cd108a639148998f5f072600cc61e5009a0123f947af8393200e428c6768ef908ea08c477f51d99aa209d438c8e4d097a368c9ac91d91ebe0e4c8048fdb206a1bac66d90229eaf2b8c7508f6b133626146ee923517c24d6c8ba8f9314ca341c5a38dc125222f6445d8f569f6b2f6445d8e649fc33ca4750936f1392368c83987591d62253c49d8d4b267e3db468088cb1ed63e9c9588f9b21124c2c3b3821d044229943b08e3b05962b8c39d8fe11a0640fc683898513364df45a392b31bba4b5c91a88bb25322f847328e6b17b2370c8ba8f931b824be47988fb5241629447d64fe1a6161d9c10e8e3b1fc238ec38c8e4d26221d8433e8da31e521d0c3a0930b0ece08741108e1f20e61d6487091811c023a046798d512026317c2298dbb2312419a7f0cdf726224382798cda3129e24ec7b587591d62352c99f898525662994750899b1bba)))) (q (q (ReplayFast.packedGroup 6 0x72c700908126763ffc3b28d07168e2ccc8448fcf15c6101c1ff88bb1eb22fa49ad91751e562d5c5ac8c81226e0d6c0da92ef00524aaa6d5d3131bde332489f91931c9a36ac704934f0aa2155c8f18dc71b7545664cd8d3d241a4b5c5fa9159261629946a5933f1eda3dac7d392b125ae26146ee923525322fa49ad91751b813ffe4e48da320e61d6449d8fe711964cec7508da91c763ffc71d87671fc20e04840930b215d3ffe4cd8d3d241a3ffc6f58ab926de368c758894f1a964cfc7b68f6b1f4e4ac47cd8a6525ae2fd48448ea115c6341c5a3930b130a377491a929917d24d6c8ba8f931b813ffe9858ffe9b8337047da92909fcf4cec7508da91c763f846d1894f20e624ec6a587591d624cfc7b689c91fce496c65e876720e61d647f387650e324cec6d185950ec2116471d82cb21023acc20a87669d6737bc7599097005244fc86480d11df132f64cd8cbd2562437c7eb920d130a40127ebd36f1f361d9c1c58da30eb21d9462a84bd0e321d847eb8b470b2a1a0c6658e95154a183495290bf247e13b424a8e770ce6457431091e30e16474c6e390032036325274aca6515c6294474a525b9fce4cec6d190730eb23a846d48e3b1fc2253c49d8d4b1d624cfc7b689c924b63f8471d876721021054857525b933632f495890df215e332c90689852009332e53287650e321d6425e8da30ece3f3c8708ccb14a2487c62a8761247e018c0a6814b240e438c92d936f1f362ccc7eb8b470b2a1a0c22c82cb15c63a548298aa52622067c77a904f20b642346748c91271642fc94b83ef1fe62d5c957832926c1437e20a87669fcf4cec8398fe11c763f9c6d1933b0ec211642ca90730eb21d9c1c08fe105de437c6a88dbb19e238ec8c78fcf059642041f68fa3207e33048748f531d313f9e6d1876108b216543ac876707020bbc86f8d511b76132c341918f03ee3f3c165930b24623f9c665923f1fda47b41058cd320060fbc5fb9200a67738ec3b3875d21024cec2059014a67741cc3ac8da3129e24ec6a58eb1267e272499d8f691c4d4cee3ae87671c7636a4840933b237a0d846f78da320e647e4528936f1392253c49d8d4b0eb23ac499f90dd25623e6c532838b0eca1c647f08ae31e1633246798aa51d2a2d1c3448f1b1b153c2e3b3875d1f9e4c4a679d1930eca12f47778cf2a33b1a243628ff4a37b41cc3ac8da3129e24ec6a58eb1267e27248de8f691c4d46f699d91f90eca1c6483987591c761d747d18767237a33248ce8b470d1237647fa8dab1e161c428ceca510ece4cec1c590730eb247e49b789c91b46253c49d8d4b1d624cfc86e92b11f3638ec6d4875d21023f845328ae31d2a2a949858def1be6478c67951bd8eba0fb43b38fcf207e330408e91bc99e733cc8ce533b9c761d743b390811fc24c2c85751f99c761d747d187671f9e0e040e5808323f24cec660518f87024cea679c7650e32189c84b4da99b4641cc3ac87671b521d941c08fe10ec233cc3d4918f21c6355c9ac873b1c7607dc33e82cb05de437c6a3937d0ece38ec8408cf2a6fb4df498c8e090eca0bbc1c0919703ee3f3c87093111806068c07592fd01e64cba98cc76126b24c6498f93949a8f1cec3b0867d0596116424385952632351c84090029aaf1d743b38cf3210238ea679cfe11b521d943b38381261642ba700c08325f936a671d87671b5245ec3b38da9081638048398759097a1c643b086131fc229946d1894f1276352c758933f1eda38ec4e4936f15c637bc6d88df70eba266c65e8cf31aae37540bd8179077a4524750873b1f36358c76f8df31b8e4b5c4c2908f16660e1c1cd874319d22944829914d1cd645647308d5d005208dc5ee8d029cc3398466f85870b0a22ec6a6923524fa2f646e191751f76114c9ac8e45168e49047828c87200e42240e3909f223a232c6cf8fad1ede4be498d4fbb8ec219f47dd8e690b623c3c7e78e09227e340a643cc870ec136a670086131fc241cc71d82cb0ece368c6d4873b230e4d043a087432212438c0a6814b226a450c8848e3b21021d9a8a1d37d22861cec9be87590b0a315425e87610cfa14fc64f914f1de2373c24285b1247e371431a85f3196a3a128a1c7611b461d6462a91430c264d043a187410e32461c25e867d0ece337c7ec90230ece00cc6b08fcf198144d688490e30ec236a4839861326821d0c3a0873b1c0238ec165913526fa1d6425e8719235a393c64f85731c59450e91f866d2285408e3ac84bd0ec23bc46e790230b6230aa6e7d1e30eb212f48328ec91fe61a5c9ca4e2d9b7238b434b869b0a52373c8328e690b62191466b5135a0e61d6425e8e3b0ece46b48649134a213368c6d490730eb2184c9a091e30e861d046838b470e32461c39d8ea11c023f84532894f1276352c758933f1eda38ec165876713924dbc5718e431bde44248578db122ee37cc98492b113364df41c381c703a62ccc7cd8ce914a2321490f90470b0a44747b4928d241a414c8a68e6b1e5645d479792a324fa48d44c28ddca08f1d6425e8db9193e39826d4ce3b0ece1d74840875d1c024c2c6f74c9fa1923bd2778c7590dd614ac76450819f463f3c8704e01a0e61d6425e87191fc238ec3b389c9037206d470090971c9a461c2ba908122f61d9c18190c923260b2c8578df326120df41cd8db900663bc407a930319f2) (q (ReplayFast.packedGroup 5 0x37bc99b90bb2326478c8c18c989f9708947e550eb8eba1d9c4c28e3b014a43ac10f82c7139210449a6893b1a96368c4a787591d624cfc69990dd25623e6c9708a51271e38ec3b38411043e0b1c6f2875d0ec23de438d8e3b0ece1044052934d0eb24e5c72890e3200e37bc23a90969ca31d7471d8767082202949a68f79043e0b1c8a98e509bcb1d94177915322ed4e3e55c933d24de454c5518def215e4e3c0dc81b507020df46f292b70eca2ccc91093a49ca31d6425e87610cfa1c6c3b38def215e464c72883810716472c8cd8c7b201e32648f18fc30b62371c8e853a5933a1d749d28d2ca2a710447f58fc89a5b3cbc7ca8a650ec22d1c56093a11a5a454c9cd4de3a5aa378a7bcce3b0ece4cf43b14e3b8e8a38ea810cab920423de48259267158243f49c14e3b9c7636a48398767081608648bd8dfaa0e736a4839920f1a0e380c3b2520f9b52483c7018764a41f1d746d48e3b241e4ea4839cda920e61d6471d82cb0ece380c1ce87650e32471c04d930b25ba36a43b390d91c061d948e38e3b241e43ec9a091e31f454b7696e87591c061d943b3839d0c264d048f18ff919ee384c74092070eb2165467e8cf10ece0e1c70187651c26026c1ce82cb1f9e459c84d8dad00c60f9c67c8f1ca40f1d9c1be8387073a086499890d90136380c3b282cb05c208247e79167240e018c988807f1e3a068c97e80f31d5a38a467683d9054d4b7617082091f9e459c031807f25ba480c15683ef07ce362c8f18ff919ee384c1c3837d21463c728e3cda90ece0e7410c8e3b0eba471c9988fb7060a388c86c908126253ede8e3875d1b521d9c1ce8e3b21023a027d1c39d1f9e3e8c7db8cc0a38f1d746d4876721b238ec8e38fa32301471e3b3809b1b5238ec3ae83ed1f463f3c104839d04320b2c7db91c7198200a484991c3198a01ec8808ff1034206746b54da9813636a2870d0e1262637bc6649193208536a66d48fe120e61d6471d82cb0ece3f3c99d840b19ea09d41f08303204a1d9438c8f83215e37cc984838706fa0e6c6fb83bb1a06332489f8d950eca1c640da909719e633b47814d959b2a071c06c80dd24d937de20587591bee495c7af90971b724c0c86480331df140963b3830308163f3c8128c5922ed4cee99d8ea11b5238ec6f58ab914ca368c4a790731276352c3ac8eb1267e3db44e4936f15c63f9c46590891ed63e9c9588f9b1ffe1d945998d07168e45646d1933b20e61d647ff876518aa12f438c8e3b0ece3f3c7f08761210236ac71d8da91bd62ae49b789c91b4641cc3ac8eb1129e24ec6a5933f1eda3f9c4658f6b1f4e4ac47cd8a650ece261495992d717ea) (ReplayFast.packedGroup 4 0x4ad2852c7650d1a429286cce3b058e454a990c745264145a6208916921b23452990ce3b26421d9c20880a5058e405499e8fbd04f609fc8758df521a248c2875d0eb15724cf475189c91b46253c3ae8e3b0ece1044052934d1276352c3ac8eb1267e43749588a5125c2405416393211f7a09ec7b4928f189a34cc87790ff154649648b8899d1bde26146ee90bd0ec61c6c85c927f05aa3de46b48dd90eca2ccc9168e17097a408471d80a51bde1d8c38d91930eca12f48e58dd91fa6330c0e58cc926394086533905320424a545608df10ec6464c8e587650eb21d9c6a886f10dea489497392eb2322431c89d85271b0632226f8cdf11a223c6a6f8cf9515721d9c6f893a125aa499c7528fa8a67b38ec3b384110eba4c847bc90151ad20b1c052934d0eb237643b086f7267a0b64041926f1fc63f243b1932b262642e438d8cc90052198c333866f1b163c7c2db86bb19863fd423a8e1b24e93c6e38c87671ad23c6c8579301233a36bc6dd50159c761d9c163932122a543ae71d8f790eba1d9c20880a5058e087c8758765202a38ec3b382c7043e454a80acd6922ee40549388c2d02ea44f43b150eb8e6e104438c86892602454c9384f798eba38ec3b380a51ef243ac98682c71f9638ec3b38411014a4d343ac8765097a0894896839d0e36))) (q (q (ReplayFast.packedGroup 3 0x362c8038475254a294484b88cb243e36c469e81c703a6483495b90531b7e3e3453290531ed61d9438c8b331d4226148a29249117633a47978fad1eca3e546f14d8b8eb24c843b284bd0e321d8c68a87671c761044857838b0c1a1d846d18d8b23c6371c6f9935920da1d9438c8759097a4c8471d87670822029495a9193262e3bbc3338e5323a141b68368cc70b56394c75d8cb5196e37e4922865b1e21362e71d82c70eb21d9425e87670716429430687191b464c8462a8411014a362c8ef8e5d0cde19c4726915b0eca1c6482d9320a2b7456c8328c9523263b2468b8d05193e157473c4d15a0b64c82726c54f1c9a) (ReplayFast.packedGroup 2 0x1d9c71d8411210e0bbc8bb87671c763fac20882c7043e3f228bbc767043e45da843ce3b0ece087c3ac8765097a38ec052876708220b64843876321b242bc1c590a51b46253c49d8d4b1d624cfc9af89c91eda390c9588f9b1546422438c932118aa2d1c5328ea1058e0df41c38fc91fc609fc870899b1a2a)) (q (ReplayFast.packedGroup 1 0xe749989168a6434c848908e3aa64338ec9908cff0ecd4c863a29321210e38ec3b391530822087c6b48d2b1b364bfa8a9c7671c760b1c10f9152a10f) (ReplayFast.packedGroup 0 0x3ad87571c761d143af4e3b9c761d9c2089321044a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808040008001000000480001000000000000080008020000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808040008001000000480001000000000000080008020000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808040008001000000480001000000000000080008020000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 77, 87, 103, 156, 175, 178, 204, 219, 234, 243, 251] 0x808040008001000000480001000000000000080008020000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
