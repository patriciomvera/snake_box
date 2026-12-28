import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21b43584d) (leaf 0x125643484))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba56d236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16625c49883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf25dd256)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43b875) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd95ab248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1338b6)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1d439853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xca58d240)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xffdf83ee)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19623445883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x128820)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1368bc)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1bc35867) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc357f23c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12e8ac)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148689288))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdf5b736c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17e2bc4f88f)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x110e1a432)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce38c53867)) (.fork (leaf 0xea1cc32855) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd1d9c336)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04262)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x19e27c4788b) (leaf 0x149862))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xeadce252)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb255d2b8)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x102169) (leaf 0x11de34270)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1da1b43584d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbf57723a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5)) (.fork (leaf 0x117195) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x108153) (leaf 0x12d82a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x145683286))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xdc5b1360)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xde1ac33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x63e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10e615266)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xce595242)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x102dfe3fa)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x11218d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe75c738c)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c6b8c7)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1378be)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc6d8623e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22644b889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfcdf23e2)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13224444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1da394568a5)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc39867) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd5da4246)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c22844f891) (leaf 0x15687c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b414)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14224446889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb6565234)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x121e3c272)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1da1b435865) (leaf 0x13b846))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbd5732e4)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf45e1258)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e434859) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x103145) (leaf 0xdb5af24a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10d613266)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x121812)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x101dfc260)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2444688b) (leaf 0x14785e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe65c5388)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da394668c5)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x117e2826c)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc4d82302)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfbdf025c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da3345686d)) (.fork (leaf 0x18622c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe0dba24c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c4f897)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x111e1c436)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x123896)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844f899) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x107607262)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xecdd2254)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb4561234)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11fe38270)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1da1b42682d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc157b2f4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4c897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf85e925a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x146685286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdd5b3364)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e440879)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10fe18268)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de39c71867)) (.fork (leaf 0xf21d439835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x122894)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1298a2)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11be3026e)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1021c437831) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc8589310)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x12620c09803)) (.fork (leaf 0x1722844c889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfedf63ea)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19226444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe3dc024e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e22442)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xee1cc33837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x20230440841)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10a60d418)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf05d9256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13a844)) (leaf 0x1f637c6d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1ac3284d) (leaf 0x126645274))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbc5712e0)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2644a893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12c8a8)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43b839) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12581a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b5))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10ce12266)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc31853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcb58f240)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d88b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x130830)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63cc5d8b3)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762726c)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac3382f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc3d802fe)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca592))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfb5ef25c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1da3946686d)) (.fork (leaf 0x12622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe05b924c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de33c5788f)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11161b434)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ea1d439865) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd2d9e33a)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12a824)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb355f2bc)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11ee36270)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6b85f)) (.fork (leaf 0xda1942682d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc05792f0)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7)) (.fork (leaf 0x16e2644b893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf75e725a)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x101147) (leaf 0xdcdb2362)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf61cc35863)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x134838)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21d439865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff3fc)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2444788b) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be36c678cb)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394718c5)) (.fork (leaf 0x108a0f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc758730c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644a889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfe5f525e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c678af)) (.fork (leaf 0x19224444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xe35bf24e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x17e2dc578a7)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1722d41c835)) (.fork (leaf 0x14e29451883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12b826)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11b806)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x122e3e272)) (leaf 0x1f63746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0x128649276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11d80a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xf55e3258)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec3983b) (leaf 0x143856))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10de14266)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcd593242)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1025fd3f8)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c678c7)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce39471863)) (.fork (leaf 0xde1ac2782f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11f88e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x610a212422843084)) (.fork (leaf 0x1422644b889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfc5f13e0)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12789e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec4f89b)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11361f26a)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd4da2246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4c821) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x108e0a264)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeddd4254)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb5563234)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x1398c2)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846e8d1)) (.fork (leaf 0xe21bc3584f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11e88c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf95eb25a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x144858))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdedb624c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023fc4087f)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x110619430)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd159b244)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1318b2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb155b2b4)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x138840)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021c434851) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x120890)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x18620c21803)) (.fork (leaf 0x1b22e44c889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xff5f73ec)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4778d1)) (.fork (leaf 0x11e23445883) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x17a2ec568ab)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x115623444)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xda19426845)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ae0e41a)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x12e25449883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf15db256)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb956b236)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124e42274)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12c828)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e43b869) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd9dac248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10c611266)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc31853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcad8e240)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1005f93f0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1288a0)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17e2ec5b8b3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x116e2626c)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x202384688a1)) (.fork (leaf 0xde1ac3384f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc357f2fc)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x72064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xfadee25c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da394668ad)) (.fork (leaf 0x20220430841) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdfdb824c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be33c4f88f)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x11161b268)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xea1cc32835) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd259d338)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xee19c1b827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x154878))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1181f5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xeb5cf252)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb2d5e2ba)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x107169) (leaf 0x11e635270)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbfd782ee)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x85)) (.fork (leaf 0x13e2644b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12d8aa)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x145683504))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xdcdb224a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xee1cc33863)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10e615428)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3a473867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xced96242)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1035ff260)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2444788b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11a62d26e)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xde19c2782f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc758723e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644a889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12f82e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15224444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe2dbe37a)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3945a8a5)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11462126a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c48821) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeedd63aa)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb6d66234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12263d272)) (leaf 0x1f637c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xbdd742e6)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf4de2258)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdbdb024a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10d613424)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x121892)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1025fd260)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3946a8c5)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11862926c)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11f80e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x13225c4a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14624c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12781e)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee35c5b897)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13583a)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce31c53867)) (.fork (leaf 0xea1942a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd45a1246)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844f899) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1328b4)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb4d62234)) (leaf 0x1de2bc558a7)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x139842)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c6785f)) (.fork (leaf 0xe21bc35867) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11e80c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf8dea25a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239454869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685508))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12689c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023f44087d)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x110619268)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1d439865) (leaf 0x140850))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd0d9a244)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe95cb252)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb0d5a2b2)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11c63126e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea39471865)) (.fork (leaf 0x1021c436869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x120810)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x14620c11803)) (.fork (leaf 0x1b22844c889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xff5f725e)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de33c5786f)) (.fork (leaf 0x1922a444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe3dc037e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1622bc568ab)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11562326a)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x142854))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xba15426845)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x112a23)) (.fork (leaf 0x1a22c448889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf0dda256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13a8c4)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbcd722e2)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf3de0258)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021e43a869) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x102145) (leaf 0x12589a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10ce12422)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xcbd9031e)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1308b0)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15a2444688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe65c5250)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ba354668c5)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11762744c)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1de1bc35867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xc4581300)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1da3945686d)) (.fork (leaf 0x14622c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe05b9370)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3545a895)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x111e1c268)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa611421803) (leaf 0x123816)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12a8a4)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11a804)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11f637270)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc0d7a2f2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x87)) (.fork (leaf 0x1ae2644b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf7de825a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x145e84506))) (.fork (.fork (leaf 0x104147) (leaf 0xdd5b324a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c440871)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1348b8)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d439855) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x122814)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10218428821) (leaf 0x103e00260)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x129822)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11b62f26e)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da39471865)) (.fork (leaf 0x1021c437851) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc7d8830e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644a889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfedf625e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de39c6786f)) (.fork (leaf 0x15226444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba13425845) (leaf 0xe35bf37c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de39c578a7)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc39837) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca13422843) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c629c51883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10a60d264)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16228448889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12b8a6)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb7d68236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12363f272)) (leaf 0x1f63746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11d88a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023fc60881)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14c868))) (.fork (.fork (leaf 0x101153) (leaf 0xf5de4258)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdc5b124a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10de14426)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcdd94242)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x102dfe260)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe75c7250)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13783e)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2394718c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc658523e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722644b889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfcdf225c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23bc678af)) (.fork (leaf 0x18628c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe25bd24e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f636c5d89b)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2026a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd55a3246)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10960b264)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee5d5254)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb5d64234)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12163b272)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846c8d1)) (.fork (leaf 0xe21bc3582f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc2d7e23c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12e82c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdf5b724c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3345688d)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x110e1a268)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d439835) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd1d9c244)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xea1941a825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105603262)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e27c4788b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xea5cd252)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb1d5c2b6)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1388c0)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da39462865)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc9d8c240)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12222408809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xffdf825e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4688b1)) (.fork (leaf 0x13623445883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe45c1380)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x17e2ec578ab)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13683c)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14167b284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x133836)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13625c49883) (leaf 0x14b866))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf1ddc256)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125643274)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1c03a80b29eb30c2c1848ebc9eaf0bb41798ec09eab36046c84f059e0a2fda7a9cf0517e93d467828bf29e9f3c145f84f4d9e0a2fba77fceff161d3d2e77f8b0c9e933bfc5854f479dfe2c227a2ceff160d3ba67748b009e873ba457f4f419dd22bf279fcee915f53cf67748af89ddb3bb45714f3b9dda2b8279cceed15bd3cde7768adc9e6b3bb456d4f339dde2a02798ceef14fd3cbe7778a7c9e5b3bbc53d4f2b9df6297a77acef5149d3ca677a8a4c9def3bdc5204eeb9dee28fa780ca311e023bac5114f279e02287a792c9130a1d3c8e48984ce9e4324541494f1f922a0a4278ec91105093c6e14186fd12453c6649288eb0e2221b278bc2a907f53c5630089a50bfd3c4e211842f124a3c462c985fe9e1f18142c285d69e1b15bc2b889349e171bdc43f872a9e133b1c28485029e0f035448d4f0597d63b2c5f64ee78d021a0c34286871d861e743cf89349dc3019c02f4ee382ba1762778c2d31b6e0b6a776cad71d922b62774caf515ee3b962cf85a1123e047c4924ef395ca25745734eff96063b445824ef9955603045564f039e062af45558aad1df23c0c77e8eef157a3bfc5388a8115263c0c55f8a9b15493be65428957150d3bfe5568aab14ce254c5344f039e063bfc7778a831dfa29d477c8a651dea29547798ee51dd23bb47788ee31dc2363c6c689e49dc33b844f94ee39dc62802778cef114153bb67768a189dd33ba45144ee59dca28e2779cef3148d3bfe7778efd1df63bd477b8a9715322a145438a8114e229cc5338a6914c2293c5208eff1dd63b9c5108a23143a28447228a0e9dff28c45158a2d01923bfa781ca9b15513c067808a0d1d8a283a780cee714213bfe2a9891a9ddf29dc7678a789dfb3bec77c8a629df73bec77e8eef1dd63b9c5198a35145a28845118a1d1422390c5074efd9dee290a77dcef514a13be677c8ef71de6291277ccef514a53bde51d8ecd14793bd65248ec714953bce7728eef146d3b967748ee5144d3ba67768ee9142d3bb67788eed14113bc67788ef31b1a362c4f14ef39dc227c2778cee313fd3bbe7728eeb14493b967748ee514293ba67768ee9140d3bb67768eef1b1636244f04eef9dc227ba776cee313f93bae7728ee714253b967748ee514093ba67748eeb1b12361c4ef4eeb9dc227b2774cee313f53b9e7728a031dce3ba46c28d8313b53ba677089e89dcf3b8c4fb4ee59dca3b9c6c38d8513b93b9e77089ea9dcb27e4771c91513e93b8648889e69dbf00244ce800a9dbb00244cd800a9db700244cc800a9db300244cb800a9daf00244c6800a9dab00244bc800a9da700144a280069da300144a180069d9f00144a080069d9b001449f80069d97000449e80029d93000449d80029d8f000449c80029d8b000449b80029d87245c48989309d832454488892e9d7f244c48b892c9d7b244448a892a9d77002c48780089d7324340054eb79216002a75ac8ff00153ace47e800a9d6322fc0054eaf917a002a756c82300153aae410800a9d53207c0054ea7903a002a752c729000d3a8e39380069d431c940034e9f8e46001a74ec721000d3a6e38f80069d331c740034e978e36001a74ac719000d3a4e38b80069d231ba40014e8f8dce000a746c6e300153a2e2d880069d1316bc0034e878b5a001a742c5ab000d3a0e2d480069d03169c0034e7f8b4a001a73ec5a3000d39ee2bb80029cf315d40014e778a7a001a73ac53b000d39ce29c80069ce314dc0034e6f8a6a001a736c533000d39ae29880069cd314bc0034e678a5a001a732c52b000d398e28080029cc313fc0014e5f89fa000a72ec4fb000d396e27c80069cb313dc0034e5789ea001a72ac4f3000d394e27880069ca313bc0034e4f89da001a726c4eb000d392e27480069c93130c0014e478982000a722c4bf0005390e25e80029c83001c25d80049c7f001c25c80049c7b001c25b80049c77001c25a80049c73001c25980049c6f001c25880049c6b000c25780009c67000c25680009c63000c25580009c5f000c25480009c5b000c25380009c57000c25280009c530024251800a9c4f127c0044e25893a0022711c4890011388624380089c3f12140044e1d8906002270dc4810011386621e80089c2f10ec0044e1588720022709c437001138461ab80089c1f0d540044e0d86a60022705c2a50009382615180049c0f0a840024e05853e0012701c29d0009380614d80049bff0a640024dfd84de00026fdc26d000137e613580009bef09a40004df584ce00026f9c265000137c613080089bdf097c0044ded84ba00226f5c25b001137a609780049bcf04b40024de5825600126f1c1290009378609380049bbf04940024ddd824600126edc1210009376607c80009baf03dc0004dd5811e00126e9c08d0009374604580049b9f02240024dcd810e00126e5c0850009372604180049b8f02040024dc580ba00026e1c05b0001370602c80009b7f015c0004dbd80aa00026ddc051000936e602780049b6f01340024db5809600126d9c049000936c601580009b5f00a40004dad804e00026d5c025000136a60028023000d369e0028021000d3696002801f000d368e002801d000d3686002801b000d367e0028019000d367600080170005366e00080150005366600080130005365e000801100053656000800f0005364e000800d0005) (ReplayFast.packedGroup 6 0x3c045438a8515862b045338a69017e154448d4f01950229bc53f8a95154a3be455c4f319e622a3c54d8aa29e672a6c7998aa515763c0c56a4ef3a1be2c72877cb31165e43bc58f8ef3164143be79d8aef1e863d2c77bd0df16353cee79d8ef71dea2aec8778f33154d3bde5688ef5156a2aac5568acf158625645604ef5a1de2a6c55150f19e5e2a2a877cf2f1e622a42797cf2f21de43c477a8ef721da3c02878d0e114b943be8698a6ca1db28ac2738a2ca1d72f7476a8bdea1d3305c7698c18a1cf309439d8c26a123332c40a8cc8a1cb439484889231a56229c69650e5923a34ac20c8d2ca12334ac8288d2c9faf3f5c6aa90911aa53f5e4918fd71aaa427c6a94fd79fae24a2795cd711dba35ca871cd791dbe35ea799cf31152a3ccc8698efd14e13cc679890e321c23caa871d0d314dd438652b891900e6296286fcb1121be2c442df8b12a1bf24745898141124d437660487131815436e0f0891ea1b3248c1ad8fa2a1af247c2ce86d30cf543565ca8215172d434e5338fad14d1434662a8c6718d2316c62e8c4f1312311a867cec3219b3b3c76050cb8b2617f2864c80b101224d2863d09f11861142862c6850d063e22861c793126943063b8877b09b642f4761878b126942f63c490bca17f343c1eb8d10a17b1e3c76150bb92463a8c74d8844a1733b947d6866f03c142de68783cb1a2142d62fd90ad1cba3b0a859c923108e272c42450b1923639ac73a855ca15f42ac34e8fc2a15b17dc73f85faa1571a7c3518f88a1530c1c17e8ec0a14f1b7c2cb85f6a14b106477850a3923e045483150a183d6247a78bc92708463c5a84fc465213b4244491509b889a24a284cc91b0a92425e36b855aa12b247409e840f02c5424e2e9891ca123233c2348928a0f307bc0f881f51d820be483c8932a11f064c0ca8ebca11b10042058932a1171b043628919123a00ec05a5089926609140f781e6a10f1c443e55085924e103c09c83f2a107253c0e9508183e204140ea507f8076247283ec11b03c141ee11d80b6a0f3100417d82daa0ef065402f507587820f0c76050738136027475e507186fa0dec75e506f88061034499506d92421ec44e587b2a0d7246c2af8e670ab541a67ab82d4a0cf1eb449050659086248a7dcc7cb1f721f02831c1f103d141860f081e71bba417e0f98ec0a0bb1b2448c834720b701c405950599a1e220c68850578fda1fc47615055935e1fea746ce8d1d5624d2829c1cf1296074a828c409124d413e49383f9130e0fca826c9230786041c1ca504b972a08145cb504998f61e9c63e50478c52189449a50458c4e18b449a50438e663afa7ebcd531aaa3f5c4698920a0831a443458934a07f1f9c3f08ec2a07b1a5449a503b96962d8281ccb9503ee2e5a81bc5b51f2d40d63e589a90f8940ce06b891aa06316dc35d502f925216047f88922a05b249c1b78423203540ae3da8920a05314847c9502786c63ec27d9c711116a3eca812c92706de109480d50238f9626ac3e4502190e2273c43a501f8b0215e280ec92707e2263c1fa4f13885a3c4a80dc3f1124d406669f8ed91a81405e2c98ec2a02b22cc38489350fbe1f2a809ce651cda159a808c91b049603627dcce6b1f71403e39787faa01b343c688888b111a3b0a805c91b04a60362804c0d91235401e76186f50f6940164098f92a007246c4a880d4a00327144644fc79f8e249a7d6cfad0a4e246a7ffcc7719113ff666a8ed719ad3fd66af8ff49ff7262c2274ff98cfa247a7fbc36308913f3e7e78d689feb3f3c6b34ff390fa21ec49a4ff186ba3f827f7c45112e2111a7f6c87312493fae2b089a10ac53a1648e85d31d0a17427f4c5871d853f9e233819708993f9638287c89fc718dc2bc4fe1925211e47d84fcd91ea3f327efc5b70d9a181c2ff4fdd8ba63f6e303860b12693f6668783c51a213f5e6a9846d1aa93f5645d83f09fa71dec4d287789fa31f8c49a4fcf9ac63b6c6b24fcd8b3a19ca7e5c5971d7d3f2640787c89f8f228c454892306c60fca7e2c5f7137617e27e1c7810f0624d278fcf1f0e2a24927e0ce751d853efe48e85d11376173a7dec70b0ee13eee1c9897f07293ec649481971f613ee67528ec29f6f2e540fe8b969f6b047421281809f671dcc4e987709ef73dec4904fb188c6113a7d7c10f0b1a248a7d6c07f0a52247a78cc36306d23c644944fab889624a27d4c2ab054e3af27d3cec31f121c143bc4fa580ea14344904fa392460e3c1cb8de507823b027bac2af1ee93e8621284270bed3e7e48e84cd0c1217627cec7c11d2e1f1a7cdc11d07613e6648f811303d53e5e2cc85f69f2b1c3c3e04f938f9227443e34f918352247a7c7c69b1f113e363ba89cf0ef13e2e46489289f131e143bf8ec29f0f0dbc7c2c479088d3e0e406881112693e0623e88f9123d3dfe4828f7c9ef31f447bc4f7d90061ff449a4f7b9d3a1ec47bcc7d51d853dde2fd8f6f124a0dbc21383fa9ebf3d747af8f75855a3af27b9c91f08f23dc603e81e09eb7142c7ad89209edf18044db85fa9edb11e423d86789ec70dbc492836306fe248c46e8f629ed7247c49484471b8207827b4c0dd01be3b027b3c9750ca93d9646f88d1089d3d8e37c887f10893d8648f81eb12c6079a74ec9210f5a3a743d84f5f92323d741a38ebd04ea0b4a7aec919068e019c0594f5b9232)) (q (ReplayFast.packedGroup 6 0x35b47aa4fcf9ac23f3a7ebcd511fad484e6a78fd6a267353489952119a9644ca80ccd292031483e6939018a1db349487650919a4643b2793cd211e4d3bae6638eea9e5333147944ffd99863ff48488cce9ffb3ff466d5117989243768738c349e6f301c79b4f3f980a3cfa7a0cc031e8143a65ff8f48a1cf3d3487390e917fa437460650e9a1d2306a873d0e718513c165e68f049ea72f2c7a94f5197923d42875cbc51e9d3d369068f4d21d62f0c88b8bd2a1d743ac5f0520d975a482e5cc92099706481e5b6920596be480e5a48f35966a3cf686f8b229e8b2b1c86950dfa1ca437c7a28f3d15d22b1479a50dfa1be2c52872caaf1e572a2454e4f2d943a3cb2871ca1b1e593d567aa90e31e5635da871d0e31afd3d567aa90e51e5635d2872d0e31af9406680c8d3d21ca34ca80cd0191a8d43b68768d3b21ca34c2876d0191a893c9e7938d3921ca34ba793d0191a853bae775909119a53bae7fe8cde9e533ca48488cd09e533ff466e50e1a1c2424466650e19ffa336279bcf3721c2437460a50e1a1d2308a79bd0e718613cfe79f8f3721ba304a79bd0e918413cfe8738c2e9e833d0479f90dd18213cfe8748c1e9e83439c6164f499e923d0486e8c0e9e8343a460e4f49a1ce30aa782cf051e92445c5ed4f49a1d62fa27a9cf531e92445c5ec4f49a1d62f9a7a8cf511e92445c5eb4f49a1d62f927a7cf4f1e92445c5ea4f49a1d62f8a7a3cf471e923ce45768f409e8f437c58c50d3a1a63d1c79f8f3715d5434e86f8b169e5b3cb486990e11e523bac79390eca40300f448c51ff86ea24941b4882d124547f669a910b1a6d430e65f8cbd218632f41a48cbea187201449050c18d021a14343868321821c1c76184db0eea42f48615015915a40528fdc47908fa421c4925061a0c2247a83bcec700fa41da8fccec9028a045c07d51f79d961cdc38686eaa3eb3b1c2838502a197181486551f39d8e019402f50819d8e024c03e805ea10707c408290832101407e764901ea0c7247c08990629e330d6c78c4f0f9e1e24728f8c91f07560eb40f04f9191d624a447b88f51f22111a785ced31e153e1e7c38928a3df184c0c58ac3158215b488d80eb1231440688089269e13153431c8f08a3db24740b1895b02c9400e80190329f773eec49151eb9d9e02428f4c44f1251479e2238928a3cb114449451e3876224928f0c67b123d477e33b891ea3bb19e448f51db8cea247a8ecced50dc9475e2ec891ca3ab0cbc49051d39d961baa8e8ced91181473e4228922a39b21bc49251cb90ee24928e4c87112493b6e76d8900a38f3b4c39551c590da24928e1c87512493b7676e849aa38302dc48c51bf9d9e14fa8dec7b3124146ee3d78920a3733b2c13851b78f62248276bced7104946d61c78922a3673b2407d51b1865a24828d7c331124146b61998920a3570cd449051a99dae0d628d3ced10b654696763805ea34702c448c51a1817624628cfc0b31231467605a8918a33702e448c51999d8a00b28cbc397124546561c98922a3270e444915191872a248a8c7c3b9124946361db8924a3170ed449251899db210fa8c3c163123946167668052a307057c48e518187f2249a8bfc3f3124d45f61fb8926a2f70fd449351799d9215e28bbc1e5123d45d60f3891ea2e7078c48f51719daa098a8b7c1e9123d45b61fd8926a2d7211c49151699092248a8b3c5d5123945962e7891ca2c7175c48e51618ba224728afc84b124545764208922a2b7034c48d515981a2246a8abc449125145562b0891aa2a73b1c28151518aca246a8a7c55b123545362b1891aa297157448d50f18abe246a76fcedf09413bd61e383cd12653ce679c8ef515962b345618ac115362464072891b15562ac454f90f122632a142a58a869deb3bd4555913112322a6c54f90f1150a026454351498322451e1258224a28b327481f8c9ea287058448e514185620acc75e513f8c563de289ec92712120fe27dacb450c1a2d1a6d9c3671d7936ee6dd8db31f6944ee762873109c61312788c6051e2144e67b790ad0c123b0a89bc7e90fde24d289acdb91d8143b68768a2e9deb3bd455a4fd79fae3562899cfd71aad44c677a8ab6a1c3438452d50d3a1a629aa897c0391b760b5283cc1f303e23b0413d907905b544b60e8895f03a944ae0848de903a544a662d82f518b9449e5ca8689172d4496493840722160d6c1fc5123993a1f5c64f5121972a1a3c5cb511f85a6380c16a511d8dae1364300511b8c36063c76191199da63b0288bcbd10db62f3a88acba3174a2e545cb8b8912ee2e02889cc5b0f0e3172888c673123d443e48c80b312aa02c2886c80510020aa4169510b916e109c4925109823a0eda883c2db12920b5a882c92706e6440e212910187f226141f850ff924609fc235838ea1fb1f4c3e789349f0b3e1449450fb924609ec1e08392a1f3143487bc9190176252405b50f5924609fc230838ea1e7247c0f781e89e0310b409a83fc9ddf06b40d58ebc9dfb14942ad4fef9fde24a277dc59d0bed3c0e7d790529e6324747d7823702c13cce19f87d712413bb64918363080a0e3a774c3b312493bfe76284c49f5f04347d7891c9de7247c2ca86830ced43be8778ef31dfe3ba479d8af31dda3ccc7988f031df63bf47778ad315822b545428a9b1e022a145608a5701462462780ca5f14e6) (q (ReplayFast.packedGroup 6 0xf479653799876313a9bbcb450c462d1a9bacd0f113634426dad1c11b6a467a9b9cb45030a2d1a9a6d34d123d4dc67bc90351f261c2428d8ec2a6df164c8e18e890bfd4db64928ee9130246329b5c7d50a361f1a9b4ccf31a094d1677d859d26894d9e5a2861b168d4d965b58b72a6c7247c2c885ff1d0e3fe29b0c91f0b22478474385fea6bf2e5434b8b96a0af327482b8c9ea6bb39ac73291b69cef39dc73791b6a6b703b47604e81a3ba3a048884e71a05639c48335359a6561f029abc19b033a3af29aac07b23d54d4e3ba89cd0eed4d465a28613168d4d3e4928d011fb248ec6838d17262d4d3628e87c71cee477298ac3bf26294d2e3e58e6b0f814d26118822912654d1e2bd9178a68b393c2ff53378d024cda9a1c4e5123542c685891b6a5ab247c34192d49f4b3e948cf534195862b0499fc0eb01e23b0299ed1791d7d4cee7618f790e0a1f3299cc5bf12394cde3438934a66b3254653533380c24692998ce3b1c6e394485a532f97f23c6c5fd532d884645b2995c28f23714ca638287cb1d421dea993d3211ef21f1a992cf891d864c8e382877aa64326ac28e92fca63f458472a9162a63b33dc98dcd071a2d4c667998ec0a62f490c8488fcf24223d2c7fa8f54a62b0ef449953138d0a3b0a988cee523c54c3e34291bea61b16d42dc8ebea6172dcc5c45309a516249a983c50922a54c162728fb2a60739ac28e91fb123d3f0648d85250f8e3e747e09154a6031a148ee52ff8a161eda97dc91b10324bea97ecf791d861c143e552fb92361494272914ea5f3132477f4e83923e164434191e09d173a2c74191e0a2a345444d490f0a00f24847bd8f790a16401a97bc927027a4bd64938407209d4bce494819f25e3119c8ab52e9a5d2249a977c52122a54bb6493814720354bae26c85fb1cb243c2974c147085a406a973c41d07fe45b2972c91f0b3a149447a9110a13b11bc84e52e39246103c48e858b114e45a294bd297123d4b863609030a5bf442c8bd4f1b9e360a0449052dda21610b43b851f78de647da96dc40f00760b4a96cd17712c245d296bcebf258a3bfa96ac59523c14b4e885917aa5a3442c2118770a59f1be48ae52cda3fe4b0a932cf890d224992965c0f501e624ca84fc8cb1252427c0cb909aa027146480985671cea41b2964c8b51df54b1e48e840f02164b1c09f9142a58f2474207810b04ee4b048a152c58b86170475f52c38b8a45fa960c1391d794afe49189351fe622748b552bd8dda1c0c8e952bb915e182c2fd52b98d9e1b747f952b7a0d643c472d9290a043408449252b584920892959c7710eea3a5485a52b18b7a16ec75f52af89963bfa956c36106be3af2955c6db1f5a453a954c0ff023246ca953c0ff026246ca952c2d512fa0b62852c9210a1223749504ef19de24294453891ca54716ec80f52a192421bec92f529f9d863e24383877aa53b45a474f9064a53720a44158ebea533051c09a891d0d8216fc35d52978a321a1494acff913724772946c82925194a4e75e908f23f14a4643f88811d854a3e48e8183007247b2946c6f123ed4a2e8bf896922d936ce1b28db2a0b7246411b905aa513090c12a8932a50f09d48dc52859252119c0d1909aa5072484233806923a93f9e7f38928a503479c93fc1a924fb069c75e527b923208dc032919ea4f300cc9375277822e46ca93ac37906ee3af2939c91d082a042c8c18965228549c603891d4a4df09fc20a82d2a4db09241178133044949ae48e823701fe450a934c03102924662933c54122a549967e1868b1f11498e38591d2a4c320141a489209d2320144008919081e00ec16a4e8f9d1e3a448e2525f92422004833525d880a249c1ad8f16a4b724648d0894d2339496620282a922f9495e6788d02a1c3339466090e0a4ab3284658525398fe324a928cc7f191d493e62f8c70a49b30dc62550e9986e3142875d0eb21d1492e5cd8baea4932e6c5da5205a4062e12906cb6f17093d365b78b8a9e6b3cd45b050dfa1be2cf27a4cb2516793d3e86f8b36a1bb2c9459b5117a1ce445c63050e7a1ce437462650e7a1ce3d3c7a48f4d1801439e8738c389e9f482c7a7920d178d482e904920b1761482690392091739481e9019207170d480e901920516e1480e79a920316c542264b8845f123e11648444f359e7a3cd45a64f3da1be3cf459c4ee19d8e36647ac8ee0a1bf3d1486f8b26a48f36546c98ec5008a3ea401650cf860e1e343cb82fd219d446e309818b22353f8e2e0882b1d9216642c18fe2a48b1b84288521391f61c027ebc43507c53cae24c8296a1cb125c1f050d3892e0a1a7a1cf431562434c8728ac89e8b3d0c7a28f2b1565483e9078fd6a03340649095243a41e484a920cd0d1a3948fe6858d1ca47b343468d523b9a16346a91ccceb19f948de6758cfaa46b32e47755233993632b2918cc99195948be64d8caaa45b3264655522b98ee322a914cc791911489e62b8c6aa44b3164635522398ae31b2910cc5918d9487e79b8c429e0b2eec782521d977a3c1290dcb93174d48665c88ba69e772e4c5d44f3996d22dea877d0ef16b13cbe8778b569e873d0c7978a8c9e872a245504f559ad63d527a5cd6b1add485e90b8b409def485c59f50efa42e43bc5a14f479e8e2ca290bd2171dee3d2c7a18f391e762bc290bcf47165948567a38b2a9eab) (ReplayFast.packedGroup 6 0x528e62d830518b9528662e830118b54eee62d898918b9495692a93baa93f4ddc9fa549d91ea2492821c7352085526e40b84e50ee94c8e4079322a933246c40b914ea92f039448c5495a3ba26d48ef5493826e04ec75e53fba7f62462a48d31501d203bc83a4dcf839a373c0e9548f923e2dfc893948d97122e7a7a2c91915363d1298ed41126393ede01a818302cd412e8258fb712654d567b49354a0bf07c482f5461a7a25182a45c919007608dc8d1518da3d607cc48f4e01a3c638048c654898b2622d42fc89bf0bf9521e30285910bfd521648f93a11d023f027e6cfcd123d520e2919152a9032e545cb91210d3224d2a3fc30904ea0a9c9cc547d9232025c062925aa8f7053c6c982af006251d2a3cc03105a54366491846b04fa436277ac0e101c63bd47b45115974a44545bf8b889fd73fac48d547784ea0b72a3acebd20e64662a39d37d26be3b0aa38c3d1126544ee2dc913aa8df03fc0b35401972a50045cb5187923a08bc8c3546d85ae25ec16a4db9880a41a283cc40520f136de6db8db9234551ae04980951d7951161e283d9124a3b044459444a8d30d14499512fa23e44bc7605467994e345c65a8d071e525196a088cf6a8c7247409c944aa8c310048469209068a0d3c8d45259885a4962a2fc925084a478aa2ec3d311062492a2dc54f0a9a3afa92fc07128a2497a8add15912aa456aa2ccfad0f81515e40787c0a35f24848d5894d235d515636a9110a89b51344915453924a472c4db91c8a8a301cc48c544b923a103ca25544fa7523b347605079a54a00dc83c544da39e26c48af544b8076450a834c2a920d1512607e81f120a5511e01b93cea88b3b3476154438e1e474aa20c91f22de25448bb543f81fe50f611b81cca8770d1c96d5439820646d2a1bc919006e0d1c8cd5435868e5082843c80f210d50ce01b8ec0a86316dc8b1542f8d821b148c3542d8132152c48d542b988e318c632911318664932a14cea11d85509e2a192eea84b467c6e6919ca70f1b449c35423968a2d1c0c5818f1d81508613f840505a5507e8a18de1230d378e0e68de303a1507613c82daa8371394878520981c2038c49950e19c163b0279ac91d080a248c2c588a722c13d3e45382a922f53fde49484611fed4a16491840521fd4dee494937b06fa4a14838537b9252119c8f491e503423d62942cf5925093d167a18f45274e2aaa98bc2d1130a0b629c0c46723a947f67688ec2a61f4c3c76153dfa7be47f49c053df924647f4684924127be4c5a871d0e3166624649bd8a9b1e9e40ec9d98f34a69f47f49a75235a3fa4c5a907d1fd241d430e8619234a7774eec86190e09e4f47f47934ffda1863ff290ad0e3242943ae99790ea9e834cbc7a04f2da1c63cb49048bb49e7f4cbc79f521fa65e487a77bd0e31ded3d1e8718f46a1bf3cb487190dea42f438c90b50e7a1c64cbc79690e6a40b438c7969204a40f438c7969206a22f3cb4871932f222e31c2a0ccf2d21c63d3a905d0e31e5a482aa0bcf2d21c648245d75415a1c63cb479a4f3da1c63cb479e4f45a1c63cb47a24f43a1c63cb47a15203a1c63cb49018b8a9e733cbc79c5243a3fa490a80cd1fd203143b68fe90eca12347f48485239a77648e291bd3bb246d3ca68618f289dd7430c65d8eeaa8274eec6735411a77633a2a07c11b2365503608e916ea8170d6c49254098b7e247409e8926a80f05340a78ebca80b45f44b5916ca80740e45d154018d4a1a8476153ff924a3b0c94887071fd94ff648e822f027a450a9fdd19b128e47029fcd1bb138e46da9fbc91d23ae26c48495273923a00ec11b9272a7eb316c8678c5ca7e7249c216814920354fc601892a4a7df139445a8770a7db1b6c369891f032e3d829f5cb9504262e5a9f4c2f3006e0b629f3c51d0f894f96948882720414f8e07480e721194f86413929122d14f7e68b8d1920b2340468253dd9a1e4ea468853db9e5a438c79e8fb520754f66207813d27af45fc4c8917aa7ab49843fd53d385aa4f4617782f112654f3e48c919d1296466a9e6c4d3098e3bfa9e5c927081e04d48be53c782164f1a9e4c91900760d1c82d53c7807610540b353c5a3b6270488853c3924a40843888ff3116247129e0c72d0e623afa877c88307aa24929dcc07112314efe37890649e5f438c79793bf16664ef49dc90eea77f3bdc87753bda6e62c7a9ddc92719c247fc67150e395ca3ebc57351fda3fa249a796cf2d2402438a9dccf47242d4ede2a1851f22a54ed609e842307f94abe2a384df255d4ece7da8b20a763108c8f153af923a00bc20393ad8216450a9d5c5910c2617fa9d4c89b11323b0a9d3cac301ca2b0274cce9923854e962a185471d7d4e8e022802f233139167228e43229d4e868aa8e4d229d4c0648f851926013a6e7508e9b23754e7e21283fca73b1c4443c539b914a41427dfc91d1146162c7df5051a0a2248a85dc92309b613847618ebf0b0642ea9ccc28d23714e5e0199198a72b18142c985f89d333a648e250b18ad615a449a537fa6fe42c29c9c927027a101c8bf53918c0a164478a538f8a4a19fa9c6c91d0c0a1614787899f23ad4e2e3028ec2a7131f0499487cb1cd63b0a9c3c6070bf54e167d690daa70714943e053819a12490498b8d171a323f6467f8d04a6ff39b4732914aa6fb2e543498b969e872a6c7a1537ba1c6)))) (q (q (ReplayFast.packedGroup 6 0x485c90d8b8f1e0a2e8c90f8bb7244e3d4c7ff950d245a314ca618c67247631d4a919234a1d7485c87555bba42e3d4a90ed217243956e690b8f04a1cf485c8735117a42e445aadbc92308c20d748cb55b5880a249aad9c3471241490667f8925265e341c9ef924119e648d467790591a2d56c640b92b2ab5f117476e55ad924e0dbc8be55ab823a0eea98ec22b25694076216901ca45330ec62a90d1244231d49148c85245a3254a618ca7247653a498e9234ab53247401d93fcab4f248c08483c323214d965d19115224e4d9270dce1d1c364642ad2c46b0399568ea2e90ef1d8147fe8ff8926a4fb47948f48dc524f9534626e94d0ab433e0423c91ccab3f23d429187c0ab3b164c30785feab37104420290b2ab33249c207813d22fd4d8e48f936313564d82a6cc73929b1565e5a2862b168d565638287d12045564e27286d72159564662d879718b9563e81c8b9eab1b33b46795553924e16dcaa992c2a89f43bca2754ada63e52b48b14e658faa39943e452fba5f61b7c48d558b88be3b72ac4c73909c61dc28e2c925238a275c8e6558790021cbc82a55858c5e1b4c4d792e0ab0713743cb8772ab0333fc1cf8d00aaff1b7c2ce867ea88b343c688888d288955f6493932d12ce40b2abdd1d7133e458aabcc89d22cd55de4009550aaeb4dac97e55738d7e1b1c49a557189ba18242fd556f8ea642d2ab6d26110024b6aab5c6070c163e0aab4ced31d85513ea2e944eaacf247430484c727ed377648f824b22ea377486d4ddf924a4ec42118ddf231d559605680af05a5558e87e8ed6aac33de4a8a851d1f25557e4918eed080a55766f29196aab714848a754ab80d652aaaacd25d19d9555e38491caaaab249c207813d209d4ec69d88924aaa7103c48e54b180f652c2a2fc925023a517aaa8c80f201d553e0fa81ef12655536772945eaa97145c8fa5549923e07c408a9440aa8f18148d35545923208b4aa1c91901ba52e2a34c34d28d1550649284331f3554fe0f9806b2999485e5e09507177d48e691c92172a7a2cea90bd21716a554f65a28b4712de2ccaa22cd0f288a3442a9dc9230b161beca9cd15d13ae4192967c92311ba1a143419291259e3b0aa9bc56d0ae63b0aa85d50b203554d60c98373281d54ce2929484aa63101413b82d2aa5f1c4c14687709f37249423c8f9aaa5b22bc3c98772aa571cd497c52f192523d64978532d86de4cb29d1c13f274554a648c83470076443aa93d46b1dc1549649191cf139245a2813d0271251371e2a085451d7d374e760905f00de37366e68dd31b8e47aaa91cc851a2e32546838ca729d25192a90cb211e9224745a78b5126e62ccc86e551f924220148db551389ca544a95ac191256954768918ca29fa31f6c7e8551b923a18142c39162aa33074c6e78de71ead545e03881ccaa2b3de476187090f95544e36f8efa9e772e541078b96a437486c79d8b95172e2e345c0897716fd5446116819f04493ace8328eb322d540de45a9036a263246c55591311e853cde72d8e5122993d06491860b0c0e171c3028f7d1d862254967528b924e4a2c78b916d22164aca9e9d08d27a54ae648d92b9256d50464918ff3126a235c8e750c3a1865042775ceeb282148de77592369ea33d447a04ef79dee2d4a91cd21716a95046a089238a65f504467c4f3f9e7e4cbc79b8c44aa1f3cfc620550d9e7e30fa794ccb71e513b8e9008ee2aa17442c493550991f211fc48f550784762462a6ace3929a949d66cd9274a6ab369c9aa519b9232037ca35919aa7cb4f9449253e1a7c2248a9b7d36f124954162849426a4b349644935271924211ac9384f35881e3cd2957c5b9255d4f1e11b93c6a74702549d1540b924e22ec45a940b22d94f669ec8926a3ef20a48fb52e3880a4b8aa81c6390a12499a954c131255149a61579268a213249423c91089dc3364c7705471a13a23829ccc2b1273151fe1bb947ea3fb1e34854879723f944ee265913aa16f343c68890b728e151161ed9444a7f34fe44905405a80a249aa80c6330a0a14548a954ff8c6e15fc2dd9178a4bb49744934f25a8a23c9278ecf1b1e3953f678d89130dfd3d2690a8f48a99318cca6454cfa99e247a9e2d3c5123d53ee772859d2142092c48f54f99c2624caa7bd38b27ed53d6494907122ad53ce83891b8a9e31c4449254ef86de2492a76c9271eea53ae202917ea7330dc49cc54e9996a3ca2a73c4e50bed5356a6a8922a9cb14847c954e3882e3b72a70c9190062466aa6fc097123149d693a9398a9bb48048cd54db8da64acaa6cc4e32565535e47787c6a9ab4a442c491cea9a73a6476154d18c1217f2a67c24b1ec153360cf822d03a1532e1b5836d1d7953262849482a98f00ec48c54c5813e028475e542da85a2462a61d0c3246d530682c8924a97f5284a518932a97b3cf4a0a903b26e62ccaa5dc40f27a251b2a54d4a9224624826e3cdc71b920742a5cc91900d643daa5bc7370e7252ba7fecca32827504c6598ffca5b3369c6cf891f20be01ec96c54b591263442822cb45208a2d1aa59d2d9123d374e6e88dd503a137366e68dd303a152c66d38d9f123e092c830538b8c124e2a89fcb45168e4ddc89f54af8c7e18f475f54ad9d123b0aa55cda71b4a367c82f9354a31b3eb4292918ca95332741a18c9ea94f369c6d29341123152967ec900d1249) (ReplayFast.packedGroup 6 0x5bf643e887b12361b5c27290f120d65bee7869290adf30b8c1729106add72e7cb7556f780e20cdab7ac2f92a9d5bce86e903aade306840d18ebcaddf543490b961aaddb119c63d53b78c664edab75cc4f2dd32ecc90b8c3aadcf31ecb0d56bfad7e3442a33cc67245a5924a618c8524763254a3356e5839e256c0e856e3a0762dd2b70d6c72c355b7e36b94e6a49f40ec9064ff5ac662e7c81d93eb284544ce8998ff4abf757ec92756dda49a47f492756db987a313ab16d62d22ed5b6690695f8adaf3244b6acc632c9e3202b69c4d90bf1534e9a294d2ada34a447f656cfacca5b367699472a46b2d145a394231d9e59a2b19cb752c65519ea339234ad97485c5ba8bb32c672dfca478b892c655b266488ffcad8f2ecc90b56c5a0762dd45c451a580c64692a65c92308c6042c20a94cb2369482e90590eaa9a74dbca6956c39246105488b56c1a476519498dd31b24695afe1ec83db1d815af63699390a557343c9558d10ad7718142c39166ad73495467a56b78086025493456b59b8e3afc2708efea6b7039c9ad50af848e3c1ab09c1a72c2542ae85590aea48f00c492356b380624662ac5c239069a562ab58c097045a4522a95c4d52a5550e6491846328715abe7218ebead5b11640e856ab9d7e540e2909502ad534dc49b58e3b2271445e88b8922ad4f11ccb52c45923d15a8e926924ead4318c43198ebead3f38dc7bc851b20095a764728fdaad37246488390f71c123da28add15b12355a6684e963cac2f2e54b0b8b96ad172494384968aad2f01ec76056959dca4282b49c4e5206d5a4608191b2ad1f165c8bc5195a32a248aabac8192ae95a367d687c0a2733c4476184d922715a2e44591ccad131c1c3c68772ad0f1c2481a5685923a18142c291d6a7cf1f549f3568391ca24d2b40c9250b262234ae0567f862a0c8cb1e567d9f0242748f4567b9116471ab3bcb332ced59e67bc87c8a61f56549908f79261d59dea0c9670aceb138c77f5673847e0892931c6f124c559c681d93b32c2159be0f790a0abff248c37c95feacdb184ca44566b89b23b0ab34c6130c363b0aa9ac0ff2a69599e26f8ebeaccb2e54b0a8b96acc7249494891cb20421c1cb30c5951d85597e07f91b29c9b393472c85faacbb3b3c761565b910a222449a56598eee268c3bd565791163b0ab2ac78d1d85594e40787faab1b1c44ac651e59252115423891e4a97b1a1434193370f163b0aac6c81929f3149447a87c0a42348447fa4e0d85a60b5c70694f8a69f10a49e852299252115423991e89e8b115422d8932abb7576c7a2561b98de586c9145241ac3649029efd61b265e4f7c9a7958cac235844aed94bc9e0b31bcb0d8f04aca3586c9ef50e3abb6584487153dbac22576c9ed5235ac3648d2927cc6f249d3cb6aed96111e5948ae637922a9fff31bc7ff50dfabb6437a902d5db2c224812903d5db2c22481aa0cd5db2831482eaed96112415505eaed9611282d5056aed961128293cf6aed8f3c9e87576c7a1503bac2240ea901d6112bb6480a79cd6111e713cbeb088f2f16d22df27e7d61b1f9d3fd6b0d8ff4ac9f31bc639564dac222d9ab25d61116c959266378c74ac8f042c2318398ac8b2064b21c4e10ee159068cb839b23c958fe7bc90229f1f1c448e550afa15e3e3c7e1563d925247944b99156ac7723dc3e05639924a164c44095c0a6271a0c98951178216118c8da50e7ac2231bcaed90e7249e587488b5637a0722dfa955d5a31d9e4ea2851c91f022a247c0f890a3255645dab1ad5d525c158ce5d08b6b241958c6272906b256558be1058932a493492490b562d9dca17dab15c8172b0d569608195a4ac5342741c386fb22bd589e48d88172835382e7058de91d81589628f9602ac4741acad856218df65742b0fc41505a158769dd8c46ac37586c4928d5b11ee3572b0dcd5b2a123572b0ccb8f2229585e3448203123d5856109820f1d81584e0809276ac232d6cb068b5cac1f249c2079308a807247c5c08b8d280558363208199123d46568cb895f2329582e6828ca31ea5582601c9068ac0f1fd48155605a8ca341ab01c7370e723afaaf7ce3f1c764a444458923080a57bab00d20105a551e61a39478abff248c43f915eabeb0d1cafa55fd924609fc77652c1827e4b02afdd24d2bf3492c8754db99d8200dc6dc55f7924609fc2309196abeb00dc16e55f39b66501c8bf55f1a4a24952751c92310fe513274ace951d46514aaf7c46104fe0d8c8cb55ed972a07fc5cb55eb96d640e45b9948cabd3092c09e822f012e124c1124ea59d2e3a94a2955e7924a1c24a298ea520695796aed891b155a4e9c79e55e3882245ea8e9d1d31d7d578608191f8abbf417c85055dd9e8a576e542942d150d3a7e5ba8b892b1d3a4e7498e9f28a5576627288190ef9575ea868c529fef11841b18ff712e64792801d2092005575631b86391d7d574e49384932b954bde493836309264bdaae8c921100240aa957c735255d573e29287ccab9b249c20283632809572e09e95c9881e45eaae3d209259643c2ae2c1472569570e7bc87b90f7e4e82ae0cfed13a2470aadfc58721654b9648f86df25c943ee491827b21f6257c8cb55bd98b642a462e5523a42e2e7c5d951fd98b647f462e4f53a82633ca7a8c2e505c60b5a8d5c101236937468ea8dd12355485e90b8f509e0b)) (q (ReplayFast.packedGroup 6 0x5dfe9108fff245a33fc676961b29865b1cb6095eb29d25c2c6538b45168e4d4464a818b2c9a4fd46335241986640e45908f4724722dac5bb8b8d17465c44a868d4916763cbc90d8f4b123a103c8948f51244a05447ff95dd168a48b486e970b207657ac90696c72bf230ec87490d12e0259346408c951922329c6518f291dd6490465794129ea724942ce978eaf3b241c61989090e76247449393d91756442c68f8991084a103c9618423188e45fc09f979d123e40e45908f4724722dac5bb8b81171a2e8cb88950d1e5e486c7a58c532442065c23c912316662cec2108d49204e4dec8f496a5191a33b463d845f195e3ffc91694c3123200ecaee8e0d21ba5e14b25903b2bd64834b6395f9187643a492690d12c9e59347a9579d920e2eacbce8b211e8e48e47978b6b16ee486c6198f4b16662cec39d891d1a92246454d943b2bba31ec86e964b16e62e3c88a97112a1a314c9108caf13aa565464686d30e6e1ce4a5791232efe20ac73d85f709ca1d4c48d8aad18ba4e9cb3896e8aeff580ca2d91f52efd5e764838caf0da61cdc39c94af224627545908f4724723cbc5b58b77243630cc7a58b3316761cec48e8d49191a5654bce960328b6576c8fa891921ba50ecb258c7b16e62e3c88a97112a1a314c910977faade3174915903b2f165b1c61d977f27bd5e762cb85f722f21374bce57b1a0765dc2bd7ce4d1d853a0e7fc89ab1d055eb6a4796c6af572b0ca9b8ac0af53183c3088934af4f246c29288191c8a5ad2bd2c9cd27cd5e8e1d583a723cd5e864c99156af3f3d0c86e579d8afa1d84b1f579b98ce5932bcccc8d24a13fd6a868d0f1a02586ab8bd7171fea2e7c81d8ed32e115ba69ef978b2dd14f7e6298c672c9248b49ef579788ce01c40e8579588b24822bc9cac325962b02b52c4712d494f7e627964d2e0232549ef57879fc65e1abc8c80f2b0d5e3e49288f50e224712747c92511ea53247478ebeaf1b01048c2578b96d62dcc7a69716af13247411b81c928955e1e946945a9daf325c65350c9a1923b5abc2cb45031a2d1aa0bcb6b240e57e4b1b9416af0706a47b955d190025744bc0c9a723795dfe388959eaefb516ca64577b8faa1f22bbcc18922e15bd6aa782ff2de958be6d3807b20c13dce48f82531ee543565ca8b9721aa58bab81d70316895c1609b9704a1d7343ca278d10a4572d14b348b46adcf3d64b734f3f89b217ea7a0d07312313d4e64a8f529cab172472a8f40aa4f36646cd9526a8f7365c6ca947aa43b487479f55b9ab723cfa90fd21d243d3d2eadc921e9f9f3f3c7a55649ac9248aab14d649190d5936b248c849def3bdcb265239a4725932addcbb92b75592e5a8964aaee35dc448f5461881651827bbc4111eed57ceaf98926ae9f5d3c494570583265c12b5dd6bb12395a9eb538928abd30694af44ff79fee24a29cdd39b2c51572eae58926a65b4cb449354d59c7a535293acd9724e94d566d29354a1b3369c6d190d8ac270db4b095247812a491aae0d5c112493b8e7d78ee2a54718f4415859b25453c863898f20ae6f5cdcb194e0b9baa382a74fce9f2c653d4e6538c8129d23244a328ca31ea5492e92590eaaeef246c40c84e52bb2564cbbad06b1f1142be48d9209215e24cabb9c91f0c7e148c3698fccaee32e04a018e9f2ddf2edc5d995bb2ddd5676366959caedf1364878576d8b365152bb5c06503994be626a92f8aed30194840572795862b04b939340ad5b065c5618ac12e364b2caa796acacb7596c6885455923e1494a2a4e79924a570473c90b2aecf2494440858f2b815d962319156aec7329c6468c94aec301a483b53078a464c1a8d2c07723495d7e7bc91faaebb2494ae091cb11ee42e298ec1332639505ea0b90eaad7f5afc687575b910a3442b73cc8d2dcd5a367c0968ca78b247c47a86d32789372686d8dc922dd5d6628b9306acab5954b9d5757973e4922b9bd7371d3d5bd6b7a905eaeab323464857539f5a3e4ab9dcf7925225cec76157519c8617da90bcec31da6417a796cf2d242d5d3e2308f592c795d3694891caae9743f43e64dd3a106119c6e957498a3a1f32ba3c78509ba1df2ba2ce8923995b0667f8925124633b482c96c0a63748ec98d5743a0763d32ba0c80f2b115cfe402834720d95a7e71e969ea497481481c924aae7b137c2fb573b8e121be48e35739923e23d429286df278b16749e25521aa42592ab27cc652c9d5cdeb948b9eae6b2ab47a1573391264742b98cf89293547be81d91ef168d5bfe5618ac12dfe4d029bfd37f0fee41aab97cf57220d3d4e7a99650ae5b508cb8f572ba52e4b547615729a24e2e028f7cb2123de2472b8fd71f21d540366878d11201a0f6c1ec90ccae4f3b4ca9b5725924a21fc38391caac2704c4b09558fab1e247ab91d32f1a0d5c8662d879118b95c7e927924aae3b316c62e95912ca950ae38693eea777593c9dd942aae372b0c07a8ac0ae3309049ab8224ae2f58cc81c8b9eae2b03b4a4851efa07658448f78b44ae2748249e750f3923e090c87953df994e3204a748c911dd63ff49ef5711976e56eab87c7f726fd568e68795a31a215c3637c87b6a1475524851570b969e592ab84d36728e55076176941cae0f0e941cd9194ae0b03fca075703a2362d1a9dbc509276d5c06631964ea30f00ec8c356ff9da254da8fac51523e9) (q (ReplayFast.packedGroup 6 0x52365b9948d2d8d6076216890902ee406ac0dc4791f0e3dac6fa918c9e03103c780558b8816562ac0cd29b2eb9605e7a48fb52e15605636a8efcafff051cbff58098926025cc045691828a068408c96909c0737fc70182eab027229c8b6580b83e2602a9a3c58f268d60462df901aa31b10b49f9980d20355d6ebad8d0ea7c74f8c8c6580f924638f47208587295a4572c06c1451d79602e0849052b013051c1279510a1930d8c8b64e598c52411c72c8e5d21fa4322bd1ccff2f463402911cc47244e488c62d8c5d2b22314c3c6950d28e6601e5cf95baac2b1a4cab49614b00b07240d98faaaedb247c47a976cb00738e42c49758afe75774bf957a792361b54bd35295a52a247ac00c6cb23c15ffe8399510af871cbc48f862f2f85442e8858926affb246454d95e4aff753a486157f998ce5922bfad417240a5fd2bfbd11318655fd689395f8afe73d24b855187a30e2472bf8c36325e95fbe48e823728955fb61b194eca387247c492859d268a44448f08e6923855fae9af93eb2e0552f63c494bcac4b1b4c48d854909ca429cb129622a98f24644d794c6afd32474203810b27f95f9e71b9056add35ba465356cda6ca5b349b3970aaf3b249c7ba9598ae2f2dac5bf891f2c964c2cb8b56cd97465b34bce57e58a4a1f1abf1cf790c3243f2be2c4dd2f8a43f2745c9272fb2241c4944e998e764f629d6c2372759470e8e18e991d163b0a9a1d34329315e765d1936527d65e72bf0d4731d9a59927fcc5191ff147be48d8aab23dd5f7eb1996eeafbb1f1c4e687c4afb73eb48ad57d9923a53144918363080e445abebd60d0c76479abeac61b0bf15dd648d86d70e5e246c2a4881729361394bba4e83923e1b4c3178e82afa7247c317864d25295f466a4963d08c65b02982c81926095f3e388881927dd5ca692497291e595f36add921caf97139483557c98dae17049628dc72ab55f1e960917eaf8b18642fd57c3902e1b5494b8f89253e136c7c657c199463ca2b11c91b0dae205cb11573d8dae5cf2bdfc5931ef15ef60ec81d6af77543c62957b9848a45c2bdbc3452a9d5ed60d49080ab5f08f4ad74e83923e16443418e82a5ff1f5497f53259f124c9426e9352af673b1c83853df9fc63afaaedc6d30b86137c77d533da58a4cf2bcac45f2f295cb64d58ff8a98b5e44a624ff58272597aa9ac1392a695e16777822f0449522e962948b1d7d531ea83822f1bd5591e0d38f869c2306a47c3548b89c61b4c77d4e15a83e3b02867c54f0a9a516c94d977f8de2510aa62c91d123208dc4848927081e00eca62910b2efe0fa415483ef24d647b4a0f8f7500ca433c0328e15081e562c01d84210346203c82a926129160b446f88e111266241cb5250cf924a3b1c407871120aa1dec930927b05a2443c6e190cf12363e444409646aeff247448c94c5124e55b44079054ac8f591494d91caaeb318bc98986549eab427446591569f1f24944758f8e9f9f3f3c7aa5241924a1674bc754c5924e5314920873b123a103c48c91072df226448ff910b124a1c4439c87372baa2754bc39583124a3f8cb1c96032eb25952a62c90729893d4e2c991cc9bd718bc36986baa98b242448e89270e7656645d58c33298a40e45908f4724723cbc8859085081e45fc09f81972c1e37ac7a98b8124323d2c92089251fc6416467f9123191a4bc463d8d4916662cec68f873913aa580ca81891b155a3d0c86e964b16f22464b7c93a7195e591c8718ced2ee137ae4848927123a1cec842840f22fe04fca628197224632349788c7b2d4e40e46a48b211e8e583c5998b3b2b324b0c5d592411a3e30cc91c8f2f084211e47f091e919da117c0e081c9038632bc6f5891d081e442c369977f2756531c8c14deb970248647a58919007657748c18e0d21ba37acbc2964b207645bc5bc94031d3e0e741d697112d8e3fd2a62c909123a249c39d960f123e1b4c920862f081e4b0c88593632efe3d4ab38c70923895dfe36989d52efa165c7d084dd0ec24c847bc8fc8aefb1cdcbbe9602a483241c920579da8465c2ab12c91b2c4a5262920c92724820fac48e840f1212442c68f979d2efe247c5c09671298a05bc8f6803b123153166198b211e8e48e45b58b77171a40e45d191ff06f60df41b18d49298a2eacb88950d1e5e486c90f8c4718a64884891891d166658e459d95dd21ba32bc81c8d4919da2dacb2595eb2d8e30ec8688c4f2c92323491694c32d8253a46538c952c525c04b278c5b18ba5c7492682fd1d9e5cb2a62c91d298a3d0498e54c5832e247411594c515563d0c6238c3316423d1c91c8f2f16d62ddc90d8b8d20722e8c90f89252246416439d8b332c722cec86e964b2bd656eca868c532bb650ec48c55db98f63234657922119da33fcb0d8fff249248b490694c320765b045a28b4729d2062c65393f52dd35e6c64a5671924e247420796f912315316a629146aeff5e74492892722161674bc75241920e2c847a38909124e247439d960f16662cec91c8f2f16d62ddc90d8c332b322eac7a5840f22fe04fc842979d1a3e442c8918f53123e2e040cb9039171a4bc46468ba318f65c44a869241188e314c4928c7b191a448c6a490590e76103c61989d50e72591c657977eac8f249438890272c8e3e048fd8883238a1f043ea94530b264bf494d883b107a560c72f8e9120cd) (ReplayFast.packedGroup 6 0x48e4797842d1e022c7cc0b93db16f22dd490d8b8f222a5c4490e9699100230cca86983322d9476e8ed91df1386247ac19d129244a24644008c3324c25adcac59123191a32bcc048bab1fde33b449180471a9210b415f82c70802203c68f901b028a60cca358df304ea0bac63d8e27069e3ffc86a922d298660bc0cb8f852c7a11ccaa08cff27a64164119961b221e5b1c0e5978ab05f24647f78ced1a922dfcb1996c718764344b268c95194e53a4a3296c12ca260bc67982332826443c6518c9119025c0487495f9241a2dac0da9834b0670b1c15f8919100230cc9308f8122463234676892330664f3c17580e301c2037406f8e27305e4234ad1892519fe11cc3889633257e1f2ac1ac1cb22ad4afeb6390492c355a667f68aad1e86485491c8f01163e605c5bc8a9b123624649d393db16ea2e3c88a8f2f243660245d59711243a26bc4838fef1f02448c646842d1246604c6578ced008e352478d880f2b0e594c39b8903120a30cc68f901b22da1d8c39c950d028a16fc15f87cb0faa1f4c3e7969928d637cc13a82eb18f60d3cc1b9059257e567cbb8891f19fe065c7c252bf92463afc2c0929b305a4afca8a86bf263d5a664838fef1f023fb448d8919101e26bcb2987630f8210b48b682c705860afc80d81450e725adc023969930664f3c29182eb01c6038448f8e27306960de8918ced124624946809541305e58cc76a96c721fa586ca5ad4b51a1d60d6239908cb0671c4c6f987c11d7a3eb4c18c1a323e55c4e48c82c708025c4ab4ccfed1236246421689233026241c7f78f1b22da0b0c16393cf01c60384b018581305e2494951929b123e5a64832582f88ea11c48464fed9fda2462c16c9230b0e22048b556e198f65b826ffc5251ef21c2447a87cc9cf3558c2df901aaac758340cf86baaa9b1f04a2a87132a9956fe29293a111ea248c9b595beaa6f2a6ca9b4dcd80d63732bffcd1f2036586c09a97ff2d8d56fe94895bf1f8139669e68ebea7c7248c95f88a112464afc46c9064b03b14843e04fed9fda0dbc492958d1fda0dbc1b1899523fe0aa4c0e86db120e10b448f8b812072065c129824915562eac7a1921524723cbc90c95c9163e605c5bc94032e2248745558f43242a48e458f981716f2500cb888d1f120a240c5c0891f1026448c492969f191a248c82c8ced19fe32bc6a48f1b2b0e1c44619950d27c62494491928d120a240c40985490e721d9c3aa8769293243c429096fb2c063964a269767113a2354786973aa7c741549f18a9b18f65dc4b0d93db2d8e2b0caf596fb11ba5132bd9d7b32c053fb6484981d085a05d488057ffabd62c7cc0b56efb02e2ddca0195eb2ddd56ae484916cb03b0aa4c0e836312460dbc492899523fe3c6c216969f10265724ad5981d06de2494ac681a31d8e10b4c0e89952b922c7c7a392391e5e347c482890322460dbc492969f191a37dc1be97ff17560d8c491905919da33fc8ff8caf0a92241c6a48f1b123e2e0481c92191fda1fd440087fd288630cc9588f4b2bba1c44c0b93e316f2500c63d97112a1a586cb6395eb0d8223742c594d51ec651347618ff3279a1b3caea86ba9fdb247c0d18ec7303a2414481881306de2494b4f8363124647fc2a48f1b20aa1c443b387550ed2580cbb3973b1fda5becab186bf0d9e189487891d900fa5da40fb84452965558e43d95631fe53fb648f91cb1fda39e47c08ee51ee139e64918e79289a5d7444e88d51e1a4532ad5d0711d8a0524b5b8f4f22f61c44ad5881312461524a7285212c7e1f049d095c3252237fac15cf951d7d56ae4828903124615249468e589bff161cacd4e5992464ac475f858122d621fc94896fb295a136c35390f09d67248c451981f0e7a16ec2c08eb3216645848b392910d7e39629f1c32706321e9c84d8f81206958fe3e789051206248c36786af1fe6509c3d4944cb047248c216862f11ba162c94c8f4f20c95bee43d887d2df554debd593daab9304d4ae4581d855216dcc0e58258342068c8a0581db03a15242168813304a1b54484916d0a4a562c16182bf12fa0b1c200958d124a54dc7c0847508e21f04389876d05d6453cae39822aa6f5654292842d22da104480d81350daa15244838f1b1fde37d48c681a300ca370c8f49827213a603c9e795370ace1db426d963eb04f541c8cf581baa0e443ac11c0cf279d6096409981d0a92241c78d842d123e065c4848905203645b409a8411304a608c766981b124a5a7c4be892325221c44c138f8126e21f0481a85870a421f4c3e7915d22d64a6c3fd8e471d0a459c3109572b04f10b48b682c705863fbc6fa918d00ca609ac11c91f032e5a9c82f940d124a25f4c1184771f021c443e090351f5a1f5c7cc8ec100d64f8ac0dd81b123d609648f9039170210b480d8135163e3d1c91c8f2f2432065c646916d25d22eacc128c7b1a3e5a9c6a48e051c0e37fc7018d0f2aee30ccac582c312fa0b1c20082731e96463403295ab19fe609c23b979330562aac90480cf30525182c15cced22463d1c91c8caf1e86605c5bc977115364f6ac14c2330179609e8f48fef1b863704a5981b9233d606e08e981ab04b0c9c18c9156b04747a47f79061064e37d46e08f1d061a434c1875821923e11e408e90daa2bb248c3d18f790b0e4572ad5c4792b55503648f84792819607e40090430ff5))))) (q (q (q (ReplayFast.packedGroup 6 0x347c38896f6a4bf247cb1e909d08ce31ecb778c330df6497c16682cf221d5bde8918c8d195e1f2cacf87d7303e30ccb0d8c7b068e119cb7b527592523fbc7c0842d203605149cc9275231a51acc188fad222221ac407968ca7370aa4483890927362464c029699124a4e64a428909085a406c0a28aad1e86241c494957d163e605c93a891f16fe485491c8b79171a4d94797921b25da2eacb88921d231a4fcc8b698353022347c4828903195e579448d946b155a3d0c58f9817124624a4b788f5525e231ec4079836a73724a47c08feeabcb2c7c54d95e4b06f24a4c188fad124a3fbc23a8471191a3524b4687c70e261f4c3eb87cf301e4114619903b28c254347149836b00b5a644929399290a246c484842d20360514a3593a7155a3d0c48389292afa2c7cc0b9275123e2dfc90a923916f22e349b28f2f24364bb45d59711243a46349f9916d1a3e26bc65786a70d562a6c9ed96f1306260148ab91a525e23eb4b638c7b2222543c9cd8e7b101e3b1c6808ced1246448c6468d49195e4d34c0f8d1129f14e6e68089231a924e6c407934ca73733b44919123191a34449cd94f8a69b24a4c188fad22223b949a6968d289e3c7aa7ccc332c355216483892912123fbc7c096991212241c491881305524fcca42892529f25a7c67f842d203604d4c1a98111a9224a44d78905120632bc9ac8eb318665374b0686ab22ae5bb4c21929aaddb10b480d8135163e3d1c91c8f2f124641649768bab19da448c64695ff263e162c5b5958d08ce2ddc48f8b8118f6486c5c690391e962e8cb88950d2bba5ffaa6ec903120a26bc4098909085a0aa480d8135290a2494b4f969926b23acc61992ed30225374484842d0552406c09a8b1f1e8e48e47978923290a249482c8cff25da2eac6769123191a347c4838d49125232bc3608b6b16ee486c7a5958d2dd9537636b86ba9c8f391c82a5843aa36559cb4356ed923e5bbcb76963ca9f324a484e8f552c7a5bc4a7c891e9d67248c40086fb303e41544158eb2a6b33b1c2909359231953e699594f8a90b2464b4c8909120e24a421688130552406c93a891f0a4a3fbc7c087c112464e649f996f1302260d4a42918d1d8e26bc049806523e6610c061863d2c061c2cb5a93d529b9610eb4c93991026241c49489af121210b4c08983525da406c93a918d123e521436a80930d7660c40329507018643dac07c7d312461becc0758339a224aac418931eb01f603cc1958418c12459ac1fc91b2742401436790fc9d1b246c36a852522aa40143e987cf1d1a55cc8eb568d9fde5a34c18583d8fa660cac1dd6f12ec93a2681a93710f9e161c8b1861f1d11521648d8135135e241448189071212247c36a852522aa4e847f78f810f8e52147e087d30d5660e62c391630c423a329f3c8f527cd60d6208916ca7a73eb4c104e878f823a1ca42509f92464a44aff90b3213e161c7c096879ef25a1c761553b91ba54eab77cb81123e3d1c91c86c116d65774b775455923e52bca2a4fe985163b0293ad2751c226032affc923252245a4aff8fe8b05f241c494553b9246228ca9d514ba1e241acb7d4dcda0be373476055e1832657828a6d14d135a452a847cebd211e5782c11d05f01de553ab89c7130f813dc61298f70a31307c48c457dfa6ee565ca8a518983e636e2b37c2432cdd423607480ef1d8146160b58173230960ce3e78f79099a60ca857d4132dae328a819c9332a9e08cc0e85699ad32241c4944f1f8e26462a8efc923289a21f49f14f2b83f24f42869c9af25313c76491981311ba162ca9c54c98a9a5322743c7132a813a2698f91632a2a3a24743862121fa3b6c49a4e038a92380abc0d0071ef25e02701c62f0daa4a62c06c14930195a6615489092d313c0616282cb279d3fb6108820d1d815a66b4c8363085a25f48b656998552448cb4c83191bea33b44918fed1236011c483842d1e02380c78e828921a63cac1878909085a246c0238e03155a3d0c90a92391e5e24649d38a9b21be477c5bc921b30122eacb5b8c8d18f637d46a48f1f1232562c48d8047085a0c340d18dc31b82389c8ad903304b2091c0718f69215e4f4484691889e3f249467f8f1f20b20bac16082bf1a3e5724619916d163e3d2c83893db1b8232bc5ba915b171e445412997dea3130f248c44f0192123fb448d8caf10362ab47a1921524723cbc48c93a71536437c8ef8b79243660245d596b722463234b4c831918f633b449189071a923c6c2168f011fda246c1a89699120e0dbc6fa918d1b860dbc48c958b1e2e463416197130346389a780c92519fe41643889791251a30cc68f8f012b923d2c8ff9071163e3b1c9ed8b752ee22e3c88a902325465c443e7960328b6543482a961b10061e8c48296c7289a3fccbc586cb30453c0668f89192b1632bc1a88f43242a48e479793a71536437c8ef8b79243660245d58df51a9210b47808b1f27b62dd45c791152e2248748c6916d2a1a586c0d18dc305865c4cb6396a72c65389e1b796a49be7247c1299820a55306849545189830e46228efd817277a5c2ab4cc9092d3137de68f9090b00b58ccbc581972ed211e4c029292ad333fb448d96991bee0df41b7892512325adca35907103465da48f9891f1f5a23d440787110f8160ce8239092ad330aa448c8fed123660245d593a71536241c5568f43242a) (ReplayFast.packedGroup 6 0x55dc6195461808e094caa48f7325b260847ab918d1f5a37ec7c982eb0fae0d44a3053e79246385c95186a70d7e24242169811120a240c4078923251a1c44aca93e72b3e408c75f90fd11561674271939ba716180a70bc2a91232242493a8907125210b480d892522da385c9cd890927e649d4216901b028a4bb467689232d32203c73c86d3135623a4483892912122494abe8b1f1e8e48e47978bab302234048918d1f1a9226bc4828903195e1aec31f86650c5e18f432d8b7f16d6607c5cb921916ee30cc7a58b8d17465c44a8691d90c7e18f4c0f8c33163e3d1c91c8f2f24323d2c3178b6b16ee2e345d197112a1a5b9cb638b9f17122dccaee9816adcf18fc31e981f186634044929123195e5b9c6878d1107aa5174a5b905527aa1ff49f490cd1c5147665568f43302e2dcc5c48b9f2d8e5b9ca5a94b720aa4f543fe8f7f27d24aac82393f71ca6476273cd39b1212241c49489252afa2c7c7a392391e5e4fcc93a842d203605149768bab306a604467689231a3e35244d78905120660e49d38e79155a3d0cc0b8b79243655dc6198f4b3066162c31791630d76181cb898b7f171a4d94b88950d290a5b1cb198a9b27b560ce3698ced12124fcc93a8907125210b480d814525da2eac492957d163e3d1c91c8f2f1cf22ab47a1981716f2486c4818905135e6044c1a939b124660e46a48d1f274e55dc6198f4b16d62dcc5c791152e22543435d98332d8e5e2c54d93dab06734048918caf2dce343c6889375112e52dc99390551d9a1ff4c19904724c64fdc26394ae9c2f247c23c91092a8204740cb8e171bf60a2cb5291e9231a117c6e08f6b22ee0954944905f30460bdc01b9184ae2755043359712a90b34048918caf2dce343c68894b5112e3df487e948520a93a16742983c9cf3240c48289af124610b44849811306a241c49489252afa4e6cc1c8047163e3d1c91c8f2f203605149768bab27e645b4680927519da448c68f8d49195e14949b58e030daa1f043e38b6b0d7639e438987d30fae1f3c5bb863f0c7a5a94aa0921b303e2dfc6198b8d1e9638a49cc8b95172e3cec9f5820b1eae51841a882eaa7332e8cb88950d2dce5b1c5cf8b8916e65774c0b4e29a96a4f748238f0d27ee392c2b35839923614949b586d50f8e3e749d091551d861f4cc1c539b921210b48b6892524ea241c494950727363e04714939b121232bc481890712523524891892319da49d436086bf101e2494abe8b1f1e8e48e45b58b7715365774c0b8b73171e4454797921b085a4bb45d59711243a4fcc80d81451a02347c48288e927324e9c76c8909120e24a493a950727364e647c0842d27e6406c0a2916d080205d40b891e31bf64634b78946b1b7a47a487b954d2f293b6655693db2f165b1ca878e871db230cca5a96e69c53247c8849541023a065c70b8dfb051647a48c6845f1b8637046de8f6b22ee0954c1190f6aa9b031c76f4ed99efa43f482a876320454e664d792fa9d0f26bcabb539b9212241c49492752a0e203c492842d22da4e6c484890712522494abe8b1f1e8e48e43608b6b16ee2a6caee981716e62e3c88a8f2f243610b49768bab2e22487435586a70d7e4fcc93a901b028a340467689232246347c6a489af120a240c6578e87274e4e644d7890712521a9c3558e8712122494abe8b1f1e8e48e43608b6b16ee5774c0b8b73171e4454797921b085a4bb45d59711243a1afc80d814527e645b4680927519da248c8918d1f1a9224144818caf0a4a1f043e387130fae43f4aa08ed916fe4444aa68b891dca11c423a918b11263444abb8c3308165184a868e2921aa5b9a9cccaad27b65e2cb63950f2aee30ccb738d0f1a22225c4498f7d21fa5214b29539b923e11e48849541023a065c8f48e170e2637ec145845f0f8246347d68dc31b7a3dac8bb8255304643daa42c7630f95435686a95229d0f246c2928e86a4eb0aa448c9275290a2ab47a1921524723cbc484842d203604d458f981716f2486c9768bab306a6044491939b20b2246c0238ced2246323468f89071a9224a44828903195e5a647f78f81273233fcaf2880f12464e6c951939919fe49d4484842d203604d4c1a981120b25214556891b19da26bc48396992d1a162c46e8f1d0c5e532498f9161259e1bc432a8ebf0f56391ab46c9291fde3e049d3842d203604d40a292ed1756347c6a4968d1e86485491c8b1f302e2de45b58b73171e4454797921b2e224874995959f303e30cca8696f72d8e5e2c54d93daad1b4634a3587112d19579648f94032c7a25ccbb482532e224274233918d243a31ecaf2932b2fbe206c406915b1f5a1f143e9980f208a5ec2befc92320b233b48918c8d0f961f54c0797df2f6330ccbd857dbafb61f129ccc907125224247f78f81085a406c0a2939b290a246cb4c9399231a51acc188fad101e1c443e05275a90a2ab47a1921524723cbc484842d203604d458f981716f2486c9768bab22da248c9cd9059123633b48918c8d1a3e241c6a48929195e5a64a8386c10d4e1aac48c8b6b16e62e3c88a9711243a49d467f925f2d322424483948512364e6c35386ab12321b0493a8cff085a4bb45d58aad1e86485491c901b026a2c7cc0b8b7916d62dcc5c791152e222a6c9d393db2f165b1ca878f2f243648744948fef1f02248c82c8ced1a9226bc951880f1232)) (q (ReplayFast.packedGroup 6 0xdbc49292a32c06241c4948e1706c6248c484842d2efe3d3c44e836f124a23d44828903221a237431790d30d9643f4746880d1f064cdc88a4e8d920a240c36590fd11ea41547c987fd1efe197488a510daefe203c48389291c2e0d8c4918909085a3d3c09a8b1f06f60524b7888a3301a16fc61989b1113a10441b7892506fa347c6a489af120a240cb4c9055221a24649008e8d1cf2563455651159fe63b6abbfc42d1212572448389291c2e0dbc49288f506c6248c8ff89af2efe1fe488a90711d8e56fc360858b11ba42cc83288810de24f9cab055bf935e385c8ff890712520d8c1b78925085a2424ae4977f0ff244548388ec71232248c951904318660decb7895bf163e0df468f8d492d324bb470b890712520dbcac68924a5db2ab473c5839a0ca1bc495853e7a5624c7a73cc92530124e9c0328bab1cf231ec7ac84672a4e0d1c7d683370fae3e4a88ad1152b7d5dfe21689092b92241c4948e1706c6248c1b7892523fe5dfc9f386c10b162374a648f6321664ac498f9838a7cf241c4948e1706c6248c1b7892525464f9c61991ff2efe10b448495c9163e0dec68f8d49135e4bb4a3087f3123256fc9239809274e41c4b788bab1d8e4ac475f97530a4a5a7c9e68f930f4657faba9caad1cf231ec82497532a4d51864d79652b07352b495fc50b2eb14456b5b8918a5db10b448495c9163e3d1c91c8f2f16d62ddc90d89071252385c1b1892306de24949f38c33224641646768cff06fa0dec8ff8d1f1a9226bc65796990292051c1f2980d2de22eac7a592ed24c21fcc48c93e905b6577417698172cca2dcc5c791152e225434adf93a728d64afc7ac8c7b307239e295fc065191a42048f98b7f1f5a2e247c98b9f257d4bb64d79652b073563455655bf92361b54adf53e79002203c82a581f9026607a70bc2a91c2e2424216840522d9385e1548e17123149d623b83511dbd385e407842d121232bc4838903120a385cc1a93f324ea24a480d81451eb24f9cc1c891f170240e409a8b1f1e8e48e4797921918f64bb45d5892320b233b46a489af28c233fc74293a72ee210b44848903120a26bc4838e17306a4fcc93a8929203605147ac93e73072247c09a819730225ffc619980f2cfa5a7c759871130395ffe2168909195e241c6a48c8d1c2e60d49f992751252406c0a28f5918f64f9cc1c946119fe5a7c9768bab123e40e409a8b1f1e8e48e47978b8124323d2caee97feaee32ab47a1981716f2500cb88921d2ee255dc6195771a5da2eac80d8135163e3d1c91c8aad1e86605c5bc8c7b2246323468f977115364f6a742d01b026a2c7c7a3923925da2eacc088c8d195e246c555969f1e86605c5bc94032e224874bff8c3310023acc82a94e50e7a3a12bffd2ed1756406c09a8b1f1e8e48e4c0b8b7928065c445c0891f3022248c82c8ced22465434bff858b1e3a458c37c938aa8c310b448489071c2e49d44949839123e065cb53916d08f204748799461120624142168909306a241c4949839123e065c23c91e9213a385c49189af12365a7c74486db0d9e60847d68f930fa61f3c87e8ff30e2222ac3e0885d2bfe3cdcb104e89920624142168909302260d480d813527e649d44838929028a3d649f39839123e065c23c91e9213a603c61992ed17562c7c7a3923915563d0cc0b8b7928065c44a868e1712365a7c6578b81207244a463d916d19da248c68f8d49135e1aec744891b3022248c78e8f350382540c31b86f12966391475f4e899d12217442b95ff216651349d0902f0de2148475f960327993a266469123163e3d1c91c8f2f24323d2c9128fff245a530c5558f43302e246c5b595eb2d8e30ec868964d192a329ca7494652ca233cca098ca319223204b80871121d240d474495f90fa238e4a9b920cac43411c8e84e459f5a3912c07c923301e5882c1cc80f1c2e4f9c48493f324ea241c494842d203605147ac8c7b026a4bb4c1a9811120624144d7892311ea60e49d38bab2b1a2ab47438903120a26bca418c33163e3d1c91c8f2f1e86605c5bc921b1e9644a447a8ced2246323468f89071a9232bc484862f16d62dcc5c791152e2254349128fff245a530cb6c8b1f1e86605c317978b15364f6ab6cd6c718764344b268c95194e53a4a32965119e6504c6518c9119025c0438890e915361f049ed86630cb25b62743c6d30d7539e67a392391e5e3d0cc0b8b7924363d2c67f892320b233b48918c8d195e2dac5b98b8f222a5c44a86961b2d8e5e2c54d93daadb32dfc5cb96d8a907248c951981f0c7e520c2918f930f52603a9f3c80f085a24249768bab203604d458f8f4724721b045b58b772bba605c5b98b8f222a5c449f3890712523cbc90d921d27e649d40a28f5918f6248c70b905919da448c6468d1f1a9226bc6578e791212241c70b842d24ea24a49f3891f032e5a9c81c916d08f204748799461120e2424494891f08f247a484e8ced195e323489193f324ea10b480d81451eb231ec09a8b1f1e8e48e43608b6b16ee2a6caee981716e62e3c88a8f2f24364bb45d59711243a2e04af596c72a1e347c70b9129244a3ffc91694c322da100420598351a92246c555969f1d0e30cc61d90d12c9a325465394e928ca594467994131946324464097010e2243a4afc920d27b62b0c560971b0ae64a24aff982110ba516273cccff2dde) (q (ReplayFast.packedGroup 6 0x4c6464e5817b02e5482c2ccda31b3e508ac2bcda91b4a508abd3d7a71d7d615601d926ab0a700f48cf5125916a449449255d1aba22482c28c91901ba01849fd50c7924e406c4b3916c9f033e04863584f880a5012c26d38b1edd37466e88920b09758347c088c723cd4096c069024b09322b487e538391ea4e0ac23ced1228959deb3b96f2b08b4e2c78a5843a7423b0ab76d4072035537647587caa6b31cec99555b58e7656d49844f1f8e76583aa0fc91d081e00ec1a390690552507ca1d944f84ea4b028c7c925231e258c8c550759e36475298ccc9f29524c6284bc91b09be151484b5715826a2472900d20105a949c6490827f24e1374613a91d4a35f0e140838381235e37448705491a9225c540739074a9f3056c0ac919e9b97103ca3650f3923e065c879554f832e553c0e94dd59baa372c0f6534da85a4f22c1bd14f01ca159a8c3c91d081e461ac02c91d0b6e546aaefd5df123d497e4838928b063249c0a2837d22015ec6493840506c64c22a79d4f31d79411603397b49de3228c7784e979d2e3a843b957df921245b2b72c06f2dc95bde48f93370c5e4a52828c8a720a14cae493841122fd391e84e88cd2c7949de0c88143020649da967d70b1f6a5482b98c72f2e615bce599891d163e3ed4b79568d883610849045517845a119c0cf9516abcb067c2338de2a1ab1f743f28934a8871bbca215795a2165732aecc8b52bb13e2e494863511da3e2a76cd2612f154e668918c7cb07b249445a91c4a30b248c760827b1f455e2e48c803701be4672b9bd7372f15608eba996c69ed7203c8115485924609dc77657139e3646eac19c07112314026a2c90089f7b203c7de4e29994a504a866d50727720732a78c42529e15b9e491827f2abd3e564098f94a3b324641a38031221d5b668838918adeb07c40f996f505f60c0c7605609881e367c6d09608a90708dca8b577fa2825dfa743c42d05524f2a999c077266554de4918407235746ac491502fab0a247a722d35503f6080449956218d9a1b6487e4f37ab063de2744c42527954cf62cc933c9e3b08dc82f8dcd020a414ab3ec909120e58f2773d5070d8254a448e5599924e124cacc50d1a1a21e64773580f92320d1ca1257ff96e6500c5c79364aee33b942ce90daa483249445a9240a4b724649a4925a9d0b09fc19b5753abba485459d970b16ea480cb9b8f2ca8c3345c746d0911d194bb648e85b727194f9e31c9152a0cb119c484890723d15ca6201917aa40f481cb945633ae2256ec5d596b12c65596eb2d8d0eab7f206428d87cca87b0194a1e5661acc219fa73cc91b155a4e9ca0c508f9b66423a88ac68d24c93a3680c921112123f3abf2c8132fc9508ea118fb512394eb69d6891ca75f247411b93aeac771c44b1d57edafda249a781c92909264bcab1bc91900e208dca9454179536246448d8aad274e505a796d5dd242a2cecb8590dd20765e2c5b592071e5a58dc92453b5881e4ed290bd4072d615b8626693f6b05b4b0420783fcaa7754ec49150d1a66e1e6c773583982120f0c8c951a180ca4682af5d80b1b9950f6085943cb07f040c829555daaba46d29f4c88523a1469675e96f128d64692bacc5852eb1466604a9198addf4c7caff506390263f02751c9230df23a8a8efc19716fd5a667ff922c9c2f10041789106ab17122cac5518d9b3236748c6563fade24bc27e0d3a11f8146361be918caeff4e8c75e4eb3855224647598c332efe247c81c8b81085a2424ae48b1f1e8e48e4797921922463234b1f8253008e241c49481971c2e0dbc49283631246416467f837d06f647fc68f8d49195e5a64ac591df2d6e51ac5d590711e963b1c03e80652f6a549c2228c7b25b2418ca598f5703ea441c2088401213e5bbc9f480df068a60fc06d56efa0c25bbc7698ec32d3e4564805835124115bbe6768b1f2dde3d1c91c8b81123e248caf58b1f2bba605aaf5cb7928065c44a86961b2d8e57ac2c588dd307160fe1a8954e9d672464400842d12125724bbf891f2c7e241c49481971c2e0d8c491836f124a26bc48289032d6e41c4763807d2a4e203c3888eb31cca1f5483651718d82162c8b1509f9246161c44090b2ac7f2464bbf8aab1e86485491c842d1212572458f981716f2500c48f903917023cbc90c8e1723fe241c494836306de2494b1f8c33243e246cb4f8813032e248c1be837b1a3e35244d78905120632bcb4c958b23be2eacb88950d213e104444e8f4f220e603417882ef05e60bd4176905f22e23d5c768973b307e3eb4a598f9908e64a2284fd129244a30cc8918c8d15563d0c58f9817123640e44918cff124a47fc84f90d10d82162c46e95033071434671c891b1c765eac5558f43302e33b45b595eb2d8e30ec8689649245a530cb6094e9194e3254b14970121d257e49068a9b27b5427e6199123191a248c82c8ced23fe427caff982d11ba4fa4af583152dc145c648f819700f252cc23b847312664a24119966f01ce05a48b85839b0724c7a8efc14723bd60b60cb892323fe427caff92910886272c46e90b3305a485c781563f92365a7c4098923135e241448186fb11463accc16963ea3bf41cc1249510ac7f53942908f792c7e4e829f1c92327c623548ef574991ea3de4ba4973aa21b142c32a577f8552241c4948e1706c6248c484842d2efe3d3c1bd980d1d8e) (ReplayFast.packedGroup 6 0x50765998ef72bba485459d92cf16f2500c48d8aab1702247c4928cff2f92248c82c8b331dee3cbcaee921516764b3c5bc921b243e440488588130dae35244948d1f124e33b482795553162107421484110816247458f96f331263a7c8a295bb2a1a50747da8c8d1666542423996a92f2631f4b0d541d9ff647a4490909d1ef25a7ca7290052bfe42e4b9e929aaf93246c40986d72f9e4d0c27287390e6e1484be498631d7d586e924961aa107420c2079609283a3b027c7c4e31dfd52c6a58891ea7cb4f9404b8918a7cb50b497d58439236149436a98429ca339443bd506392361b542929062a93b14944098f9ca7c3204c9c154df9d864c4c28e867eb08745544098e7330853a0648f86d50a4a3a02c65c92731965004111822122021ad4a6f910b123e246c9f086d50a4a1094a4e8e80b197246404b94013172248c11182213196249c880910b27c2109449293e511023e3ac65c919012e62e449198cb319a442c49393e1084a58e2c66d4010446088488058cb9252246404b94010446088449398cb0e261c44492847928be63349f058cb843e088ca008919124e025c48d88130442086cc6595092202442c9f08425124a23d49c258cb9232025c48d94013172248c1118221124e4404409981d3196139436b92d10e6e580c9628e7b1f4163368859100a70b246c272817b270a42629f0c91b0d6e564a73ec82b101e1c44c0e929b2c0659127c7c9d91f1d4f964918925110238f471c88eb104e4f947c78e7d124e61f49f058cb924a164cc1e538f8daa4e3ac64c92908f23fea953c117254d631e3768ebea803249ca00837b06fa41cc48c58c59d7e410ca215277993a0cf464f5401920e24a2c53c2ed314d3d06490807108ce37428afd15f136645aa924d205207249228a8d15112353e660f88f98a1ab435464f58b9b172249c1b283671e814466af69119280162e6c5c891b012e24628cbc9251ea6164cc1e9196b17362e439d8223044250b448c8097013649dcc5c82a9124d49de40b910129da442c35b9623220a2494388938324ee247ab11c4e52c45630e8859180b1831d143a19160a73f10149cf58bf82120e62c5ec0eb00da468ac5dc347007649bac5cc223044253aac5bd50911de47a2a75d4eb124d581e36b85b71e22624c400969f2d0e241c4098f7922725424c4790550dea3fec84e9606b16b118487a827f11060e62c59d10b218d62c615495529deb3bd41e483cf24115ebeac997aeb15f246c36b8549268562b67158e2d30ef580c4078770ad1f5424475928112513fb67f6968f1fda081cc3b568fb0ee08247605339a18e4ce480d50f1a0d643c472d8ec2a61b4c34b4758ab8b1661ba83fc9192a0e1b0483f919eb1536264afc501d85524072c4cd61731315186683923d28c1629e13c82d8b14b26f48b24eaf8ee23abc3bc58a38846442c7d092c531431cdc7de589f92362064c0a4e699ce240ac3f58ec2b0ab615448e5397827e0abc9cb51e1a3c239a4888589d9236152440b906ab13736f48cf50c9924e10148645899a24e500448f8ecd2bda3b02c4bc60909aa17f2c4ac7090fb21f2ac49c4d90c123dba9e0c8190e224d2c3e08f890a424f04aec4f53911a3d4ac48c92722824ba2c47c9292a1223d48f481a5123d623628e87d50f995f0e48f97c30daa4b52c45c9272282406ac44c92511ea1c448e65887832e414a7cac52511ea3e528aac91b0a4a204c36a854922a959769bb965d284544d6a12913525493b761188edcb10b3afc38591d2b107583431d8f84b103247c2cb86d326265cb2c3fd1451d9a4c62c3ec41122164602c3dcf790e0a3daa9b1d50911de3fea7e6c91f1f9a147447a859d26c64d1476192910e1221e28e1c91f11ea470aaf2c0712bc961e67c48fd2ac23103c7ba9610b0ef107c2158932a23f103c01d911eb0eb46eca28919eb0e7246411691c0a4033eb429291769dff1dc43be8eff05ea48028acc2e905ce4562a6bd4132f335e6465257a58a3a1f5447797a529ad5e8649497a1213561c67ba97b0b0df24749589160b0db1b4c818586baa1223d4813891ea7e7249c15993f2b0d3249c212836f2301619e49395c91d662472c32c92706e6406ac31c4e5116a3e5ac30c253008e060293cc2af24f1454e282851322a5617e0d381a92281584609a939eacef5774b3b53dba7b6584448e585d923251acaa158399246569c4be9838aecb5d944945509aa1223dc492551faa3e3c6c16957ab9c7e38f49d397ab12354d7e81c935f123d5d4e75f84df25ad580615496009def3bdc5a292391e8e2c8458f896d168d3c8e48c803d1e455bbeb77891cafa35f444945207a40e3cb299ece2d267945763d0915caf035e044905719844e5c62a0ad4152ea54456492891f022a51046f4936cb0475054c11583bb07624a2c01ce4130055f26be4891aaadf1d44ab74ebb9d764452744ce89124d510e4149442a19b1b04866518da31a249ac1cd8391245385e1548e16acdf59bc48f4e279c4e24a2c0ad8151235616e1b78926ad230de4b4855c9ab92249aad7c34b2b5d38467088928ac8f591c49456a5ad4a24a2a07c379034e503a7fdc9291ff6479aa4ad495123d40068008928a08b0c2c822533381264cca743ce87124d5cb648f972d23c157861b395e0a29b453448d56158d2e5852bb4c1952ed14e8e15993a2a633)))) (q (q (ReplayFast.packedGroup 6 0x4e6e71d8e370da616749cd4e15923a09e42078e14b2771524c695939807a00ec8b053bf924623749df590db21a24a2c9bc52510261f02c9ac9af0d755e6663e92532f3164ce48c803b058a467ac98c91b09be1b5c8a84e519ca21dc2992c72f264946fe28586850faa46fac97c91f0c5e1b5494b592d968a2d1cc2c861b25554eee9dd9700a023246c04b8f6920214c3675f857f26195bb649384932dd964ae233924d92120dbc22952178926485ab27d7012c9e5874926592986723b026f1c0711bc5538e1a6823d29c53b7e1a884311dbd3d067a08920a5d76164acb96cea4e324841a392709ba324847a096f0ab6756cc6e8536f92364dbc9758ec2aa8324941469540b24f246c2a1851f2685649648e822b2129532e4918d9b2995648e49181a32de2532e13b94caae6b5cd4c0b55cf91ea573ac52d8a522cd4a7e7c48f8d116a137494f5801924e04d4c344ebb923e3aecc008fc2aca333b467989092ca1648640b900eacbf0df4b2f591f9b664bd2c8ed571136a5342c8dd04520e164662168eb330623d644905917923a38bc71588a3099661babb0c09f2ec16456a8488eb1ff5644e24a8fcea92f2b0ca4b8ac09f47248c13f840506b655747d18f572be95f4634981f7123d5b0668f89271252065c6a48f872d820d8cbe85911924e0aa4abe590f925224240cb98c906de249ac86c36f3191642e13d8ec0a8c35194a305729883a5ca2c84c929032e092c09e98cb044941f648f847920f963fe49098ff2fb1641e08298869e830d1c7a0590581be640e01a80bcb203139436f98f4b1e71394c7958ff9e36419ac7ed46b017963ee960917ab1f322d44924e0796663ed4c7351b9affe5c42a97d40326ca2e34b588b7e9dd3414478b55bf8faa56fa7d5d09b132a3eaa968c9272eea265474357179f5a3f227c2d27f1f09478e20d8421126540ee7729509238959deb3b920cabc7578c4934f8fac0622d4388880f1f1e62128e9c70f23a5611ec239318a89f0d1c822944f25b537e638888b52b11435686a8c9cad97390cc5654578e22515a941c92106164a0a954c37925514896231835d23d1488691092252c3a314aa0dd41b123563de2cb9454b1d763acc7b891b0a924beac7bd8f7155a3d0ca908b212d9624746fc93732ffa40ea8efcba323be2e326fcd8f7155a3d0ca9096cb12324e9c8715671924a23d4b3894deabb31c44aec58f7b1ee2494b06819725c963a627288b50b824b14c76c8170e1a580c3b8503d916a544ac7bd8f7032e247ac7bc91931ee40f4c76891d274e249c09f813d026a2ccc2e286d31212431cc748aad09ca4b245908f4716761b4c5d596c731da2474b0696f11bf237f4483854923c61aec7f785251eda19246ec9716b1d33d0ca9090e32d953766aee90dcb1ef40f4c7b8aad1e865484b65817912324e9c87158f7b1ee40f448e8927026a63b41f783ed12ce4b0c599813f1bb22c84b0689192bba548486e96cb2de240ecc2c936731d263ac40b84e52216429c36b92d10e5e5df47748920a5a34b447ac8df520aa55b449052d18a4a205c885951309ca3e8477292d12b6254bc3828685237248d47b68e069dd309d4a1d4e079c0e3ba2c7bc91d124e2424c12957cb1eb1494c79c8190acd4996493840f30d140f6c768927207a249c48e8909081e45fa81ec2ad055e5bc275dc7830f023aec81e9264a3c711e40ee91e2b1e3249c207917ca8cf54349138c531ffe519ac77c9230dee21fc8af58edb1da248c1b18926b1db249c1b7924131d7065c48f558fab1e5b1ac74cb6b033e065c5b98bab123e2dfc5c496c72d9e2e7ac73cb3b2e15639654d93dab1c75c440cf8baaa2bf457c49156cb833e065c5d596cab01f246401d8347301e44bac70d1ff06de514ac6fc2af28f161d6490902b100a61d2b16d4b32c596376a848479124a54543028f6eb1b72464c1b91c0b1b3442c21285b70bf554e6a9c8922a77f248c41493beb1af442cae551738db61b4c8b958d5a216539ac69c6d720616346407870b0f81633e5c68ba2a70b24a40d298c89dfb246c36f8efcb19b50b4abb539b8b6e4e6ab2ed5972cb9586e5b5903924155aa604d90731eea628e13a92dab0331cec15493ee9cbb200ca72c7fd1fb55916b2289269caf4a4443c5775aeea249ab22c2a92ba55dd621682a92b915dbe8ff910b074e472a8a5d14b12355bee48d92912df65dbaa0ecfad212d50067fd95871241632ec6580971231632e483942d3172248cc65891b1026088411194012202442c493941d085a086c10f93e5123e5dd449287112c8a3c7c72b87370e724d64a72891d124a1c4448d88131ff6542473e981d23963afc95885811cba4c7c35496069cbb3feca84891b10263ee2a72c9211ef2539272bc91b09b6581c3b986b10d52395c72e93f6ac0f246c71d84db21e21dcab22c907124e5074110822328024404216891b1026086c10f93e5123e5dd4492871125ba136c8859645319662e449196071ff624847bc94e5924a204cb4f94e5200a4a44c0c56079236249438888132a124e22bbac927084a4402a0ec92727ca247cc6594013172088c110821f043650b4483892912322a6c04b8caf12361b5c880941d2202442c48d89272eea108caaa98b1124a2474b038ffb2a12249436b98632781581eb038920a83b30cca0e84792686139429090b93145) (q (ReplayFast.packedGroup 6 0x655ecab95212ba62eacaee921524725614cae5957923a65c461989af32ae203c01d872f27aa561c82d8920aa435484cb9981732e230cc48389291212249c09a9265124a4c149675817963e5774c0b59739c0e577490a5521abba5482cabd5d332ae65c4619872f285a574c48489071252205ccb98093012a5bccaee8fc6ade7249c4949071102e2eacb7988170e5e2eacb9b92391e8e2c8436b913b285658d2b79c9252de648e4cad8b7932ba56e4893971123be65b4cb15973902e249ccb88c330e5e50b4ae98909120e24a45558f431f8e2aac7a192152472205c5d5892932b62de4cae95b9224e5c448ef99632b0e2484c8689250e224f82cabcaad1e86655c4079972b2af485491c8bab123e2dfccab95b92e22659c9b25973955a3d0c90a9239124e241c494891b012a024c83893a72ba62eac484997118664b3ccad8b7932ba56e4893971132e6477ca0081df319a24849788ff5163e6392967caad1e8648549678a9b32b15bceaee9214ae6f657438893e09f8f48544939521302e381c36b913b163e04d4b1a926528562492ae9d8cb2ba62c7c7a39239123a3f1c703995b0d725cdcae98b1f1e8e48e448e8fc71c0e656c49386b71212241c494997118662ab440b95dd2de665cc5ba921d2f9a638ca478e9f2a5e616c5c0951312495cde7a196f332e65f3474f973717022a6c48e8b1f1e8e381c7a196f316ea3ed45999203274e4beac2dc92930b611e4a00552f925222d4492836f32db11e4a004fc7924e574c58f8f4724721ad44848907125265c461981471f8e246c5558f43302e65b4bd8840506c6407415782ad30d2440477789252216107c21588172a5e5004a8497c3049248a411293492e366392cb6d5d31f8e246c48e86ad0d6e1ae4cb88c331246162ccb69920aa5f656ccb98b752f9a65bca474fc7924e241cc048928a78f41acbd755d3aba608bc01d86b50d6e1acc4848907125265c46198927027a4f1c7e393c7124e04f4ae98b331dee1adc35c8909120e24a4cb88c330e760abc15482bd055a5e14a779623274e57a4a97822f007603148ce552fb2ae2ab47a192151c0e2de4a97921d21c658ca7e3d3d92b32572c7e3892523fe0d8c88598ef12463f8c8f795e912364abc89c8f5b2a7547be7e68924aa77509cc625623ac46246aa77c927221622d4a779100a78f00ec49397e9124604f4117944b038e2424483997118664f1c15e919ea78f24a4ae593c93266531449055d39212241c49495d30266249cbd88363055e0ab4880978502da4f1aae9d5d332e230cc483892902664994492953b27922482ae9c927026608bc01d8907125265c46199095289654440e3816d29f20af4ae9596d8e9e1d348b04fa18e66510acaed95b32b962ae48e86c131553e2e4138f8aac2f2cecb0b970aa373486c8dc595dab726574b885131ae2256e28dcd1b92b7165765bc9402b2e365c45908f4724726574cb88b211e8e48e4898921f1f4265c48988f4b243e249ccb695dd2a4165b648e8bab027a08bccb68b211e8e48e45bc997332c654bcaee8a9b23de437459993e52b893e865b58b772ffe5774a90595db2ba487ca018b211e8e48e45bc95dd2a4165b64938bab0926241c4945131b2e22c847a3923932b65774a905971b2e248e4aee9214b2d3247c5c09039243165c6797997132d244c4cb4996d243e3e84cb4996d124e487ccb5996f120e24a27d0cb7f26ca3e844935131923e657490f996516f2241c4949131124d65c65bb921b1e96487cbff997132ca2eac493937d15565b34aee9214b2e3241c494537d924e44c45bf8b8d17463ceccb2937d1e86485496796cd12365c9c54d90dea26365bc89859099e8648527d0cfa1321260244838928b2131ae497d4fa19c0e577490a596f828e08b424998cb256965ae2db8907125265accb7903d124a24a4249836f09ca1b4c7d08929092608b4c8495dd2de53e8655598af1e8619bcb798fa132e165be8989972b2d7246c556996b2bd23d0c5bc96f332dd44c6703996b22624852cb9cb7932dd65c609e840f230165be5ba9618b2db65a4cad9957045a241c4948927092665ac5558f4331964854ae28e06b2d76024af48e07163e3d1acb4cbab1e966574ac28b6ab2cf5614a905965923e2e0481c98ceb2c7247c5bf9127319d446606e806d0179585eb0b98592b2e4462b66d8091666381c59d891d2d9a57a45bf8b8cb2c3149447a957eb2bf09ec883595d9702247c79790392431656e7978b7924354d965bc8b8d26c9656648d8aad274e437acabcb7f123e3cbc90c921b224e2dac5bb58a5b14a2472a6ec71129b96556b4f9686ae2b3accb8a4fed98b63174a5082fd1fd9618e2e086d730c555eeabd891cb2a7248c1ad97df073e4652c7dc40f31f5534645a94d0b2a33f0c49a88ab0ef5653e9fb8e4b1edd65362db85c525ea2472ca5c1973015652641f9938a71339449c45947916a55c47888ec2a01301c4233943e9e0f3c1c40d9008a87f0684a1f590386da50e2a3cc27f28f150f66cd8d932de250f2a41d483046e04147608f69320565166f49052aa3b494ca8e5943916a522aca0cda71b3e08b482f806b032244b2c9fc92925e73d64979593d8e761fea8dad30922da4b0c8859344a36703f4088837d23653e7e4099054a71b24749c585b70d824e3476184cd1f3e424c7d784112369) (ReplayFast.packedGroup 6 0x656c42f88592e824a6a724c8271c922484a8a990f123d5456cad97ab10be2164291974125353926cad97ab104e24a442f88591c9211e448f85232e824a6a724c85910be5eaccad8927055e0ab4724873b104e24a4b29890910065bc442e97ab32b6421c735892710b2217cae9880f2a2a2614ac48fad104e24a443089d72b3e37ccc0098690a4624740a589052536161cb659040ab3f209c8ff91e910ba5eaccad90871cd6249c42c885f2ba6203ca8a87d30f9e0ab415795891f5a24a4430974125363b1cacf8ebd123e41f4482811b0db65ea4a2085ff0b8a39f2820d0410c4255e273ec1bb281d62b6493842530613926730929b1c9262b2cadd95b0552249acadd95b124239f448f8909124e108cbd5882b105247fc863891d1d66148cca1595bb2b6209c48491ff1ff60ebcbd58e7d123e24a4291929b1d8a249c211886110b220a423392f11fea625c4198839123a249c154910130624ce46eb90cd0da65d44c375897904e2424494846723fe3fec1d797ab1cfa247c291929b1d8a4bc44938ff5123a36746cc851d0846218442e882b10b220a44eb82a9220260c477493392dda375cc4b96bb219a1b4c761945b1fbe40c42ff8905120619643058edb1f0662547ed595baf5639f448f88271252148c94d8ec528fe5bc273ec909124e209c4948e7d032e643273ec8271252065c4848927084647fc73e933920362484413995b123a21848ef94d12f56659c94d85170a4647fc484882732b624744908927084639f480d91df22da24a423c91e9070e4274c0993391f5a218442c89d732da54e437c8ec327163c448d386db03ee45d2cb3d1ff1212209ccad891d1242249c2118e7d2036477cc09933910c2217442c98972d763de4843596d9212209ccad891d124221742c38f79210d477eb8a89269cfb0aa4493595bb22224a2c78d8f128fe4b02bf1c7d32f525f8ac33c1a720f9562642f885d12365624c0e929aab132424ac4573d8b865cf2ac4c91b2f5626a442c885f124e246cac488271252218441591ff2c86619c154995ab0cf2164415885f1236590c49395892f56218441391ff30ce39f2cadcd9d1b32249c81293392e79619e49382a91d8a249c49490c726722474b9e99191c22149448f56439c56580cb214e7d90b2217c49395891d8a209c494886110ba47fc75e82ad26725cf473e8927055a619ca3f8920b157247445198aaad772474b5d8e432195562621188172b115cde7ac992aa2e345c448e5161b03a4a6ac08d5212805658612281fb00f645d29c2c92909264e1276dcedb0fc61f7c761592b88f2065cc9557ab90ba515aa21c8190f8154966ec924eb157132cc5554bda97a4c4a992c80f26494a86be891a6b2672dfc92757c7af8e249a888c91f0da64442adccfad0a42148c48d891f0496069486d57c7881e5f1aaa3c1f70b0e551a898c91f0a46515aae9c73b0552203c72850418f9e43f4820861f234d438645a87110ef946468c8897d23255576afb955d21c1655e48f8b81207248865c49806ac47246c2a496229f8f3f1c599922116423d1c59d99571bb2592acabd22116423d1c48489071252655c49382a92ba63f1c59996f32afa24942078f2f135e65c46198bab302e44c4cae862f0da6167490d95b92e225864c998fe3254247fc1bd836306fa54942e292d328865dfc555979f2dc64d449b39670aa4b37ac32786530c922a6ca928dd910fe5b8c91597ab1e92658455652a19252065c493840f258645fc8428deb027e194c32892f1254164ceae98fc716665bcc5d5823724422c847a39131120e24a40cb892732ae65c461989091246532cbf8836325825d94b6180651b8664ca8c6c929032e249c8229071210a4bc2a21cec72086510c96252219f8e2ccc79795d3175656149108fc7242a381a910d95d24415bce5d5891d163e56147da8f4731ce605a7e3d9571212574cbba891d1f8e249c483892932ae2424bba891d163e5bcc7a18aab2d6e6464154842d30ce2484cb88c332f62248c451858b0d8246348228ebd20e2391caa098112a721d2c8b04fc7ab0a247a7a1cf432e16592ca9e979eade72424cab9775123a2c7c7a395d317565614c0b52cfb2122cecb258e0716425e7abf9c91d163e3ed4bf953059e925b8c7da8b20a3733ce48dc51319e9a548490d99632261605e7a695212443486ca019130a1bf642486f564d98d25932b14cc692c5159266349648aa1f543c9105973aa1e3152a86d50d2441416ea868c54ab772e84add56c797425b1a77bcef716ed657677b8b789e5f3bdc7975239a4722ddaa90d23916f13d3691c8f2ea7b74f6c7a6520da7b648327a4d3db16e95776aee8f48a42b577490a4f439e863d22924c411221645b2a69d4d3124944d689a919cb2a7654c4934fa385523e8aa0ad4152491470e8e18924b1f763ec4934f859f0a24a2986d6a12619647ec8f8926b1db38d4c7656079c72581a9cfc35b273d522e31f863d291561c6c3889269cd339a44905885ac066212c40c63731015d4e6e39752a40f5054903533d9c6a4cf28d9c14523655ca6b948926acbf04e4b2f57f1afe2249ac6ac42531a9489691289289f333e6448f501da03a249ac3dce4130f5623e475988e9ea73d4c49251bf8a3a46fa7d5cfab1251532e6cb94caa4cf147c31f9266a54f064c953581d90266072983c633260d))) (q (ReplayFast.packedGroup 6 0x5dcc8f08e69123e239c75a90d6a3c34784c3a91bd28e249147925135a26a368479d95a7201a57e467f90e92c9a4eec9178c81192e54742728e491235654e8f495091ef2421aaafc923080a0d8c3698909236a5f7c88594870b3a17fc4d78903120e118c169955f1dda465416b99531c323824ab5905d062a558cbb2556baad606bc0d8969b207a246aab5c46323d25d94a848e1d061a5584188956b1fae22241ef4e49955a3922922d24511c55ea649195771b5636c449094351231609e48f8b8120725c7aaf5c4632bd555de4d795771232053c09f81490b8a3b146ca8d971b5636b46d796bb304e3e0aabbd5771241609ec138801135e5542c13c34718fa247458f8f471c0e54845998bab304e1b6c36b86cd0da61a9c556891f2806605cbcf97112f5a543c7ff872f124624244838ff7191a31f41b18461123632bc68f89af120a240c483890919de248c48e9113101e22d4aa887112f525d1c3ff8c3d2cb665ccbcd8c952466530cb5e80df23363c1c18b88e51fb624d47e1957b113e3ebc9f456bd9a92611c65394e928ca4c6c7f08cfeb04f247449183631212241c4d78461120a240cc1396bd2772554484394570ffe39acca387df1fb655ec7d795fc9f47500cbff958516d53a36894979aa9a340e4a4657ad9f6a5b8cbd656bdaa123ec2c13c907135e24241b1891d123e60ccc1395630d763feca5795090e1e16744d789051206203cb5e955129a23c54843934b0ffe3b0c3ef8fda9f0732bc68f8f8318fa053c5d5813f163e3d1c48e81491c0e54847da8b331bb25b8cb0c97111e5e486c90e97ad2a1e3ffc6d88dab1242241c6a48d01124a5aec6d785c5191a203c48c8923286a444c2308bab163e3d1c48e8e072a423ed45998dd92dc65864b888fd906c633bc7468919124650d439797bb32e6311c61e902f080a3e8c36b84e512123b3c9454e8daf36325491994c324763a3468b8d0728ca53a46538919124650d41b1891d193a327c3f087e72716101482e8f0521e95eb67da8bab23be5614bd68b8132db2e24cb3d0392a453c167d7957a9f07242409f8149029e241cb5d8dab1b621714bc88b1f123a248c492925d17563d1c70395211f6a2ccc6ec96e31866311c4078923080a502c64691231e5e2464a1a8c7b1a9224947ec8d0106c633bc6578f832d7a6474aca947308c660e49fa8d1f1e09518664a922f194e530ca749460a3bf2dacb654f83924624947f0891ea05f24747da8bab163e5ea48179416a06311d42388932ad77241c4944f2984fe0b72b70c91d1146546c9c596e11d855476929951d19523ca491b9460a77324649dc8347304d5d463868e50b12f624cb43538180e24e027b8cf71123d647e4938d991b2a04e4c8f4ff58db61b4c8ba5579a94e508a73ed96316d65ffa82dcc3b20b53ede11b810b080e04d47db57a99232246c9d38a9b155a2eac48e8fb5163e505c925958517014cf67188e2d25364cf2c9bc479326e247a976d2ed123945ce2db96bca5db1b04976544f835a501a724d49721cd577e6ca927f23f1464e40c9382a7d34fa48c95799987a43a29cfc2af02924e7a88bc407222d5476a8e9798ad2f247cb4b95de9cc3223c76153c7923613949e3941aa51f247409a840f251d429668788971a2154debfc95372c9143feaee8e0716414ab64918ebd255a040c87f559f9f6a5e7c92756e583e65b92967cb33259d551ebcd964d2a6f58746274db39d7a36cca9b595f85da657aa02d10b28094ce609e822b044947c636b85b72271613e1ad84230552613a8d0c919045a46828edc9230b16236c4509538a3bb47742f791daa0fb3ebc2c5892308c257f2a9ec7050f8541e6b7a9078ac97248c1ad9194acaf24948e68f532cad5776aee970b2c9654f46ec54438a4a510a830c1c30396467a826d04d2309504e84e88cd213559464079388a263542423c91caa6d74dac89c53d188e611dc9e856cbae86548cb6397aba07264caba0d70b277a3d0aac4d24f277a48329d8c371051a4ec28c7c9250846463a6f0d1871bc2512abbdc51b2ef5656e484995b10be2164ac4974125355626ac497ab104e24a4b659131032e5dca898d131175654545b58f3932b6311cac48caf2f563eb468f88271a9224a48ff8b331dee486c40785232ee614845c0996508f2632481c8fb1155a5c448f49401124231ec67692cf243a30cc8918b732bae54345c48fff2a4630ec627964d245e530c6468c95194e53a4a3296512826328c6488c812e02316c62e94a129460c1c17e908904ae4182898d95b124e209c494885f10b2067cba0886110ba275c94d91311252124c1b798c91242515c249880f1d8e0dbc7d685210a46145c48d824b299e37cc83e91f11eea5e7499c891d29a2551c97e56cb9f5a24a4291891f032e37caa8ad515104e24a48ff96cb123e11e4484959f214a065c7fd559fab3e5eaca8a8e5f1cc2398c7d688271252392448e92e10b161b04a2788272d96643c48f544f924223747b393ec9c93567cb6591ff121239244138929123e11e4bd595151cbe39847318ec72b12249c86397c7081e0eb48bf89191f5a24a4a27892111ba45cc6fa8feea2e75314970858b0d823d9c8b95041924223748dd56cbaf56148ca8a559fab3e5eac2919514ab3f209c494892709265eacac48fad23fe247c23c824b034a45d40e091e8aa2b) (q (ReplayFast.packedGroup 6 0x401486b85552a39469e34d91a69d6b247c4d184e10a924a3449388dd0076103c09a8f1f3002630c9ea89071d6a5a7ca8187112cfe4a4494d91312ece47a4b2a90bb07160b429efd6f72e2a4a349ef9021123a162c36096f72e2a1c44727891f1236094c2fa891f11ba18e42848f090a9a552c7b38fad25225a0a810d7152dee246448d89272d6e4a3481090711d8e4f7a810ce4f101e247c493960f1e3e415493091f9055a246401d891b1eea51ac93d4e4f9c9e4902b31c71111ea6234948966320421d742ca9748ae2b347c49396f72ad630cc90a89251a02440cc56842506de5c5409a8149028e311c58f8bab2bba393c48f8479023a620c7cd91091c0231ec3898e210e26249c1b7891f023a62b48818df31ee63eb47c1980d1eea203c3e0889b1bf65ea44628f869c43246c4d189071a923e1c8f48caf191a5dec6fd83831c42448c9ee93a91d7a3c846768dc1052a519ca5990e5294637a41ee4e4f924e440c09a891d028e5612b7bd6f71c9e392c82e89211232509c49384db1236646c8b28927323604d4207960f3186574a8b2c91d0d82162c8b293f70822171496198c32ba5509e493891f2dee393c725905d12422464a1396f71242136cb1b891aa84f2474360858b22ca4fdc20885c509b6246cb5b942720e2549c47a880f0e225162a13d17f3186574e38895d2b0af615cb9356f7a0ba249c4908919120e1c44b7b990d09ca246cc8d99150bea17c48e256f7a0ba1c44b7b891d124e24644908347123e18bc47a92a3284e246cb5b92e906fa41c47ac80672a4e3eb477987c5207e119c8d652e992325bdc82e891d123e4a8ca13891b124e5adc49092e9123e23d43178711101e241c493915706160c247ac980d28ae4414c1885232216580c9c48db325a9455e2339156a5d3249c48e82a925d25612a13c91f0c5e152427086d52cc15cae493842d123a162c360891f325e18bc36a88f50a4a4a8c70192912e564a548808f4f23fe4a748af864b0dda509cb57986eadef248448c8927081e04d4881905d2dee139448d90452d6e41c4c618711322a17c48e256f792425bdc49381352eea103c82e992f13464a44bb756f7ac6e246abb7c91f0daa2414317871111ea1494b9595cf0fb23a84bb7873b2646240cb7b576faede4c22c5dc03b068e09fcc5d89832c3d598629288f51f2a527479293132cc141764938925220662b44909883124e24948818147026a2474ac2891eb10705247ac836f310617cc869556b924e5e44ab5891d0b161b044519430aad72464ab5892109ce41741bd837d24d259e44929283101e1c4439794710a92203c39787470ff549a648d904528d649a48385283a0ba24641be8921068e57247ba82bb250549b6c65926ca0bb59e449287111242645482e910b0be2471282ec135220155ae48f96792481477648f862f0a3a1a148ee4e4991ea148ca2b56f791565bdaa8ec249326959e6bc88907124e2484881836f028a052497857599c723904bac559198ba56443ac875b2cf143a6493929922053c96a808ebeae875d0ccb35245ac9e3202ba0cb3b2e814b5648f88f525a95d1699b972c9cff39fcba25471a21610b43bd577fa08a5dfacb6cb8132da247a86bcf9323f642e28fcc0ff23f1655ec849811226a4dcc58f8f4932ad519ec0898172e22519abb7d76f22f5513649188dd0de251329efc4e327bd3ad649295032cfe5a7c94d97672e75646eb5b991a9cd30924c658224ad0752ccb4190a09db71a8c76d51e1a26a449cc035431923a1794a185135adc6655ab41cee52b413ae675c9682aac731f4bcd575bae0258a283ad15f213a41d2c4cd3f53131435686a9144a3ab24841a3806723a93a36bdd8e8ca63732741a08c9eaabf30ecaaf5547923e30ccaeb954732ce30eab3fc4e12d5565b6b71996caa6f5b8cba15953867e508a7dcc84d1f71435631090d4ae9b24949a5974ca4432dcc91051659c9e392c8b2555fb2e6551abd4c9271c8e4b8c9844db38cd2199c8e25103924e0dbc88155ad884a56b293cc92304fe49e46d94db1a3fe583a6d5c36d23553c9e7ba960ea26744cc68f8f26a21b4b7c4ca917ca3ab248413f846123a937760d28ddc9cef248473b910cad77247448c926b24f63af26eacdd5295557ee7ba97c6ac5f247c6cf962ea75f247475e92c1275d506e36b941aada30d8c1b796d112454476304911cb1336264afd4f839ef25c5aabbc14f027e24740a48b1f1e8e381ca908fa316663cbc90d8bab2e224874abb8c332a1a248c7c196bb06c633bc6d58db108c65ea4aaf891f032e654c36b8aad2f3e5eb461d99732a6e242448389031a3e3524b3f8fe123d231ec6468cff2a12551c891922d192a329c91b8caf29d2519498d975b2c42421aca9d6bb12460d8cbd4955f123e065c2318f83027e24740a48db10b8a248c2028909120e5f7c8f4910b2a12654ab3fd67f2841654e78895711ef2421aaafd7a9029e04fc0a495771f065aec6d78dab1b62365c6c985c5123a2c7c7a38e070da6248c231840506c62ccc4848907120626bcbef8d1f236a442ca438efb2abe654c48e8b1f1e8e54847d18f2f24362eacb88921d18665434491827f18f63ffc13d90571a9256145b586d308c633bc7da960d032e558c5bf950715363764bd6924f187665cc89a892304fe3c6c2ce891d2b0a1b4c93088f51ef2) (ReplayFast.packedGroup 6 0x4a344078fe31bf25aaabb3c82b1a3e33fc8918b211e8e2474207813520b230cc657873b0fea5ec4ae492df19da5f64bb38f1b191a55a29e6c90927995cdeb959846a3f3069c8fc53cda79a5cdc388880f1cc222d43b85737920e24a488181350b7e05241b78425315a1c44407873b2b6a604cb9b86c10b164c7ca8a8711101e2374aff90b310ae4d2ab9bc9212e6e247c47a92a32c06148c3e053cd8e22203c73093cd0c6e18e4b0188b50ee14f369e68e61101e42049e68e610e22203cc4f93cd007604d473086c10e22203c4838929251a3abc20781351cc2162c388880f120e24a439d87391e3e5ec496f8db11ec61dcc8a696b704a645e28a6d28d11ba103c2c586c1101e246c2a489052d565d9c878914d0d9e4f8c78d943b2db255b43cb8e772ca93abe96e87790ee23abc82a98312b92440445892611d4e200c15682af1eea49fc763926d256264d49e1946b24f54f0e36d91ff101e241c494891b0d9e4f0c87e90d6b13f2484c4f88b50ee1420648f9081124258dcc0ac91b0a926052840d2a30e22203c84090cf0ef23abc4829748b13f103c01d81351cc21c44407890712521cec78f97b125be36c4a36943b32361dcc3c896890f2a3c6c48d91db0a92472ca4c90f10a425d9cb0153cd9cc21c4440793cd0c6e18e4b0188b50ee15d262c586c1101e2374b2989031d4e4cdc32a87a520454f367308711101e4f34388880f2e92241c494873b2f6233b458f8f4715365774a90989f274e54145568f492c3233fc68f8d4920b230cccb88caf28c2241c494989f3236602439d930920a216dc2c586c122c61784c9a5461924231ec891908117022e24a30980917555d2648f88f52546580c29187c0a79b22d43b85461ae22659c6469460a1034a8cbbe51798e6e47fc8388ec72c064ac48bc859b1dca4202a82d89f1cc21c4440789070a922414a8285bd0e724f3496e87791d5e5d2448285490d821c44407890712523e7c4818ea71c42602435d574992425d2448f86d50a4a4a5448194bcaa0b24142a4989f2d6e39842c58711101e241c4949505313e3adc483980912513ade730989f1d6e15249c191ff25364bbc29097d3120e1c44c0e57d3923e1b54be953838e22203c9c1890712521cecbd88ced0e6e2c7c3608bab120a627c7a395dd19fe347c2c58c471a9241646198caf32364c2482895bf18fa5a0cc9a9163263e43543a887372b7e414436089050b16203c4838929326a3cd48b1931f0d9e240c7918eb1292e134490994fd28223aa40cb91fb20c9435636a86cf1206435462e8c8d28cd4e0e9c1891eaa0b248494695052d564a6c95891790b365db477282532102620c96e87711d5e3e7c880886310064a6436785592e95388636785591d725d2ac41d50525364a3439d95b52b7e4c22840c37b20e249fc03e806521b611148404eb7920a1524388880f120e4b743bc9749123e1b542928f9f0ace4a5475b8e5b29795d26b5b892930623d64c8d84672c795a0e48387370e224ac4c0ec929032e6454c0e55bfa0a2162c360871111ba5414b55959b1d464ac48bc88552b7e52b2c4fd89f1236203c38886390c6e580c9f7589f9cc2246c2a4989f123e241c494996f2d054f0e75c93c2a29b246c75690bd0a3645328e5c91b0d9e4ae475c91caad07246c2a486c131a5525e3c48eb92e4936ae6d589229e973d1caee98112e222ab448d8f4d2a42486c7a5946132da525c79e502184fe637a85dd261233d44c61ff841f23015476b448ec2a68f42dc07390eaaad7608c61d59699e5e65a2aefc37d2bbd52d6a5a90a51e1a55aa75acfad315d393ec069102a34f30cc9bc5423953639e2c34c90930d156be20695aeaad331ec738971d28cd565e3c39658adaf4fd4b6b58a3a08a0d1c7ba98a31d795c7e5bf971e9e573cac7ab5377a6ee565cab45661a96a429449a5461aa1e598c7ff9460adff5bfc92555a79246118cad39184acc7311cbdd91c8b0af2e247a498572dc54eee61e8c4f277560e62319838ab4f248c23195a6adff5dd46d496feafa32e5cbe88b949b5336a46d395bcae5738dc71c971caeeb38fc720971caedf367c6d095bca3935e6cbfb955e9cc35bdc4838928a3a347444488e60adef5bdc0cb91c8b04b0ab4c0951c9a392136cc12892523925dbc493891f1c065dd480e972ab04b4724bb796f7124e247c701982520595dbe8e496f72c1a136c270976f123a598c492891f0daa15249519660aad355a4a115663923e47244938e0322055dbe8e489a309b65dbc8e48927123e380c881576f924a64bc9488927123e380c207976ea3935bdc0cb91c89e4f249cb5b8f26a393472448c96f71236249cb5b8dd1924206847ac8dd0a393247ca64880f23921b0448d89272dee2464b5b96632dee247c8e49103043a5612b31c92525464a3475f92b11c86135c79a966323fe4c2415696f09e4f41c479351c9924e247409a891f22064902b3fc4df2d554f9e28b850527cd55ae6878d11296a4f7444b90b09ff31a147fc58bdb17a2462b08c36f2c214f7e71e8e3722895506aa0927eae2b3de437c9874adef1374b7b89272e2a4a349ef956b23fe0dbc388967f2d3e160c9488f631d86163cbb391c90eca22ac47285e51f3e469c7bf556badee5c54ab5928d27be1384aea89a31c9e247c48c8eb5123a1b04a81967f25364ac4a7f93471ef2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x403c1858309301a24247d9871128e13ecec878924aaf724a448f8e031212464c8818924a3271c448c950919a2e490c4848d1f212151c63a39471220150c648d892927a6248c4938363124250c4202827f2d6e50e47ac5431a7a649c449153bda77a639ac8dd2111f9d457e648972b2da9437e7a193bd21bd42467e7909124214ae691f94651fb233fab7bccf32ded48f662392272fee543292bd2571a294cbe997923ca5bb4cbc6845465a8ca48f2b7bd4651a11486e64b8ca8a46332549185219992a32a279ccf3924313d367a6921a9e5f3cbc90d52439a92490a80ccd49203148466a492109d77241c49456d1a3fe5b428e9d1d31d7d4afe71b92be9f73213c7dc563fac7e24a2886d10b22195f8e3e797e2a04b40944934fedaede3fb26e2cdc5123d5d6636097589ff33fe448f4ddd9bba247aad6d5ad124d445e88b8922a837506c48d5381a7022482c55ce2b3155590e7169642b1db38ccc7655af891656bac81d90312456586cb0891ea323464449153b1a76224929ebd3d7124d619ec33891eb09f613c49351b3834246ca9edcf4927b5597e0d0965eb0f738ecc3d52d38b8a4b4a746ce8d2cc53d26aee8f489f7710447dd503590d221ac81a570b9236037c01f8f06a08f327464f91450fca411a86fd0df2e1549967ff922e9e531054794589987a622648779898b22f20643bc4dc580fa37147b052bf9c7e4afaba2c91f0c5e5d129e9c90712524f4cc8b92651d764b44b7b891b1026249c09a8907125224244d789030e5e1c447c692dd0f024ae48af4ebbb22e241c4948ebb24ca5bdc49393d32f222484c8d8927026a203c397871125ba24248804ebbb22e241c4948909120a5bdc93292d1123e23d43179917124e04d49e98903101e1cbc3888f8d0ee24b7475d915f924e1d243a0910123fe0d8c8af4ebb90fa214475d5265b22e249c09a89071252242493289249f7f20047cf56f7920e24a448496f6b22f249c9e9891d0d82162cc8b88a3120626bc4838905121224a47df85b7286200f4abd860d0bba179c2f08fb327e63f8c7d08ebf2baa58d4763977325325504493842d008e618408b989122820deca3a53f3924e3acc4908929124a4fcc48f862f21d13ece494880f2f221cbc7d989211f7a4d4c49295d52c6a42ac1b793852e59550648d88132ab54fce4948927124a0dbcc8693f32a813f467e88f92a7a74f4c4935783923e0474bc153d3a7a6241c49453d3a7a64f344928135081e61a29e9d3d3123e247488484932b0945f6828917c9ee700f41695109a2124f348818924a2134f4c48f891d028e56129e9d3cd124a4f4c48e9109101e4f347b9862f2dfa434a7b9d3cd124a10941b78f9b27a6065c23c811d1ee65104c068dfb03824932884d103092656140cb8925084a0dbc23c811d1c024424129891d288237247b98de90b6e3b0401f81810c1a45c482895ad1eea06f4a0756fd8cda19ac492836f084a3e6c38987c0a7a74f4c9e689252dfa04d42079868a7a7241c49456fda79a2494484910302ea246c0a3891d2dfa1b042a493cd124a634cc57960d27a55bf648d8813302a2424b7b53cd920e24a49e692d1279a5bf473082a9120e24a4af1891d2036247c0a39584abc72424816501b920e24a448e8eb3124251fc1b79385208a6034ac2901a9cc3241c49493cd25a25bf49e68e611236204c4838929302a2424b7b4e61923e241c49482a91cc224248164e61920e24a448e8eb3124251fc0a48145301a3d644848e10adfb4f34483892925a25bf47308909123a4f3480d88f52d6e3acc49083470b161b04154842d120e24a488095e3203a64648ff991b20e24774763806720ea21fca5692b112420d1c8fb9380a0eb41d48b4501b920e24a4216891d1d66248448f991b0552242480d4e619cc2051cac2891c9cc35bf4b5b93cd123a3acc4908907125205147ac85bf068e162c36082a9123e646c822980d04ea4a1c48482a9123a10b4c09993905be4c5ab7ec91d0e225bf448d88130b161b049e682a9085a241c49489091cc24404af191ff0b6e4264a779163263e146c2ee96d0adfb246c48287111c06247c0a3891d0b7e152440986c1279a0aa42168909120639840ba909931a622d40b896fd1f5a583486d975d2a1247fcab485dd307955a6c1a9170a79b241c9e69569123a04d42079869125155a6920956912424f3448e840f007604d44838929123e4b7cb5b926b31454b7e9e6891b1fc655a4490891d00761c444078909120639849f7891b0a92103c09a8711101e1cecb018dcb25be36c4290877329321e543c891caaad34f3448e840f026a241c4949569084a0dbc89e5569a79a55a448e840f007604d4388880f120e24a44d789091cc26054b5b977d101e247409a89071252242473098152d6e26bc207803b1d92166c793978f1b36024c96f873b27aa5aeabbed77d27aa1dc496e98c330620deca3596baaad3247c67f9123279a247420781350e22203c4838d491252416465789091a3e3984ab4891b2bd25adc5d591f918f65ecc4838929279a247448f9569123647e463d95e917562c845568f43026a24247308d1f19fe448c46e840f0e22203c6238d4920b232bcbb3877115363d2cc6157b3af661dc454d8f4b31855ecebd98f1e9e973d2c1b18cec9e9730cc590891d26e632347a551f9ad6e646c8fc98a2aad3) (ReplayFast.packedGroup 6 0x5fe6bfc9230ac9359249184fff9ffe48c2916d7f924595866b24922ca45f59249174f499e925862b71d6e32c31593eb279628adbb593c6415701ae02320ac29d853123141be8378926a60b4c14b6e55cfab9e2492807c62f201d451e0c891469d2b3a548c451dfa60a477a9fcd3f92a3d380e70189289b733a546dc53b589264ed29c7c8f5271d61ae475986ab0cb61944935617ac2e247aac4d5892ced62ae71798aaabbf3674aef5305a1be4c126f4d21d24793726b8891b924794936493892329d655dcba75861ac066182b50c80f2652247cb288ec30e165a847d956fd88ce5e82bb0c30b2ec139c668890eb105e39c294cd2991d7d4ed61b793b4a2133f6c2fd53cd89ba1dca855d4c5258244028a0cff52c596246493840f25824f5ac30cfbd1d7d538ea7190e6ada70534a7554b19b3e52c277ec4df1df9547ea8f91baafeb48d4bfa58999a1e34449ba9898a1bf437c87f4ff99ff25b4c761524b915e180a9dac2a92769551eaa3924aabdb57b4a91536f92361b5c35b936ea3bf477c9b993daa533165c80f5001925223ac41388cb2001538ea7196a2a7e75e6caaf8da92eea48d4cb65521a42a5774a908f492c325c44aaf979b2a8e608aa6bcf49171157667c495d89f1724a44668f8aa7333ff49cc94d6a71f18bc3418595271d59eeb3d8926a8e34bdcca68dea9f67247c28e86852929403e47a859d0da6537aae7c8b50e2258e42c991ff322a60f2a71cda92469424622b84731f55486ea608ceca9af494ca6b5755aeaa486aa55d8cb2b895b2e9469942ad873acc59051478456632c8a35377a7d64ddac85d7e121cd373e491810b08c6373cc8596c2aaf32dac48f8b81207255e4afc4f3d923e3afca5785972e594f6e5b58b1f2bba2dcc48e93db1e7a548c9f58b6b2d96548c9bbd35f26ed5cdebb79736a2572424bf8590bb216248c084912b2321649e48f8b8120725494bab4e95880a0aa413d82ed05b53a4ebf185fa9e530bcc7944ea59d4a3a4c74a567ba58255eab69c61b2da53a5649287091d2a59ea7f8cff11251529e5b596a31b525dbcade9665294d549659995249e5300e479454a7a94e439aa58c91f049606446d28da72962258cb4b57eb96d643fc5b98b33123a2c846ec97eaac4b246cb12992731d15c2e92086d332b64a34a458fccaeb35524bac55479b525dd491a596fb23a4c9a813cc472e22575c8e4979b2a465f449fa57abb00e5eacadd595790324f1abacd4b12b79549648e8b1f1f6a549296ec27b232d4eee9dd8c80a72b22d49ca5865829a6192b5cd6b925b95d0e67a92dcb08f32741899846a0df41bc8f19180aa37451499a4ef186f6501ac23c91d228a611c778951aadbb5facb6e974327664f6ab18d6311235402ea32923f20b23402a60cfd929815b5e7fe888d07b65b5ab6ed9672fd538a67fe8e2929525b749284f27ac065942898c59d116a139436f8fc4b187634475f57d589ba5f52bf5cb7f1712247ca9197eb2d9543fe90a90fea97700eca5d5613b2ba500aafac2f32be943a648d8aad274e4f6ac8bc705322d590eb218ebeaad755ac6274edd88b63b7294ac38d252937fe4098dfeb11b23d4c465433a79e52e4a195439ad46494a991cf0d1d854ef69de95dcac2f2e04c089617319d55e692795792b115f9649a90fd11d25f9285bd5a301de42daa5ed4bd264539669d28e58a52b0e2488350c18ed61f027f0c1472205380e2308f592f4159663e88fe4b11b1c44407988ca8634844c8953d3b05e4f4c491927312124f4c491892706c656d4a1896591d665f3c9e98923124e0d8ca1896591c0624944838fe09c073acc48483632b6a247c70185250daa18bc40984052206249448290c125295966b2c93d3124650e49395659920e24a2a1cc9092872249c48d96b727a6248cbd882ad24fe0d8cada840528623accb2c8711101e241c91490e9163e04d4b0998c3220244c4793946b201543a6a18880f124e4f4c4918363287256d482a891b2d6e5ec4156927f120e43a4bac8c8d274e2ab454d90df17025e446578fc71d66311c12996590e22347c8918cef2ffa3d24cab8b89247a3ffc91694c3204e65bcaf08fe12a1247ec5d5946b19fe1f5caa3970b29564cd4b5f9090a0171dc4215807d09ce402c07080e324123d14a715091a9d248ecb029090a1d331ec82491fb1ff55d6648494312cb2249c9e98923080a0d8cbac5439a8724f4c9398922a1a731ecb6a57598e22203c8118eb311ea18bcada905510061e943d197592ca222c445598c321a643f2a1cc92727a6248c20294312cb2247c4078363121256d482a89091d6623d43178711101e408c3e987a50f465d64b2888ab31863dfc869c6cb21a55966b2c8907125159669e98923124a246cb2c9783124e0d6c202842512125f7cc568f74acb359649e98923124e24941ad8425101e50e47cd87130c5e26bc48490e9285319ac33687c0acb3247ca1c862f124a26bc48486d321d150e64838928a4b31184742504d92461054826557b92124bd2860c9031212630c8605431920e4f4c4918921124e50c4abd84052042496448489291242248c1b1840504fe50e4ba75259902615244948363123e18bc70186d51212496488090e929d6442c492873b0e225964728992f25aa50a4ae7557ba8624f4c49189211252118449383630e5e55ecb3e85491026)) (q (ReplayFast.packedGroup 6 0x137498f95671eee20dc986873b24c53dfe67697911866247436088dd0b164afcb8e8fc7188e489c4078929124e124c1b78f7f124e248446e85b7123e1b4c317995b2a023f3478b885325c53dfe68091233196449c5bf8b33163e3d1c703995d319e3ed43698c7b195e3de49ee8ec30df22a6c81590411bb24984a2896c523c2575cbcd9265203a3b5cb6a93792eae48142a484e50a4a08b4c6d5715ae2a4e2a8afd30f123a404448f93d3124a54042ce86c1124223742c592bf0b6e1b4cb6592c9116a457cca38f151e12397c3b48fdf20aa1be430590410fd63dfaa80c6c10b6e540276ec34d0826123476e5011923e404449489270926248c1b1840530062484407930f123a62e4884910b2816440439d821720aa4984bc59252a213203c48f94c927a645cc2db86d32ae23de4aca93271ed6620447488f30e16580c75f905509c6200c3fe9108b0074f4c987891d0b6e247c3698921124a22d49a2948730f6403a987d30f124d4a5e32393f8a61f4c3c09e840f1252124c49093d3252e4c3c09e840f1252124c01d822f123e24849e980971d06600c1b793b527ae460439d910b101e4154930919d1f4a03948df86b729b613747bc8ec30df2410294bd297124a0dbc9da93d723021cec88595db8d6e588a94bc91f12364edc46e892909264f4c369862f2c4a16747f1929705524bdcaaa98d723fe576c75f86f129aa4ff42db8ea322714ff6207803b045e4f4c9fe90951f5e3d8c7fc5803a482247aa80c9af1242237436988b52d964d1478495011cbe600c76187071d363a743f987f51fa54c3e48f90111242248cc5c803b045e24a41b1849327261cecaaa880f20aa49847d2919d027a103c8c0910b27a63a0c48f80e5237e1adca6d84dd261d404648d854925f5493640793269e7f182479f52b38ad65f92cb3cb81123e5b64cb3570fac625c3c9595007a00e2482bc6c0df2f19494eaa295a6b133626492956d39252124c49196d3249957ce4948493080a55a48108ff70e760c2418595f2af1b00dc179978ca7bf4844b1497231ffa4f7c7145771855224a4202827f2df25732902c91b155a4e9c9024ddda42258a46fb90591a024da29b5c8f50dbe204c6ff936aa06f6474ab04f65a7a655c448f81a5101e24843888f111ef247ec3e490871eca40dc7d688e511e2092c6ee97711f8a539c2ff84e70c16181c8088f7d1da64d74ca35037923613947e28ee5101e37e481b98ed1d7e4e94adc914eb0c33b14a3d84e71f8a165cc30512f9eea44bac21cced3085607648d84e5102e1cecc0c949b0e0e43c2ab4d2ef124a22d449481a5092610141b1827f1ff654243889568a89f3bbca2792469f7718342ff515f8ede4b2290ccc7b2abe4de463d8921266a48648af9056a127248c48e85b7228a61fc26686090212424c1e18fbab083610448e57d3a1fe2ccca0c94d6b0af615cac752ef92520dbc9c253b3955a4b3c5998e7929af535c9d996c4b0af615c9a896c4a83b246c4098ec71dc25074c62581faa06607a9c1c929034a6432c45d88b124d5f2e48d88172f953ade4948467033e5e82b65cfe32d95610e493892519fe416480e549d923e5274c215671a68a59c2710c7571f89622e211988aa8c34f9cc625161a55e4582c20c4cd3081401e4009006a93b527448f5505835a06ac10e988aae9362acc6250cf923e38dc71f900ea7871b7c9c8526d81d247aa7a5d50d1e9562a6b6a98a929dd39de2729394adb34b3c599891d163e3ed4bcf96c4a7c7448c76b585795563d0cc2b891aaad30d8c2309569232e59427a5d6992abe3d2a8bccf63322945361b194eaa8634cbca1859138faa4fe280dd2432036644a757cc472f765862c4fccff2f654206b6a94992bf157b6b8895eca16758a46fb921b26d15f9e63d93bb19225f9aaffcd132436495a975d52325d664ca8fad4af23ea3afab74d5d72d325ba2a8ac76f0ed21fea7a5d33520395ba6b74901caecf53a4bd9d6052c5157b6b3195ed204d63a69db98e92079589636988b52c49646ea6194e93235486e90d8cee9e5f3bdc79751f9b2ba3cba9ded3bd32b95d06ba0995cb0634e9c48c577d9dd6646eb0294653235472e676901cad8f3764c9950afa7ea42bac99d53732ce64ccb6354999b525dbcb32560ba66a5d54891960a9fa3146c7e857e798f65f9ac51c91b10324f1a96fd8632d553a967d691589bf3203c6fc5619988e586491697f7afee4de28eecc472db6477277ecefd12355a06b408ea51d85412eb0c922d26f25284a51904b2a4555a61ae98c8b2a73ffcb4c955f193a327ca54995332d953bebcc9244a45f448c9175751aea23b0abf3d7e71c7a38a29ddcc4727755f9e63d89211ffa5f9c714cc471c5145a67ec8cff26d152b686589a11e2162a66d497753151646eb1491893235547ea74951f1f9d41d630a97e2a3bb5d6cbfb964eae035c04bfb96dcac1731f4b6a5253a4a6582ac8cd3131d86164433f501da9d23bac91d92432a3e644aa18d629231250c280dd2112bc74da46fb4e619a2643b2b24cc8d2c91503ea9b97aaa53352bc94c551fac0a58a4908530596d64c149ed536f8d724dba6ffce3b1c8237fa9ded215277a43faba0d2cf32125d0280ccd19203137de68c8df6a1db346487651899a2e4062b14cd171bed48c667a8d04b2e730f4cb952439a3e490a907cd1f241d) (q (ReplayFast.packedGroup 6 0x1014adb8e0329d64404b86830b2c81380e4948493029e053410e8e02ae1b24a4493836f09260abc15694071dde44041cd8ffaaee324a44938493124a5dc40d2930f12364114b86979520e26454154824b012e3c0c18494571d4a5bb2781cf03124d5a2e494904520e2069424992171b3a4bc29c6d8ab28c15e56022947aada7249c494892306c65b4abb8d70d261e247c920891f124a4f1428e88f50b3a249c1548929124609fc23092f72ee20d8c2029795271a5a2cafb570d924a5c342e08fe30b324c3c494892308c24f4c49288b5124e57cc2498363080a247c74190cf2bee623c38886d3268a595ab86d3d312364c3c49489272e1a6224822807108ce485c18495b2abe7249caf9872f2ad162264078925116a247c7419773278a1674c44960332861474af79750ab3f247458f959eae1b24a449393d3124a22d4987880f2f225c344078929124e124c4928097261e1e9c7788929124e124c2308363311e421a778c9232482247c0d2824b208a47ec11682251de23feab86d0550d5a26bc35986b50d6e580cbb98f091cbe552caf495f3123a248cab88f11329e23747bc970ca61f24a498793d3124e124ca80891d2bd2103c09e914306de3c5c9ec91010e76442caed5143924a22d449293d3124e4c3c4949501123a57a448d86d70a92103c01d813d045e450c7d7909512424e4c46e951523fe0dec1be8f6320e659fcb2288132c725f6478d98750faa570c9b75669acd217ec789966aacff246c2a497c8aa2b246c36b8549124e124caaa9599303a1394b36550192424e4c494892709264c3c0d285b70d82162ca8082a93196545488596452cfe0dbc23c8ee9205a47a4787931f3272085c7bc97150a164182b3fd515116a2492a26c5b70dae624c7f1929127165134b3f8f6eaa2b2484a8098cb124e0aa49c9858b0d8216dc4948493261e0694a8a836f08f24ed4774902d23d23c3c98f9939042e3de4b8a850b20c35cfc8305515924a4e4ca80892705524f4c7f189210b6e23749878929251a5e44407945b2a2a246c36b84e52a06564c79f969f120a3dbcb0192d72caa41549ea803d254a3952a8acfe3251a516c0d2824b0d66203c2db8f112ae23de486b90871fbe3f142ff88e511e254543058f7cae2b632c2c586c10b6e248446e95551dd245c498f99392e2959c6492859d2ce1653e761938b329d5406494892709264c3c0d2950106de11e48f492bf3172442c88082191ec2249c494950106de124cc5c910b2202085c10c814d027a269495f880f31964c3c23c81a523d224847c393930b161b042db88dd28062ab42a494db1eea07046e254dba49245c4787931f32723de4c3a86f92716146c285973f233a1b5cc1b5403a74e4afc9e98b33124e24a4a80836f092662e48859101027a2c7c7a38e0732ba500c98781a5029a323410b88b51a0222bc45c8b8112425e44619912331963e1ca6d8ced2726162c36085b71f6a237463d8fc7195e5e7c89a90a5274e5e44619880f2246632c4938caf0e763dd482a8dbd1536498487b94151b6a0374ad18f4aa14b49248b88f0f263e64e43038a9b1ef261d4a0a86f91e964e2c8528f7a9ec362bc7d681c11ec13dee2858f7d1ef562e6407930f1252540423c94db2726162c9e985b7124223744938493034a62e435993d3261e16dca8092bf124e24a4125880f319611e40d2849306de47a44908f872726162c3609571045a45240e0814f029a533c8b78dc51d7a3eb47728ecb1e1259647e28f1509c618149c58ebf1ef2142ca7f973f2082418441a9938b173246cc5c96230a921b5ca8196df08224f1cb018e7b25394afe98789292a0211e44938493034a0dbc9c9858b0d824f4c2db892111ba1b4c95f9173299253ec8859101027a0864c3d8ec32716559c78a8597217219c4c6154fba2e616dc490991d30f63b0aa80d3930b161b0449088dd12524c3c0d293d3124a3f8ca80928d28b637e438897c91d7e57541258f091cbe3eb47b394fb22ea5424c1e54db9252249c249930f1fe24e4c2c586c112422374494892709264c3c0d293d3124a3f8c946945b2f9237e43888ebf2baa3c2472f986b1f5a3d9ca7d983ca72724a44938493261e4f4c49183632726248c9878929124e124c7f894daa7272474af4939325ee04f448d873b0a921b5c40b91250d6e58c2c5cc91b2c4662bcb6f873b217208649eb54db9242249c987892329b64f4c49481a531723b741b184932452249420288b5055257348278219083a10a42db880f05ce0ba47c987d10faa47c4801891a9f273e4c86b8fad2dbe4562a6dc9271252248c1b18925116a16dca6d84930d663d92a6dc929124e0d8c249930f27a61b4ca6d8929124e124c98794871fe22492a6dc91d2bd24e4c97b813d12361cec2a484e5102e4494be586b729b5521e9e985b70da64c3c49088b5290e3bec9a284e726d63de447a900f12365584384824b10365f6a987d30f123a1b04490901111ba247c2c592bf0b6e24a4493849322be0dbcc658e831efe0aa4774902d22e24c7cc9c82172e293dfec6589271252457c1b78493261e2474808858b0d824f4c2db891f101e3dfcc8e931f0c12442c924987d304a4fdc39d8217280e00f482a806521753dfe490891f261e40448af93d31d063dfca648929124e124c48e86c111ba162c95f93d30b6e1b4cc3d8ec32716) (ReplayFast.packedGroup 6 0x24844838ff7124626bc3fd8ea7116a1dc449497c9208a241448192e10d9a17b47f995a123ae0ab415790712501475e40787112ee222d43b892e10bbe162c36085b712420d1c8eb880f0e225dc445a877125c217b47f18e5112523c6c80393e72da23fba8ebd43b23ad547e92197552a3d3e163888ff7124624a445a82ad055e41c493f8f852d1e573c9c45199807650ec13a92c12f8e466483851d7a2e2475c8288f72a34f391411a8e14a00f37e494d98849f1b24844928907321d4e96a1d827531215b6eb6d91292da94fbe15c9194a0c7246c2a490629ebb1394ad850fd9ef215bc87e5673845259ca878c4e521e255d280dc9272e46406a97bd2f712463d7448d59558dae624ca5699549fd3248c48e86c10b6e38f47f45179923a16dc36b98931246162c360969f1fd24dc48bc8ec29fd33904c0294ad289a47fc92458978b6e1b5cc4b595792361b5ccab5949a37665249fc5091a12224a280dd431247e486c80d514da29a249aa18d431124d463e01882dcadff2aac48d8b81123e5b54b7f9244a647249c200841b22d95f2648d85492f915dc64839770a16342c4991536d924a4db48c781151fd14c4e40984e5116a1c44b01877ca2cf247444e860b22cd52f6a5e9312a9ef00f4a7b542b902e1394a1593ef0e0e4e947c651ab924609fc2078067065646ac7ba50f18dbe19c47e24f8d9f1a4e5487850579242390471d90572eea31ec76b96d5200e469a76cd5a31db239c2bb8d7710dae15249878929124e124cc9792ef06de247c317978528fe108ca828e830a4a3fec9b1949d1ed95e16493930f325e4bbc48f892909265dc42a498cb2f0a5dc49e98549124e4c3cc9792ef123e18bc482890309ca1b5c2db92bb102e24a41b784930a4a63d475593d3261e5dc436b8927325e4bbc48f862f0b6e4f0c27292bb0a92240c48298f5250e4bbc48f852509ca24a41b784930e760abc1568eef1ff64d8c7b68fb30d0e4cdc78690bd322e6462943c92906de124c10e92871faa6182755cffb26c63db47d98687266e3c34755953d32315e1648e822f00764f6409e82af055a5e14a3e92fab25f24a44939771261e2494c9782a92da63f8c6f09405125237840d28925261e5dc4493992f05525b4c7f198cb09260d1c2db86c120fa454c4098f5d209e47fc1b1950b1d8a0c2c770941d30563eb4a84884d2132504c8e785e325c63c6cb0093f69d8b442c494837b06c647fcbb8881327a616dc36b9893261e41f43608fe30926152483894071d8a51ec7a784e71e1e3ee484c906b22d61484c638ec2aa1724a4493904f06c647fc8a9930f2ee22494c9782a92da637840d298cb2a165dc49e985b7124a52b440989050dae624c494930f20fa3f8c2a48ec528f6139c7b79151213241ac9c3860b0a424a447618ebf0e12579c37687bf23b6504475691c6aa1741c47708fad315d501648e95e91eb9413e494930f2ee22494c97892705525b4c7f18de1034a454c7ae85490dae16dc409907d0d82632c24983471ff611dc239904f280a542c924840b0802085cc9c91710bc6571c8ce504faee24f4c49289271252124cc97930f05525b4c8a98de1034a645482788130b6e249436b989305521524762947b1b5a139ca85909920d652b429092911d864a6caab504fa09e0534c9f504faee24f4c2db892522a624a4987992f124e0aa4b698de1034a124cc8a8ffb08e611dc83e86c1068e413c880932b08161004c9c88130b6e632c49286d70a92139438898a305c60b9cae3972530e6496c8b091a9063e4c5ac15cec71dc23eb484b982a9ebb632c4938493045e00ecaaa96451eba00ec40982a91d8a51ec27382e1213240a46e54f5d9eba41c2814c5213189454e6f0930f124e64bcbca968a9bc35dc4b9c8924ada75b4cb9c592f924a249c9e997710dae1524987892909ca205cc6588b5325e37842db892527a622d4bb884e531da618c40b86d70a925f3c6fc87112c0657543b9915320523a8485a4de1923a08bc01d95e9081e04f46f0909520d659b4b98981d301d64be9e988b52ee2632c27286d7261e0d1c48f992f2c4a40f4898859d281224742fc9187045e00ec88c911aaee34c3c48d97712d4251fe494947f012e0d1c49395b709260dbc9da82a90846513cc588f17123a40b4b7698131ff6102c20086c120fa085c033993908ea11c4b8656a1aee2246c04b930f068e24a49e9892709264bbc1b7891f0c5e1b4cb508ec700ce06b47708ffb1f5a5424407911131a23ecc2cb92c52c063afca2d94d92cea442c01e9101042e467ab50d30f2ee2249c494836f09265a84b20910b1faa61940a7821d1eb25bf2b20d3d32ee24c3c49392ef123e18bc36995b71252124c1b796a12aa659046808c8d32c624a4493836f0926380ca75596399da3f1c55692cf27b224747da8b332e82658c58f979f16fe5b648f0923d2722311c657991d228a618494393631f664934992971d27ba31f461996e8a50f24a4493849306de06ac10e8eef1eb2440494383a91fdd618640793d30da63b14a3d986109ce38c4719854d0a4617ec792938b1d2e3f92b20c8b51f9b656c7e6570da41202f2b50d771261e249c977891f27a624a41b784930e76261415782ad1eea501c777910126c6442cc2a891f0c5e3ecc4078e830da616dcab894d92d4156de494892706de124c491827f08c2)))) (q (q (ReplayFast.packedGroup 6 0x248c80082a92afa33fc64693d30b6e241c82c8ced31663a6c55686d710265f5c79f94ad2a124dc274dd7712b0a448c63d8fc718664f4c5998bab259e584cb88950d2d32530c91d92431f9e4844b14960529d24cd4aaf97ad15365062c6ecc8d1246162cac29001120e4164676912316662eac58f8f471c0e584cb88950d2d32530cc6e91ff06de3d8c67f923b24863f3c90896292c0a53a499a955f32ce2ab4b4f944cb1bb2eac5998b1f1e8e381cb099711191a248c800890722465b04a7493352abe659cc6e8aaca09b2ab45998bab32ce41327b3cf67120e24a41b184632cf963762db880f116a1b5c27297d71e7e5a7cc6e5581adee4ae49218fcf242258a46fb8d0f2b024da2bc3d28d1fc637e4b1a97d91d7e45b48c08ec7055a4b02a6cc5c329b13d9e7b3890932ba5824491928d2ee25e1c7f188dd120e24a445a8e111bf21c4440796351d7e3b1c2848f0927ce535439d82ad055e574c7e9927f20e24a4474d91e7202e5682a6ac40f12462374a6a880531fe45b41bd98fa9ecf241c494977132ba5824491891d2c6b162cac286c1251a5e1c7f188dd116a37e43888ebf2baa58d42848f091ece1b6c0cb8fad27da45d481d90a0a9ab1c44207803b1246237445a92db05aa4fe478d95830f7e3de42c994d532b660f2826d02f2f315826b0489269e8b3d1482657d78d821524c6989092fad58264928907125211e41b789091fdd38464938e11055258247c298bb0076372c49182f51fc652ec48d92090c724c4a904cf85007652ec48d977124120d1ccae8e11055250ec19486d7326a541c8d1907f064e582448389292cfa241448189090a924b84ad78813285e06a46df9091213611dc96552099c223e14154803b1b96242420785c505c645eaa5dce1105523e1401d8dcb05e20bbccae943b06520c841938275068e4e8c4838929208a56bc93f94f52122123ca5d92091c8a091411a8f2a9f0b582470882a932ba5dc49e9891d0d82241c4948f85123664ec484960d1fee45e640991789f0b241c4848929208a384415483471f0a0dec1be907128d600c492383e527a20b527c2c9071252119cb3e5609920e24a4c9589249c23249c9e98e112f926574708890712123fdc49188dd12525824207803b208a3e148ff837d20e23dd4c6f8dcb1e360c9ca6a8197116a3eaca849087101e1c4479b4f859212241cb048e1132ba59f4193943b0e76203c7c24e11924e2494b04995d120e2424708892906de58f4b2383271eea50eab04c92732ba582448389091fee248c946907d1bf2575283ed77132ba582448489071fee24a448e907d124664acac286c10b6e64d436d928d1fc6237449488b50d821c446fc8ebf1fce065c2848f092a123d9c7d69695238958264938925120e64ac494595db2ba249ac2bcb8130ad6576484995d2c12246c7c6891d0552248401d8dcb05ea3fccc5d89231fc6385431c93129c2b24847c682a932ba247401d8dcb081e38542e282e322f538564908f8d32ba2474154803b1b965dc4b04891b0dae3fcc48389291c2a240c48288130a920bd4c5d89231fc664d4a178ec726255926bcd96d52c925d54c8d52cb923a0aa401d8dcb05e2103c1a392cb297645540738df11bde37b483491831bb64282a17d50727a6246c36b891d055200ec6e582f5287609d478d98bb1246103c1a392c131f6507ca17910b1d9e62f4b3496fb1fd61c248e387bf31c138567c682a9124200ec6e582e3218d60b6317938f2ce158264908f8d0552657448e943b04ea00ec6e58347120e24a4ad79609208a4e8c960927f212260b424794bb046a38540369528b05b09d4494891d274649fc848904520e24b0417882ef2b5e00ec154982d29ea10a49a7831d064a469acaec90932b93cae20790691e565de2caed77112420d1c7c682a91fe6241c494907d0d8216dc7fb89231fc66574207943b1e3609d472391ff06fa5dfc48d8549327618e47c74e47aee24f4c49185b7125262cc72395392afa5f1c2e68ec7208a3e4448d86d70a92204cc4985fb09be4a6cb1a870f2e996576bb88ff327a624841a389071fee561436085b71f8e30cc5998bab163e3d1c703995d1f465c44a8691d723fe60a449083471f1a0aa4483892923ae0df41bd904528d641c4018924707ca4f4416a582992362aac36b993b312632bc6468c7d2ee24f4c5d599672abe2ccc58f979f19da24a4490995329865b049c0864329d23c6c99a94d522894f461788929068e3f9cac5807108ee11cc9e892093051475e49089071252119cb1e4ff39242241c494992b12493e364938f8d27a6242449089071fee248c7f18929135e22d4388880f2f9241147f9873b2c064f9c8eb9771135e4f4c7c68df9121224844838ff712463f8c7f9960327ce1cdcaea8caf0e7624a4be49045101e1c4482c88b51f8e30cc5998bab0b6e1b04ac2993b155a6424ba096172e225434a8f803b2332372c273958321965472a8fcc4716665d04c8496172e22575c4908ff719da248c4948c7d32ce4de4b3196492986547c233963ca3af247401d91992876372c27382752b065a24be390172da1547e4948c7d23fe0dbcb1c8cff2e3a48ecb6a951e9fe7241c494892127a63e34be490451bf224247fb8923101e1c4445a83470ee2139c7c29199123a3fccaea91f727013fce407977127a63e343888fd31212) (ReplayFast.packedGroup 6 0xecc17871127a637e4be488b51fc6203c18483470616249c96d8dcb2f8e466478d958323fe139cc4296392d124f9c761595392062424c17892126461c444828df9116a3f8c483891f101e0c2c493891d0b6e654cb0686392baa6434ae7960323ee4e2482a8fd311ca645475390711fb6637c2089170b2a7311c619977117564f4c5998b1f1e8e24747da98e72c265c447e3950d12421b049919059120e32346578c7d32762ab4cb3979f2cc64de4ca99739123e643c490573999fe40bc9ef4f8b9246101413f902132063af274dc927321a6244157927ea7bf30cc9229755192253a4775923b24864f7c7e75323923e24844928907321d60bec1793231d363e2cb9c891aa10b249c1be90849f173a6c48f9771264616747c589270552561448e840f00761b4c317941f121226bc9378f8b2ee23a6c48f9585123a2424c8889af124e0aa4991941f274616742078fe31dce17142e19553259a4b4c8bd90711d163b1c78d8e8f23a53b9e9918f8b2ee24f4c74d891f2b0a247436989270552507c207803b0c5e64d477386bd309149be491926f06c651c48da9296b0931b0c48f859d0da618bc482972d252e191c322934530924fe2c44cffd3111507e7c597711d36247cac2891d124262ec491890932224902773d7711d36247cac2891d1f161b4c3179935298e3b9c0368067283d4c8e991890712514c8e7c589252ee23a6c48f9585123a2424c884f8b92123a6c7c5932323aa60bc491892706c622d4b1295530e764c1ab12ce9b2ee24f4c48f93230c5e22d43699345326a1b0cb12873b29795896bb88e9b123e4f4c36993230c5e4754c179585123a3e2cb12926f326a22d49a28923124e00ec202859d252d5fd65bf891f2daa49146d497752fe94a5e96a972d1ef2191494b5889adee6222a5ec8b5123e1674369862f2e5a2414a5e526f9246249c1b19771123e561448e803b080a0d1c937827f08c246acafb82ad262e5b9c93c8e091ed2024c9fd51d5aee23a6c48f9585123a00ec7c58923124e24841a3926f055a475448389289f174f4c74d891f26463e2c72496ca9f17248499193d3124e3a6c7c54e519dd65c8cc44d32f2c113e2e48f8f8b1fc622d42ce86d30c5e4b54c448df9101e5dcc38888f532b63afcb018e51257a537a9dbd4c329d2512e91d940bac0a58269219608a3ab24841a3892323aa118493c53239d36247c991891b0a4a62ba991d3230e7626bca0592612ca5502e49389252646241c494836f12123a6c39d940b28961714880910b260d512e99189272ee23a6c48f9585123a00eca63910f055a512c09c92c128d649eaa25d771123e561449381c728954c1e4828903135e247c369862f101e4c1c962870b314239442f493b6a8173a6c4909771123e5614b1b891ca74b49acb1f5133901e4152907d20f22654edea5e972ca64724949918e9b123e15249db93a525f54ede493977127a63a6c48f9585123a103c27286d30c5e24849db93d712460d6c484890712062414bef940b258624a474585fb214e64d478d96030d7a526c7ae8eb10a164c0489b8f8123754f5e48f8921276e561427289270da618bc46e8909120e240c48293d7125217141b799352fbe1af488585fb214e580ca4d8f5d1d623a2c28591372e254c8e48d8927124a5dc49e98e9b123e1b4c3179585123a103c9d289211212241c481890527ae24a42e2813906de64d4a6397df0d7a442c7458f1b264620141a691e51d36247cbb88927124a561448e840f12124f5c2e2862f0da664d43288f5ea3cb248c13b91e528d65a34be290f923794c8e49289272ee23a6c48f9585123a103c483892906de5f7c2108909264618bc9eb85c5298e1b4cc9a81390076246c88794511ebe248ca98946b21165094bc580e101c63d127afce9b123e5dc49e9891b124e2494ac2891d081e24249eb85c5274a2484483892906de5f7c7458f1b22161b4c31799350d7a241448188dd23765f1648f86d31d065f147bc53a5924e5dc4ac2891d081e00ec484890727ae4e9409f80931ebe0dbc4944f5f924e561448e840f2aa64214a638f5ea26744cc7e74e9b9d36249a7b3d577248d6576b029609ac5258f69088fcf92123f3a74dc90712123a6c494836308c658f274dc9091d365824cae8f6731ba3d9c74d891d2c126574491900127463844bb490709c233d9cb04995d2ee2248c8008caf1d3624749d382a92afa33b47088c7b1f8e30cc9e98bab316662c454d8b3321fe608c5908dd919fe4004483905922463234bbe8aad0dae204cb4f9699298648ec9218fcf242258a4b0294e9266a60b4cb658dd8552248c48e840f2ebe246ac2bd77127a62ccc5908aab2f3e4b3c5d59856aebf540c94692c52a06204c2a493d31fc622d4388928d2c06139496f91e7a7aa3bfacb6d6132e22557cc75996d23ce4d449b3950925f9608ea8697112482584abbed3bd1642448c7a4977d16424ef47a497112abe63acc1191e726a24d9c407975eaefb5c4499a950d29d25a64bbe4e9bac126574bb88923200223747b382a91c223f1c61993d30d82162c74d891b0a92204cc69890931ba00ec207984b23fe3d8ca26850b322563764848c7b195e6372c25c5b70dae624cc59984b1e224dc274dc9091ece5824cae97711246400465793a727a6384463d8fc7186663749d18e9b20e20194bda4e9baee2)) (q (ReplayFast.packedGroup 6 0x3f3c90896292e463ff46488ff116fe5fd4a6b96eaa40b60bc7c5977127a64224ac28927124a0dbc855890717562c84556891b274e2cccba08a9b1e925c446579123224e33b49028f8b1246241c6769123153660bcbb893d32112561448e8caf1a022ccc556974112364e9c5908c47124e3f1c6198bab1e925c44a8695d72ad604fc09c8f5918f65a64a9094c3325955aebb890892b0a249423c982f123a249c1b7840f22fe37f4157927f2f1247a2902cb7f1d0631ec61997711f8e54349e98b33155a5e7c967891b274e311c5d594d72a463abca61921929d248129dbc92319de3f64483927918f65a64a9093b6b2bb490c67f995ca4f30c54185831b061249e2855c91d124e0c641858309215564b699a94e92c0a402c9218fcf242258a4687992d2ad642bab04d00b2c1142267c593d3211222d478484e530c663b4a6a4f09921232344838f0919de395449193a518f63e2c8918c472dae2c8440789af305e32bcbb88bab27a630cc5998aad259e584cb8895d72f3e4fcc99a94e91f8e543493294c312364e9c493836300762e0448f8a9b2fa6563c9bc954719223ff4b7b95812572432488092430e7637f409c8fcf27aa4b04a35921130a236f4b14919b2d7d5b5e7c59123191a2a6c7848cef1caa248c65793a518f630ccbb88fc717564f4c5998aad259e584cb88950d2d32530c8448907188e575c48d8e792f5a4fcc9bc933529d25b5c49383631fb242a46578c9131366222b6bccff2c0a4ae49218fcf242258a46fb8d0f1a225b5c9b454d59bf25aaab1ac927220245ec15790709e1324247c59089251a5dc47f18df91d7e1424c178f091d8e247cb1a880f124e3954207803b274a53547c59089251a5dc47f18df91d7e3b1c48f9635124e3954207982f06c65e1c6fa838d25825fbaa6ad4d51bfa3dd4960926ab1375f046468c90a113249448f9089124624244838ff0a27b3bdc5c0891f1866584c9858dc92bda44f2844c9251212241c48f90891fe233b2844d3a518f630ccbb88fc717564f4c5998a9b21fe584cb88950d1f16448c62395d71caa2494493836f2112540c484989b164237649f99265195e241448189070a921b5c46e880f1a02530cc2b93d316663954492892706de42247c595031212626c5908dd9195e241c2a486d72246203c48f847900764e9463d8ed731d647a411b97890382072c2e29441221e3b9493098d531513b5e61997711f8e2eac9e98b3321fe584cb88950d188e575c9f992652986247c492847926f23b5cb6a8237032e5524c5095bc9daf340476b94e92c0a402c9218fcf242258a46878c8d215d615ea0d97cb30ae52d49bc923b24863f3c90896292c0a53a476b905724565bfac50d543019a58bac4dd7710a92203c01d982f124e1b04c9d86372c064f54c4d960309ca1b5c88598d93142172cba9589ba18e44046fe81572582370cc4d5089a74a31ec619977117564f4c5998aad188e39548448b21124a242448d8907274e2e0448f8a9b2766563c9bc954731323fc46765547adaa551c92250899caa24944848caf1236241c6238c332ee22eac9e98b33155a4b3cb0997112bae3f1ca868f8b2246249c1b78d01274a31ec54d8e7927e65eb4932937921523b5cc4c94e924363bac91d92431f9e4844b1497231ffa323464850a9923e11e4b6a8c5b18ba5284a5181972a9242a48f4807b2c5e095c8445899a74a31ec61997711f8e2eac9e98b33155a4b3cb0997112a1a3e2c8918c472bae395454d8e7927e649944928909195e530c4d7891b120e203c48f8479124e0dbc680803b1dae53a4b02900b24863f3c11b8197242247a4b1481c10396343ca20910f073a4984c54d93d218d48166198c4726f23404bb893d316662eacb02900b24863f3c9089629325a4814c5498989ca33ff47284e55a7a6395445a8f8b1bf24c8c27298ed25bd4c8e7c58c332ee23f1c5d593d316662c7c7a3891d1f6a639cb0997112a1a311caeb93a518f62ab4cb3966326f248bc9918cef195e530c72a91231246241c81792451dae53a4a1c8c33124633bc7ec946524863f3c90896292dee3234bf3543999fe581491f92431f9e4844b148df71a1e34449b4888d07b63ff49fa9438a6475dc448e8f8b1caa58d448f4e55924a3954491891f1212241c7f8513da4ca4ede99a93b6a81748dc648923b2f82502a988d8d92621395648f8c332ee23f1c5d593d316662c7c7a3891d1f6a639cb0997112a1a4e9463d8f8b224624244838caf1bb25eb4b319265191a30cc62393791a0231ec99a94e91dd6395468089252c0a3fc46764e55a47e490c7e792112c52343c90d90aeb13334044928c471866581491f92431f9e4844b1498991bed42be6808925266a53a4b02923f24863f3c90896291bee34449ba936907aa42ba8ddc91d0b16237436085b70822101479a8f0f263e45c47bc902b2376142c72a53a59f1660bc493831906160c249d28923080a637cc818ebca74b60bc184830b1f160c6448f89272ee24e94b1a891d298a103c96098df20e244f29d2c925123e241cc874f8b924e3e2cbb8982f12420c2c4c583470612561448e927924820dbc960840f00762424483917f055e4e927c5d82f12420c2418589271f16247cc178921101e0c2418589272646241c45a8711121226bcca98e9b23321cec157927f20e2573cc8a9388a333) (q (ReplayFast.packedGroup 6 0xec15496f905c6456c6fa92a5048a49fc9149468a2b7103c17482e72df2456c6fa8dc12581560648493d32b021b5c93c8923123a16dc4938f8b055260bc92e914d219224948859893295a53044908927102661ac9b854c192460d8c202902129815606484982f1f16246cbb893d317562ab4cb3892724f23d9c4918363080a33bc6468c331f8e2ccc58f8f47123a3ed4c7396132e2254341549129229a4324a60892118f6448c483955f2d324cd491b8caf29d256047fe8c91209a5b52a60d0f51bae3d6293cc91f24f253044849949124e0d8c2028907123a162c36085b71f160aa4c1783470612262c13f9021286a580493f8f593272204c9fb9167114220dc48489050c12181c92e914d1ff649244928dd72a120e647e89680b293248446e982f27a61b5c4938363080a241c48e858b0d8216dc7c582a924ba4324492910b312652b47bc99490a16625cca7973b2a121be417a902b220e20146fa838b27e249f2a60c9092ee22eac9e98b33163e3d1c48e8fb531ce584cb888c33155a659c82d8f8b124e49e4a60891f120e32347e3950d055244a492e914d219233fc8859847224648b492288dd124a2414c178363080a24742c586c10b6e0aa418a831906360c24810974f286a580493f8dd732725a149fb9167322a0e64c5a883f106e1824303968125fe3b6c7be524598f6557c81793352f324914648989b1dd648ec9218fcf242258a4b918caf1ff9611e4939279080a3e2c490827f2df139469bc93352daa53a46488e50a4f32424bb893d324f21b5c676891f120e32346198fc717562ccc58f8f47123a3ed4c7396132e2254342db89271f160aa4c23912322f231ecb4c8f0f20b23fa4c498f79263e3f8c46e858b124e0aa41b7995b265a3ba481a92e3277e214cb9e96aaa63f33fc98f93d3123a16dc36b98931ef223743608813120a5a7c802890326e2653c2ab88e50df23dbc7ed87fd20554c7e55599672abe4cd491b923b24863f3c90896292c0a32bca744f0faee24f4c48e9847124e3e2c154891f120e49e48bc858b0d8216dc492836f265a3ba4787931f3272445448e85b70d823cd446e86d73276204c482863723761be43788ec32d56390c9bf51159ef2247c492847906de5dc448e86c132762414b0691bb222a3c6c37c8ec31d9e142c7ab973f262d45e648e86c1327658348bc990d1249611ebb893d324f21b5c676891f120e32346198fc717562ccc58f8f47123a3ed4c7396132e22543436085b7124e3e2c154982f124231f41a38caf32765834c86892519fe4164c4998472d32530c91d92431f9e4844b14960529d24cd4aaf8dd92f5949e6484977117564f4c5998b1f1e8e24747da98e72c265c446198aad32ce416c7c58ced120e32347e3950d225249e4891922d255630ccbb88fc717564f4c5998b1f1e8e24747da98e72c265c44a868c8d1f1644a4556996720b633b493c9123245a247c4838927195e530cb2490592992249c0cb990ca99333fc91d92431f9e4844b14960529d24cd4826975aa55731ecaaf9335246e4aac82c94c9120a237448e858b0d8216dc49382a906de656c9968ee92b363c3c98f91712dde21f443d86071ef5532667f923b24863f3c90896292c0a626c81794eea55731ec7c5891b123a162cbb886c127a616dc4938c3316662494680836f1dd24c7c8b8902f0c1a5e64922978d31364aaca255649924a065cc865279aee22eac9e98b33163e3d1c48e8fb531ce584cb888c33155a659c82d8f8b120e3f1ca86912918fa32bc93c90592c92248448f8907124e065cc86564999fe59248179798a4f3248448f8907124e24940cb990ca1572c7c5998dd8ac13311c61993792cc642be99a94e91a0242bcb028d0f2c113e2e4848f8aa11324946808fd928953e2ec1789271f165dc49e990892b0a2474855927918f65324c74892512463f6467793bca15760bc7c5977127a64224ac28927299263a4492836f215631ec40b862f120a240c48384e50a921b4c292990125f660dca5a93bd19da205cbb88549124e2474207803b305e4f4c7f893ad27ae171409c873b1bfa64d4a3593d521154ef6a64977127a6152484499011f16448cac28b211666249cc7489251bb24ef487f862f120a240c483891d195e34046238fc718662eac646987b247a5a64a61923b24863f3c90896292c0a53a499a92b32dc65c44aeb97212f36542423c972b1d0255d2b90d77127a65614c74892506de241448189070a92311c61995d72cc65e6cc758c5b18ba5c848f487952fca1af46f585c52f114ace5a28b472456185c30e92b2a47b311c91e92272e2236a491a96e2a9933e2c891880f2ee24224a6493d3166656145908aad2f3e5d04967891b274e249c48e840f0da618bcc178c471f8e30cc5d58c8d30f63d24b6588b511ea62344918cef24f2515c915890706c631ecb718caf2e222a6ca8695d72a425a6499a94c329d2529449395d32369529699094a525aa51947f8995c9e9332347c591232ee24f4c5998aad2e82246c9d390892b0a2c8448e982f188e249c7e38c33175624946808caf15363d24b88950d2bae4edc6238c332ee22eac9e990892b0a2c84556891b274e2cccba08927305e3e2c492836f15363d24b8895d71f8e543448e8caf1a02448cbcf92cf224e241c8558c7b2d32548499a94e91dd64814a60923b2486) (ReplayFast.packedGroup 6 0x3f34b3850c5aee2617c48f9585124a38fc48e8909322138febb8985f1f163a0c48f86d3135e38fc86293e72aa24c9448189050ffe22bc2f597449c7f26bc407872f1d06247c369862f326a1af436189051c7e269445795510ffe4cdc49a88e91f6652547d385232a563a0c48f86d30c5e4cdc49a8f3d11d21c2c7d998789c7f203c3978e83123e18bc9928e371c7e3eccc4088e91f864d4c7e984e30e163c92862c80f0e5e247c369862f258a1c2c7e990c52e5a17ac2f48fbcb0bf249cc2f99311f1618dcc45891b0a92607ac98d93106c6617c31d960d2ba2622c48d892118fa242436b8ffb321a4bd4a84892519fe5d22c98cf8b3116617cc98863712361524c0f59319212622c48d881312423e2c491985f0c6e18e431d960d0a924f4cc868925318a170cc98909709be399c45a95931f11617eae8977127a6622c7c5985f323e246c48386d70a924b8448e840706c6200415489092afa431c96192f5124a442cbec99351c9a240c4828f1b0d7a5e042c998b2b23f3e2cc2f89232ee2622c48d86d70a924b8448e95d112120aa4abe89251fc6607ac2fd7713116246c36b854925c22474ae8892130be0d8c483890925eb4bd409f991eb0bf5dc47c5892312424f4cc4595d112361b5c2a492e1123a1cbcc578521120e2424c2f8925116a62ac38885c32eed57467c5988b123657443978fbeaba34f4cc4597c9124a2484483990eb1672484c5990c70bfe5744bec588bb1162484bc88f8aaba33c6cbf195d0b117622c2e29477208a4e349d19071318255ec49158c1901e3e2c397988b1f1617042e19045271a51dc9d1907131823e84a2d8909120e617cc6293e7116a1c44ba39291032e1c4445a8ffb2b9e56842f48f88b1834e34a3b8925120e2424c2f54779f161cbc407905528ee1c443a38fd2a8ef24244838925032e6432bdecffb046e01c423397bcb1174e34c458909274641148389476b117622c7c5977127a61cbc40798c1116a1c444848907135e240ca30836332a25834c8699152712164c73f85feb2a31cbc40787111fa61e0445a8905326a1af4ca888e52712164c4438ff123995186397880f0e223f4c3c088b51bf224144918fe328c24a7caa8959d0b121d0c39f995111ae54e2c60c925120e643ac55cfe331894e36c45938d12425dc448e8f8b0b6e1b04c9a86370c72410c4009132a71b5dc47c5891d0b6e622c36099352c1a18ec31b8639271a62ac1b1904331822424c86991519fe5d2463e880122655d26bb88f8b123a16dc36099350c6e18e4ba48cef25da323431d93c12ee24f4c5d5891d2b0a2ccc58f8f471f6a639cb0997112de62ab4cb3950f23916306bb8891d0b6e622c36099352c1a18ec4928909321962ae49198ab318a2494484990ca71b3e2cbb8891d0b6e1b04c9a86370c72410c9c6880f191a3e2cbb8891d0b6e1b04c9a86370c72410c97698c1120a22d438896511fa6415447287810e8a1d0c4038fdcb1835dc47c593d3123a16dc3609935195e18dc31c98c119de5e4463e8b332b0a65a45d58b1f1e8e3ed4c7396132e2237a44918dd92f5a598c7ff94c306c618ec976892521264cd4a749088a71b24844009132b183203c821891d0d8216dcc55858b1d7e415438598c11fa5622ec4589212f223e2a8a8ce8d2c3a5e6ac45cc8d1f165e4463e988b22a24e349d18923080e11841b18347055209fc87a95f71e5236ac7ac91aea2a34e34491846106c633bcc45904522a25dc45d593d30da62ccc36b8aad259e584cb889909302e659ca878909120e59f418491c919fe49fcc8651c9aee24f4c5998f8b25da32bc81799731f16444c39788b5101e1c448e497f92e8e530c8a2933529d2581495c92431f9e4844b14900d080a0aa413f95f4a71b24248a88f8b311641149c693a320e251da9c6cfe31f42516c4df891d25da4e3445191710bbe3e227e3d12924595ef697880ff2f7a597ac8fd91f2e9d51de01d840f068e0aa4be3916d05c651da7c4c72f101e3e248705275891e10a493a58f188460aa4c78559f9666567a89dc54f2275398698a95f6b1173e2c8a887110e5e203c7e9874720a949fe0d3927f2aee622ac2fc42306de6434c2f90c6a6d346249b48e60a2a33e2cbc889251242241cc874e4d923613647269150ac7b4624730ce612c794b6e49397c71bea4b6a7c5cf8b120e24a27c5c9091f163f1cbaf98bb1242249c1b1977127a65604c17958500761b4c31782a932224214ca690c9124a64d4a63910b2fb21674482938f0d7a1b0c2ff8f1b1bea51acbf197c730ea36f44d3910f24c246f2bafc90912463e2c7e39581322249029c7c8f512364e3c8314fc7aee25604ac2891cab0324247c595811f8e5d7cc5d89212a06249c15493d3322243244928dcbb0c60b8cb018e9122655d7e48489231f8e249cac0840f1f160aa4c8889252ebe60bc7c59581124e0aa401d892106160c246e582e331f53f1e484982f1f16249cac0891f05523f1c49197f12192241cb7c4fc7924e56047c5982f0552247c4838fc719da5fc4b7c90c89f8f249cac08f8b12364e8cc1782a9210a64444929771120e41647ac8921224630cc7e38bab27a62ccc55692cf2c265c44a868c7b191a5a646578cff274e2e04a61923b24863f3c90896292c0a53a499a955f2b1e2a6c9d94e51aabe3942b7cc429083a0d8c48d93a3081e))))) (q (q (q (ReplayFast.packedGroup 6 0x4de4a0557ef9b2e366c483892920e236746cd89092f393cbe154902ca7074e0c48c4f279c9216542cd8f26aa2f442c8805383924e4e0c8c395171e5e545c4909791186665c4891880f191a249c9c197713012461c2db8c7b1f6a2dac5998ef7045a067c04b93a7092632bc369917330f64904bf7836f1a0263645bf95e9242e11e458f8ecb1e8e381cbff89071f0e3fc48f48dfb19da42749888e371d9e1f549269023153623a43388dd928b623cc3328f152a6e4ddc80f860b0c0e3b647be8f4b2266481c3af90f11559516e2db945b120624148fa873909c644cca728600b1b3249c9c197713012461ca8b89210b6e124c04b86d330f65fbc680924106de45ccbc88c3332e2448c6468c7b1f6a2dac5998ef7045a311c65798d9124e4e0cbb8980924820dbc8c39517124216dc24986d330f65fbc8b99791186665c48918c8d18f62dac5998ef7033e4e9c6578e3726be5e9487f924d319e4c2c54d8e3f300e488c676969929865824bab95252cee04f4207979d155a4604b2f8ee531a96366b8e8ec32716489c26e969931b2440409e814d163e3dd47a395432b9a381c6fb952521d633b4bff95bb2bae5e6c99a890720393cbe48f92170d6631ec646892122465dc45b5980916663cbc77b9965123e40e45c095e9163e3d1c703930b300e37a4b4c8c472f2230ccaeb819f092632bc8e5837b123e092c490880f191a60242db819f09261f548fd90d7101e248448f87d523f631ec891977116d660245998f2f1dee659481c8b812bd22c7c7a38e072616601c6f49699033e124cbac89072bc9435e49288b521ae53743888905210e47a473288e5213a46dc72e85fea397472c62389212f2230ccaeb8b1f1e8e381c9859123101e32342db8c7b092632bc45a8f11328e55c4b8e87d125fa5e6ca6e986b266a5794c2151cb924a3404a5884792eb243acbcd9335120e3fc48e555e592425e4461989212246311caeb8c7b2f364cd465794e91dd640e47f88ddd2a4a5d5a988c5b71d864e2c26e93111e295fbec469946aa2f241c49393832ee260248c385b72a2e5fbc0cf822d2f2e57940388467012e124cc9f80312fdd64fe838993f26f65a2c1a38d9d029a542470f891f2e3249048b9958b327241ecb469100b27300dc920880f1f5e64e4771841130fa4cac9ac86092c6a4ca415c924d23c63b0c8d88ecf32515fbe0389383012e08b41a3919ea30f249c48e93832ee2461c804819f09265fbc0179071120e4bc2bf7c22d00e20d1c8875187924e4e0cc04891d2bd2247c369813d092624848c397ef293e3ebca458927123a04f4a4f8f7509264f62a45c925251a22d42ce948b267a650ca2d97d51c5647d435b979d275647fc9ff5383920e4e0aa55c22d29554e0e48c9383124e124c48d98cb1f1608b4ae2958d123d3f862498fe09f174e0c493892509263f829c1c92709264e0c7c5836f1d464f14680892709262464bb8819f27063e2c23c836f23d23fc467694551242389c81c8aab259e2cccba08b6b2ffe47e463d891b102e32bc734891b0dae246c272989c9cd31b5cc578e69280216dc5c08c332616487cc039511027a0864acf90b92eae323488e912327ba3d2aa88d8af1f5a246c40b98cb0a92246422f819f09260dbc23c822d09ca5444b399101049a442c20d91412b8e51a40df91c09d472474a9a979ca78b249c249819f27063e2c23c836f23d24274a2a89211fe2656c9e2891d1d46124c9e2891d116a246c27286d7313a47c29e2c91b1d325f3a7c5d7c912494e0e48f8e699236139440b9814a8ab246c40b892728aa249c249819f1cd2246c2728817302939a648f8e69045a2462a2ac4e528aa124c9c197c912495156c0a891e9cd3051c73458f7aabe5e6ca4c97569c6b247c71a98f6a8871c2ca2150979236247c292909728a963e68ff836f31f258e2900c9250a4a247c23c8e0124014a86948938b1d86164c950572daa6e4dda71fd50911ea23bc91289249bcb248c6f28109232160e6c1c8922a79b247c23c9548b2df3fc4912891f2a121b4c9c8996eaadf1f447bc87bb0f7a55bc9e6520fab3e5d5a910c91f20722e045b599092472659491052b5aee22dac48f96b11556642491c996520722e0411698072616632c95a92ceafef5e6cb26961d2fed3726bff8dc8a68714849a1542bac0650aaa4fc91d081e61529e9d3d31231379e6f39052a91b5f84a465027ae22311caeb90272f36527ca9b52219e8648829a3cecf01d24d1a8e8c8af113a47429bbcb6b300e4ddcbd5540f96d6642491c92cf2ffe2ccc48e8b1f1f6a5e7ca0755ffb0aa3dd26fbd5dd26165b145b58df71bb1651648e840f0076460a6fbd3d3166557c691f96a32be237daa1ec463287937966f299449bef48c46fb95ff241d5616c36891ea88306eca2050c586c65d929b4d60526d1480682f9200a8175b54a0552f3829e0f940a692f2a897248c6769375289537766768923188e598c99a94e926f25b546488ffd2dee402c9218ddd1f9d538e48e823700764b1a8b4d62922d237dabbad6a32eea538ac2fd77127a6617c862891f2b0a247471f972d1f164f1449185c522555cb6bb8985f218a247c31786d30b3a5cb43249934a78b247c369862f0b3a5cb43409773278a23d44828e8312063f8c7d098ab21a2410c962945b25f2403c3848f0b0f763f34c4a90149f9b) (ReplayFast.packedGroup 6 0x164c3888881307a656c9ce533383464ccc049806908ce3814a415231a46258f480c921b24ae43b2bb3d4c32ecd5ece91d97b2aecf48ecbb357b3af66490a975d30b25d55646bad97f726f231f47598c46aecf5d9c9214e35a65e4846b149242a863241ca184f419b2e36747a0585fb0be246280cd019242146268c49210a487490c90857f5921246027a5c927120e3d2ab2fc1392cbd551eaa397f49f5300ec7d45185a30a2462a19d43312314a662db9298abff2614aff5611a5525842abcd3d32af142de85b8918a5cf4b9c4934de59bca2462716ce2d1c69511ea238918a7034e04ac84f679ece24627e3cfc72c314bce1f3890725e5477e8ef9304b0d361a475d527584ae49d275bc9071d6d4e161b78907270960d64849834ad4f065c48396a6aee35dc4a6656dbadb64eeaca0d771328138beb4f9331a662249a989cf7529954cc69989313116a13847178e2b1c5a151436b85c32e7a4b5c7b7885b10aa219c77f840f1f9e566a77fceff055256c277fceff100a594a77fc4e110323bfa998ce2d1c56580a989c4e1116a170c36b90ad1c5638b498993312ae93f3e2e3891ca73713749cd572d96d65cb29b4d47526d14c165999419260948469088fce9c435b249b45771aee22462908c9072421431648390c4a6d3241c9b45441920e5102cb7c90732dd512e483944aac7b241cb1e50af920e42ba844c907211137764838ddc9ca3241c7285609920e58229efc90727bd406e483901aad17241cb455019920e4062921c9072485462648391889fe3241c7f8563f920e58fac86c90732194636483918cad83241cb60590f920e643a912c9072449632648398c8af43241cbd04ffb920e3feac1dc9073075389e4838e26ad4b241cb52574f920e5d3a978c90725e153d648394f49fdf241c7f74fb1920e3ec28f4c90723d1564641389289f0f241c7c352a786fa4a9a862d0c512514c8662e972b1ef24c9c99090230ce2564471054f79a1e3444a2e83d5288e53dca839432b2c352fccb095bca06f22d447a9036ae6b3d1c91c99652ffe464cb9a5475adaa5b22c08d2153022659487f923927a62daaa49cc9122463ff2b64cc8d22465b227d4cfa9292651d28c2c0dd01be4612a99c91b2a66247a702ce05235944be207803b328a518c89756e5868e08dcb725907832e0bcc1769906a6af10149ab4eb5b0be2462aadcdc72ab63afa83bc06520ee3ad48f955f198f6311cbf397232be15b7eaa996deaf6f5edc83c535788c65dc49ab994132965cbaad3c36f12461014ad3542b92365a4ca15546fa2164402b2fd65f28de3b947dd540b963e37daab9c8ab2ae53c9e19087d729e61c4c7b5578faf1e23d479354419252247c0cb944123d15a5e6d4976f2d2d43ce8918c8d1e8e4f4c5b592391e9a6594b888de92d32247c81c8b81188e24a448d8aab0a423d0cb1d930b21e6548caf694bf2815369633186650f8153de48e8ec11ed23b3ca7b93ceb07f064cc1f508387825244a19544781be511a6e6d10b218d641e82f8237320e3732b72d6e52105367e6cf8da51b4e37329abc22d07160e3413b93572ed63af2c2ac91b155a4e9c86f5373a6e6249a7a0c9211eb23d029b9c9192ee224247da891d26e6103c09e803b30aa4eb479889232fde1ad4acc8d931b2e0abcb5984e71206241448389af0d6e1accbce98fb312224a48ff910b124a461c8e18f97248e4bdc48d892110265314835914b1e365c0c8e7909d2a7d5fbe48e813d1232103cc2a97ef20e556667da9599101e246448e813d081e0ab439d89af00764f54b5d55999f6a1acc48389290d6e247448c86b5027a00ec20793ad12463cc49b989092b32572c9ec91ff20e2442c49291c31d8e4cf4af4891b2f924bdc6e58920a70347fcacc4e059c0a4e02961cec72c05550e45a892506de025c1168923080a3b34aa195a6ab0b58340cf81972b09532e48c89091b2e366c483892920e25fbc863910b135e24144818bab1d96103c01d94cb2586536421189252ada065cbde892105c6203c3888e911ea23c6c6fa8fef1eaa54248fd963b2606419c8e287d11cbe164c2cc8ec31d7e580c26e952b23cd3d46bc88f50aadb365c6cd892920e2431ca6594d90846490448f54d99b2e366c49490712c1e103c961917f30be532c01d8237218e442c6ce8ecb101e53647ac8df5195e323449094c52ada5e440a9815522664b6c39c954b220e384c1a28921224631ec59992c31252562c5b581972d4e38342208e252a9d38367d891e919da42747068421124a33fc920905921fe44f2706c197220e442c70696f503aa51440558e9d2f72655aaa5c91f0da65654c8e9173296e3b0c7bc954b20da39bc79e54d9901e365c6cd892920e2583c20792c3299600ec863910b1d963fbca848f412f224c0ca6c8c8d224624a4c2f8fef2a12203c599958b16d6442c1a3834527aa32bc63d933b26ea564c55692cf26c23fbc494819708f25d94bd1924119da44f29b0c91f0da652dc9b0533b8e725424407910b26764bf426e8fcb123e47ec3de956f2a5a588299dd509101e442c99d84dd2fba515c492841b08f240c448f8ed50da63a4aa6cc2d529b211e48fd89250e224714ac197bea9b3203c48f86d329b252bc9b092fd09ba3f2c2fd90752fb93f2e36985231f9617da981d50912521f5498197dcb1b35dcc962540ba66a)) (q (ReplayFast.packedGroup 6 0x33b44919123191a24644938caf2f2230cccb8840f30022cccb17891d124e103cc008b33101e2c840cb847923d242747f88ced1246632448c84e50dae57749a895e91d323f8435b970ea6a3617c5b58b211e8e48e4bff86d709ca1524bc88caf101e31ec8918c8d17563724b88969929865824a68987b0a4a5b046ec9933168a2d1c9b393512456187430b9575202623cc7be562f92362ab4b1793a72bd23d0cbcf987b17565ffc91e97112d32530cb048a9b260958be48e8927195e617c5b58b211e8e48e448d8aad2bd23d0c9108bab1b925344aa4d69929865822b53d85f16d62c847a3923932ca203c7a6891d032e11e48f4845f319231ec7f88ced1246448c64696a712324a344938caf2f2230cc20798012f9237e4af4954917564b74b888ebf1bd2618cb4c8aad29863d0ca688ddd32c256f412b962ea51f448c646985f032e24644079587186632bcaf18bab16d6311c4928711251e2494388912312323b24646985f032e203cac3958b18665a9c65795e317562dac623981108c6602cc388fb1218a61aca1e806508ee47ec1858dc126962c7c9d898150fae31ec54d90bf2e225a64aee95d72fee33fc4928c8d30be311c8c981db12362ab49aa93a727b656f472857f7a9a25fdac08c9250e22246440795e312464a34c089429204639246d2978f0f9e1f4c9589935116255cac08c91922463b24646880f2b0e562c61996a7195e60449398237081e00ec09a8f1f2c1e46048998f750856107c79c880515360194bc991a324f63be486f5273b0be065c48c880f2b0e30cc62395e317566044b8895d71d922dac58f92731232203cac38c333022448c64696a7195e577479c5273a2020524a0d92f129a231ecbfb528f923a2c849479273046e373c09a8f472e6a33b4a8b92392e225e3c7a68de92bae5774a6893791d5e5934a61933529d25ecabfbd7f724d93ce62158c472bc62eacb8895d730be2dac81c8b811e7237a4676958b032e534498593791d5e530cbd994e9266a5d6caf694bf1fda31ec11997969d93246440795871866578c5d58caf188e3b2495395e128c6045caef81452762605449197112bae4414880910b085653c4bc78923124a41649468cff19da2c7c8918c8d1232562c0cb96a72bc62eac4079039188e2e047fd963b23f63eb489f966f281652fca91904b2b225102bc7d78f12495106a61933529d25eca7fdcffb288231ec48d9643120e43caaf1c4932955517e389871128bd486e6469334a05f2ccc817518999da5bdcb149188af6733fc492892319da4164bd94dd389ca1b5c7b7564d832e5934bad8c7b1b525dbc6e94e21a9d25b5491d8e20a1874de4b6a8c911ffa430cb918e51247e486caf19242aff332449cc555baab6246a75dd75b2c15617ec2f8ebaa45b48b4bfc91232ac54ccea748fd999de248c4928d011fb25ecab8fcc7d191a3ffaa68c91f17025342babc91f17024dcc92790392ead4bae58f891d2bba3764975566596d6599482f971e9e7b1b4c79e5009924240247ac93331d79534e2ce94d2a943548cbab8bab26e6493a944c9091fe157ae0cb95eaad831f4c47497dcb24f247458f8f471c0e3ed45998dd92a6e649a796c91b155a4e9c7965463923a08dc07f9462a67f4cfc8d1526d995e3234891891932e25434757933529d2430c6239379123e49b49e98caf191a448c48c99712a1a3abc861891f2d825a9c0cb958b101e311c388928908c661ac7f898711f62421c9a58cff00ca370423b87d7217e3944a5094a3206549b64928ff1124633b485750bfa17e511481981f324d94a2648f8197124633b46ee90592942528c6d4976f28ca4a2482f9243281a627aa0dcb1f2bb960569e98b6b163e3d1c91c8ed12ffd4ec69e98b6b163e3d1c91c8ed11b9158aec569871034648927f0ceb516d6248440c8925124e3f845998ef7092658aca37813d123a2c7c7a38e072ffe24646199971033e47a422f98cb0dae26949b98549224631ec6468dd92e5a54dca869699276260dcc0a89a50dae246440b8549306e16dc492892706de442c23a941b018a5532a0dd41b2f9603ac078852524016056c0a85251dea037caa2891f17025d649b689072bc9605636b85b710322494493836f134a442c48c98af302a1524b1397cb123e03ac078819724014ec6249946f027a24742e28925033e489449188193196246436b8fef045a152487b8065280e4e0c6fd93b10ece1dac6ef8ee527aa5decb2f9432a40348048518ee51d82597e7699844a5832494727892706de24642078237007662449608f7528de597a727ce4f124d634ea83822d31a55f1e83897c6b1fb00ec11b89211e8201c41a3900931f93b4658f95dc9c7338e445a8ed11c8238f438885932ee6249c8008ebb124e3c64c1e890930d53c6648c89270b263c6476394e3230a2424c35518592321c44bb989270b263c642028463230a390471e938b23e216dcca394890db6139c7838f5312123fc27a9cf53232e464413b810328d540064918881307a4004ad081972da24b742c3938b1fbe16dcca390cb25423fd4b8b87cf1d7222748e8915d0ea644ca75cc9031d714b762a68ec712322474bc892dd225e2014484993d2f8d44be48e803b046e3b1c887891d046e01ac0e2912ea5bb065c48491e8af8f532cbe354e3923a538c88b51859da23da48c292dcb07b) (q (ReplayFast.packedGroup 6 0x542448f9087251e1f4445a91f0a217249c202836308c63acc15485b70dae2424bef989323d2442cb4f9509295a5a1a7b3ca9b1232246c9d38eb5046e08b45d58aad27b62c7cbfe8cff1246249c1b18b6b1ece40bcb5b97bb2af261ecbf095f9241a2dfc484928eaf7724641169791186633bc6578c8d22462eac75a8b6b046e2c7c7a392392bba5ffcb8891b92a1e3abca618c472f76248c493840506c6252c8ee976329d257c48d297e7257140be48c822d19fe3d9cbc88c3319de32bc64691231536246c9d38eb5046e2eac55693db16d62c7c7a392392bba5ffcb8891b92a1e3abca618c472f76248c493840506c6252c81791dd2ec653a4af896db18f640848d256db923208b475a823717564f6c65796db2d924ae2af8ccaf2ede50dcaf84f67923208b45d58eb516d608dc58f8f4724722a6caee97ff2e2246e448d93a7155a4f6ca878923124e10141b1891d19de32bc75982a922523d9c8179973245a530cafa8c7b22a25d8ca749791186653bcb6492b8abeb2464491827f2bea4692704c919045a2eac75a8b6b046e2c7c7a3923915365774bff97112372246c9d38aad27b6543c49189271c120aa4bc8995e9c13248c493840506c609ec8ca8e091232369cbc891069b4f311cbdd8923124e10146d38da32d7e36a41b1891919de32bc15791a518f648b4b31979129865d8c619923b26d1478e49189272e36478c4848e26ae37123c23a9224a3c7478cb8d92ad92320d144918927080a0d8c4a58463124249c4942827f0616040c8d892ad1eea383c8c7571b9232478c75a8233047252fc491892706c6118c6f2971b292209ec846892304fe31ec75a8b6b123208dc58f8f47247224741168927084a381cbff8bab084637246238b3306c6118c6f28cef195e3c046ec8c332f5a409c9bc955d2daa530c9f194e92d924ae2b8dc91923c60d1475a8923124e0d8c2318de5080a252cb8d8c7b21b24a14846810329c250dc7ac95a706763a12a48c927124610141b184632e0e24248f4571b9232248c11c8233297e478cb8d9491046e247477689231212449a776c5b71232249c49184631dda1014c818233047252fc8f1971b29220d1411b891d1296541c9e794e1006e3b8c75e95a729523b3c48c822d17563ad45b58237163e3d1c91c95dd2ffe5c4464691b9124e248c2318eed036e33bc657979118665434b4c94c32c963ad45b58caf123e534423c80792abe45dcbb183a3266543ee6808e50ac97203c48c8237123a56549c5571b92325c6c75a8923124e0d8c2318de5080a592c87d908d288645b28f1c919046608e4a5f8923124e478c98a8923124e1014b25836321f657dc4908c7b1d6a248c48c892706c6118c6f2944312363da49a0916d923208b45d58eb516d608dc58f8f4724722ab47a197ff2e2246e4493891d19de32bc54d8f0127b630cca87955f2aba530c8b68eb3205e53bcb64976329d24ae28b6ccef195e24641168bab1d6a2dac11b8b1f1e8e48e45568f432ffe5c448dc93db2a1e30ccaaf955d2986311c9bc96d527c653a4b6492b8a24f249c2028363224e45b2a21ceb512462464116892706c6118c6f284052a0e1b5ca2185c52fe9510e484944322da3da489354438a92249c1b186bb121248947f8916d2a12247c39d94430c7a18fcbd35127856e0ae49e752eb963e577448e8dd925d6449ca918fb52d894bae5b592eaa3bf2dacac491df26f24204b6d5231a47e48c2b84d6992e2239426e3d4e9218538b648f891b25f638b4a218dc6a6d34de4a7493689cfb2dfc48f8b331cfa633cb8498e6b09b247c47a97731c5a61347ca9666b09b16dc36b969f3099657e202995eb0bf31ecc2f8b6b188e32346779123166622d42db8ef723e2651c55686d3259e247c5c0996529a24c2c9bc95ed2daa4cd464897c1246e4ae465796c8b07f3a54c1f5169a9d25b2495cccef12465bdc95c91692485443e48c8065221e44ca7dbc92306c63edcc918dcea5334a3494d9298a73722d49cd4dfb86f624946cb8d9d1bf610947cd891f0a4a2dfc5d585491026323448c8eb516d632bc6cd91232c22583c7439117163e53ccac38f471eb261ec76896c1302a241448198352202432491c8c7b1b924c2cb88892319da5a64a6196092a465f449af947302e264049c590b11cb6462c45797329bf71c4c6fd8fef2a1264da88bd60f06f60ab448e9117123a53149e54e8786f63acc743891cac1f583c759960f06f63a1c48e560f92120ab41bd9309057e316c62382c9186665c4913960f1bea3fbc13b89231b364e0c5d5827518f633b41399123195e6054b8895d72f364994a61923d17566054b888caf22464f4c5b58479191a506c48f8b7f1bba61eca46523daf6653a46469334a02701c41a381a303423dd40cb891f12e25adcb788f5904ea3c9c19b5183832e247c0cf8dd10062248403883472c1a467cc36d507046e61b448e4de388ce378a6f3c91d046e04146f391829b3f065c6cf5763a2465d8aabad55f24c948b6646922cae1f5d6c91753519b525dbc78e555da246499276fc251092211d476f4f3d9e7a247aa3acc7b28e94696491827f068e01c423399031eb24694aae9258a21f49848874fb792323edc491509dad6e41c4947562f988e5a8cb8093e329d2519492196292d925bdac00d85f16d62c847a39239123a065cc648c7b1fe2) (ReplayFast.packedGroup 6 0x39d49338f6b0e163cf2a99c1f72f2d418e493890906de247c48d86d7102626bc938936320c654cc3559804abb3249448d92712f96573caec521197566024599500b9a025bdc82c900b24214a8e9519270ae6f2eac58f8aad1e8624747da8eb516d65ff4c99560bac165cdc99a52a3a546631290bd2171b2e5a2abfcd6dd2ff15c8eb91923f2166490ab3dc92705522424abe5839924e60e4b3d5147827a451ab0ad55f2f2230ca9b3cb6b26165284c998b95172e61649b39614b0730ac4a6557c7855224249d197c6abc73ad481c8b6b2e22601c5d5930b1c0e4b3c7a38aab2bd22c7a9cfc927123a518cafd56c3a59e5b0c7a1574f84f60f041cc54e3988e3942938ceb524e22474491892706c62464a1e94e2a4e349c449089232e9e249c1b1939f1d66578c8c99839123d578e938892112325d3c493939f2bc65e446198eb3188e2eac8918c8d18f650b46778eb516d632bc48d8aad274e5adcc848fb724722c7cb9a8f432e223724aeb96992986477c9388921273e249c759892306c660e28efcb7f26162a6cbfe920d23be63dc8b45839921260e4947539f924e5d3c388880f24e224848918c8d18f650b448c89231d6a2dac5998ef7273e2eacbc885b71866617c45a9955121261aac2fcaad30be24649388921273e5e44619997117563ad45b58b331dee3ed4493974f2246323463d8cef195e246c55693a7259e4a14bff9711316e557cb4c9763298653a495c96c929de421c47a9423304d421e9388c7b12424e7cbc88c331232246c9d38927155a4a146578cef22463234cb88bab1d6a2dac5998ef7259e5ffcb8898b72d32530caaf976329d24ae4b6494ef0b6e3ed4ba78711101e421c9a587d1328e1b4cc138a9b1cf1617e9678dc92d3261c4843934b0fa2617cca38da92ede1b4caf5891eb0e32424c35539fae9e248c4938711101e49c4490849330d6421c9a587d10b6e1accca355e3b012578c48d9193123d5d3eba78925121260e64078923124e5a4420289192b160dbcc1c9271124250b49cf98712f6256d4b158d9b00ca415423a983b100a370c84193ef233d5d3e484974eb16f5434bc88c32ae9f3ad45b58b331dee248c492892706de60e493889212246323463d891919de32bc7f8891f16fe5d3c6199971316e2eac92e8c4730f645cc9fa92272d32530c7ec94e9266a5e6caeb9711319e4facbf08da32b4d62de49289231fe2247c493836f08c6067cc5b85b724e2248448c880f1c5a45cccb79543264d5d3e9389791124145a6bb19168a50b49c44908eb31d6a2eac54d9304b2ab16dccaa5271a4e22424491892706c64a140818919068e01c4ba78923124e364cabb97ecae9f3d64c1d974f24b2366c1568f27123d59765b5965d321549c6491891924e2242418583091246249c1b195a503425bc4abb94ecab4b248c48c8eb500e250b4ad2912d124e0d8c231840524e20d1cafb827f06163d648d88f750062382c6db82dca85b2464a838237123a50b44d795849c4732bcb6451e99f2a52baa16c923124e0d8c202942d23d2242471151e9924a242478b4e239232249ca1682a91c46029c0548923080a0d8c119823908c647a470e89231232249c1b1942d08c647a411b8e23123a442c48d98cd2a6138764908f41250a09fcafb810305ba3874b1f934f1b5e0ff2a98c919124e0aa405380a9124610141b18233047254c416a946b0206386c9a795aaa85b24641168bab1d6a2dac11b8b1f1e8e48e47118a9b2bba5ffcb8880a51582029c0548923124e0d8c2318405123a33bc6578c471b9250b44928cff31be4434c8189191c46248c11b891d285a249c05480a7124a637c886809506c64a14081890925e1640e63d9903124e10141568277319a0b4ac81d46b0206640c829827b121247a4ac68c8d2a122ab4bfe91232f22421c9ed9699186644fc74694c32ec653a495c90c32fce5dbcb32510d92362424ac658df924610141b1891912423d04938928504fe0c2c08187111d7a3dd4a358daf31be0b7448d910d0e5e565aa16c9231232249c2028363046608e4b8d942d12423d049568e60a85b24246238919045a2eac75a8b6b046e2c7c7a392391c462a6caee97ff2e225e4461995d7285a203c49189272e3637240528ac1014e02a42028363046608e42318cef195e47a4b528ff1297e247c91694c32c76149455693db26f25d6cbb194e921124ae41d096c92bee434ab1dd509124658ecbee8fd929d25d8cbcd8c7b209264f4a104e239246249c202836308c6388c1568277121247a48ca97072191465648c822d124e388c156892304ee10141b18eb512123d048ca97912aca2b046198c47224636746cb92f118f6118c8f49509191a52140db8de5046e2c7c7a38b6b24723d3448e8bab129633bc657892519fe5634b9a908728ae2a6c55697fd2e2237a43ea87d71f5a57749ed90272d3247ac9bc9763298656f4a228e20a32b2464491892706c6118c7118f411212101413b919523d23874156823304725e44883934f2191388e4918919124e0d8c2318405129608cc11c8e2323c6249448c8237123a248c704910b12125632704c9191d6a478c67f8923124e0d8c2318de5123638247b48f669c4724849388347250a09fcafb830b020646c475e8f751c4655dc01882dd1c1e3864499848f22995636492892706c6118c8f4969f2b1a)))) (q (q (ReplayFast.packedGroup 6 0x381cbff8dd92e595fd62a497f4a65b249c154840526594bae97d891eafeb249c75a97f512324bac249919f278641dcbfa891925d6467c58f8f47045a249c48e85b71d6a1b5c409927116d660245998e07324e247c5bf852526163f841b784e531ea5654c1b90f728a201946ec926727065284154842326be51ccb7698452f5e394c76585970ece5ad27f0d927123e490493853c395564bec907592792324bac83b97f5124e5d84c04919f123a16dc9389927248244c49e1836f08f23f84c8e90f0b24f249cc048eb516d6649a83bd7f512324bac49386d7045a2484038834720ee636c48f9761aec2485ac6dc4e510261494c6d50779d6a249c249919f15564bec907cb1f1e862dac48f8b81207252ac985920ea33f08b401d919f124e124c0cf9339007649c483b80c523425f1c9c15077a0ee249c249819f2672093411f813d0076562c98e836f2e0a389c837979d068a49ea98eca9b124e124c98e819f26720934a5593c900761b5c49297c905525554b22908506f658e49308e9124f60b847d45639a4e22494493849329565f2415498d7270258e409e972916662aac11693731d6a562c5b586b71c9a3de483694512d3e5ab476194191bfe54dcbab5077a5f6247a8cfc92100e20d1c8cf5309924e103c0cb92d12612572484e817b20ee11147b852eb8dae2eac48c97f51026249c9388eb516d64bac8ce89192fea37da975c91d1642518c11b95dd29a214942729241306e4baa6fbc6d71756204c49392711d6a2dac2728df7046e54d4493840f032e204c93892d1026a60644938135081e61a2c0cc92524822424be7871130323c7c8bd817d02f605fc9cb907120ee370422290daaa6b43fca688525248260dca9a92ea9bef3ad45d5927116d65fcca6892411bee204c75a8b6b17565fcca688927032e49c49208479163e3ed4c998dd916660dbca2f86d709ca1494c1b89091f0e464c6de8da530da43da6fbd90f12414bae87b80651eea62428cec6d717562464bfa8813123e2dfc292919d123a2c7c7da92eb1bee2ccca9184e5306e4484c36890921ee01c403291931241448636b852510261394c1b8b97172a1a6489085b70c7e18f432b865b296e634489989051efa397492558d18a4a248403898d1286e3964b67519d923200ec11b891f0a4a1b5cbfa8813124e49c42729241306e43dc8ce806524c264f4c48531da1fe4c74bf957f592325fd448f92fb0182249c938924106de1b7c5bf98cb09ca3ad404b8093121257fcc7e919316665fac96492eb25820ab4a6558fda4e2490475a8f4131fa393c59992eaa327249c9389241315a393c7ba91931bf55fd6c6597f525f6246404b80931212246493892412156249c1b78eb516d60ab47ba939f1c9e54d47da8b3321fe2c7cb6350aba156624449350abafe642ac9389241032e249c1b798c9124211e4a2f902527c237ea855c91d21565eb2bfaceb516d6632ca6889272fea246436b8eb516d6632ca6884e51026249c45a87113032065c493927121fe5fcca198135254e103c3b995ad121245fc6d895c906f605f4a359099256e5d72bfac92506de5fd40cb80cb1be643fabfacaab1e864b3c58f8135084a103cbfa55ff8b6e1714aff9552b197632c5d55433a1fe4b44bf9545d924e55441548eb508ce5b92877d2711a1e3444877945d28664d1c9ad90b6aaa326bcaa88903306649c4920891f032e249438888b5101e1cbc8ec891d114616dc48297911242119c3a787ff0e8e62948708fdb0bb6239443e91cca3b34764bc889210dae58dc48d51d9af222484c19890923b24d3439796372bb1476693881972482247ac19ceb52f222484233892706de60cc8ec89092f422464184830b00e250fcafd51d9af222484c199637032e247cbc8892130664d3497d58919212532cc485833af22248448e983323b24abcb068197123e1b4c48c8f41326a246c40985490a4a3a047e052afa55e4b9a906ceb516d6483490592112bf14abe23c8eb516d62c7c7a392391e9a4abc5568f432ffe2424bc8892108ce5e8418583091c9e503c90e8b33120a240c4d7891f0da62dfc8318c8d24e2247445185b71f6a31f4657911322764e44aa892a312322a6c3a787ff1a0260c479698a52a1e182c303904729025984b4c920b32e65e6c99a94e91dd65c8c91d8ffd24863244b1493bb2ab25812957c91f0da65e4449091d9123a16dc2339271102615249578525121224647ce97a11e820c2c7278e73272261047615063a4e22474451892706de5e44490906508f2418a8ecd7911242249c1b7950923b25424bc88921123a60cc97399351e8224628ecd065123615240cb92fb123d4b9ebc88921124e0dbc83258a5923a629497393f6b26b16dcb06819f032e5bc448f86d3326a541c8ec5841923a228c2db8e3b30825b84973cfaf21995576aae8caf19da4b9aca5d275195e652c6768f571f6a3ad45b5953724e25854bd692412ead3d5eaae92e7a9865eccbb194e8b2970aa475a958b24e2118c1b1994b25ce3d5cbdb9295310d5b0ec1c892712360aa475a8b6b155a642491c96c32ffe57a45d59711237262dc89193a324e232bc6768909231a64446468c7b2d32530cbd994e92ec6585492094d0a60b2eac75a8a9b26094a8e48f9773254560e64938eb506c650f4c1c4e6d86de5eca739c91f0a4a1b5cc798e731cda) (q (ReplayFast.packedGroup 6 0x51ccaa88c332fea32bcb6494ef321e31eaa39ccaf15363404aa88c332fea5e6475a8b6b16663bdc96797ff2e22416cb27976329d265c4a86922f1dd65c8c2db8fb5101e4e9c48f8b7f0da651cc71b8e3b2e5655c4c2296c92dba439cb518b97188e197c33090c0a8e7554461997f52f323ed454d93a716662dfc48f8eb516d632bcc3d96c928e6388ac9ad55118665fd4bcc8eb516d62ccc77b92cf2ffe5c4482d964f32e254349178caf18fa53bcbaa94e91dd624840388f41163e247454d93a7124e64d464697432fea554461994ef19223ed49d38eb5195e3ff49cc8c9d193e49dc98d87e11e661f9c714965d1d6a01c423393a7124e5544ac58c3324e22dac81c927521ce40cc5c08e1724820c4cc95565d923e2dfcb2e5743ae8648c41b7890931915d0e657955118665fd4bcc8eb516d62ccc77b92cf2ffe5c4482d964f29de5d54a7499712a1a48bc7759743068e49c448f8b7f248245cc9288fb5124e554461992711d6a2dac873935f27d63cec87594a7265e46246dc8c46a4a3494492a8c9d193e52a48a287e721d662fc9cd8d0127bd48c667f9722ae8749c4ba192311a02416471a58bf924e0dbcaa8834708ce49c4875932f2312101413f8db9078662fa711d0e72db95c06891955118665fd4bcc8fb5274e49c475a8b6b195e33fc920891f170240e490d90e729d23bacb808e232e455c2eaa88c3332e23ad45b58b331dee2ab496797ff2e225434bfa9271195e58dc4908c7b2246557c932970b2ede526482c98d92d86311c72b8eb52aa258dc63d97f518662dac5998ef7155a4b3cbff97112abe65c4a86892122464994b85892729326364b618c47207249c494698591b423b34407942315364e9c1b7995b08f26234c13903725ba4b1493890592fea5544619937916423ad45b58b331dee4b3cbff97112abe448c6578c8d2ec653a4775924d1702551cb3b94932bf24cbcbba96b89caf33fc6468e50b11b1c4445a927111ea1674c468e56a9335c2cbb78eb52aa258dc4908c7b2fea30cc5b58b331dee2ab496797ff2e22557ccb8950d2246499465789251a02526449382a9121255f2a4ccc4726f25b54baa94e91dd65b24b91570b9d6a5544b1b892118f65fd46198b6b16663bdc55692cf2ffe5c44aaf99712a1a448c932892724e25c2c9f590392932568c48f98d92482493c62382a9121255f2927cd012fea55446198eb516d62ccc77b8aad259e5ffcb889123195e3234728570b9d6a5544b1b892118f65fd46198b6b16663bdc55692cf2ffe5c44aaf99712a1a448c9328a9b274e32bcb858eb52aa2249c9279637124231ecbfa8c3316d62ccc77b8aad259e5ffcb88955f32e254348919265081e49c465796c326260dbc9d78eb5046e118c085974f2bd54ebe67694c3275e3ad4aa8963718f65fd46198b6b16663bdc55692cf2ffe5c44aaf99712a1a24848919265195e530cb61931308f2249c1b78c4726f2065c590880f15364e9cac5927120b24a34cad8d9f08b24d1438888b524e24164bfa95511866311c9bc8eb5195e23d42ce988d307a21e4b8e887f2c5e48aca0b534597024f34b3b92dd2bf24b14b179345091e65829a2c8b5124e0dbc93893452d4d367e93890592fea554461996c3188e4de475a8197046e508c54d8aad16d632bc6cf93512c5e57e4a0b95892e0662345c053af991a5822b85cb7f2cee57e4a77975529d23bacc6c8d012d925c8ac6cd271251a6364b8556b9a4864944b5c9628a49b22d493893458da623d49a2983d24994c4e75a9551124e518cbfa8c332abe65c4a86955d287a4c4c9d7524fa49e3ad4aa8963718f65fd46198b6b16663bdc55692cf2ffe5c44aaf99712a1a24848919265195e53bcbaa94e91dd64c8475a95512c6e31ecbfa8c3316d62ccc77b8aad259e5ffcb88955f32e25434490912324ca32bca77975529d23bac2db90372e163404b649722a64333fcb649722ae17247c93888b52e1540de75a95512c6e31ecbfa8c3316d62ccc77b8aad259e5ffcb88955f32e25434490912324ca32bca77975529d23bac0cb85b7101e49c465796c92e46340482c88b5265e2424cb7d96f2311493e75a85b71f6a5544b1b8c7b2fea30cc5b58b331dee2ab496797ff2e22557ccb8950d1242448c932880f284657e4c13924f0da645cc5bf96c3188e40dc68097f52aa230ccaaf9123101e32bc64697632642371a963c03b1d6a08dc493943d258d402e80590c2a45f48bcb8f50099d6a24847a0834720115fd675a8b6b2fea483c5908f432072451c5d5952312322a6c8744f43afea2ab49078b211e863ad448f8b7f2ffa5fd49078b211d6a2eacc7593731666246454d8f2caffb5ff49b35147924e5fd448d920f123a124c8a358eba41e63ac48e97f51236249c5d598cb0926093c99c520fa41e5fd49829736a5e3249c1b79103315a05249785305a41e2eacbfa892724e23ad45b5840f260a04d448c8a9b30aa5344c349240a847508c48c5305afea2ab4907891b12324e9c982520f924e124c7da97f5123649c475a8b6b241e246454d822d30121b4cc2a85b7166639e47969537163e57a401d8b7f29424d7c9c0938324823a648875381924e124c93882a9276a249447a938131ae534a907c91f124e124cbfa8aad12363ad448c95e9241d52ae75a8b6b124e124ca558b331dee4dcc48e8b1f1e8e) (ReplayFast.packedGroup 6 0x643c49254499d6a119c48f9449068e4fd4c3f990f307f554461999712a1a5fd4aaf8fff195e4cd4a748eeb1d6a249c67f90c32f6660fc623546b9d325c2c2a49183191a248475b84e52aa20d1c75a84671e8231f436b8c3332e22dac5998ef72fea249c9388caf012a0334065946b2012518c58f85b71e8e381cbff97112a1a557c7ff98671d323d04a3580952012024cb858549230624844849172b0cf247cc339449124a33fc82c9395116a4fd4c3f94e7266a394477294e91dd6311c85099019d2a5eca8b9c92728c645cc2a499010a4a16dc83884670dae204c93893631f3a5f7473a97af1d864e2ca378e531bae43349fb51839e820684a3591829d333234484970b0dae3a642db943309ca4aecc488e392246152475a8b6b16663bdc87f97ff1fe21494c80917330f65b04481890521613fc6aa88c3332e25fd44939271195e247c5c08197321a3fc4af18c7b19da5434aa4543392123ad45b58b331dee38e4a1997ff124e554474c8fb5312234041b791232b1630cccb897f5195e431c58f90ad045a025c76f8c8d205a49848778dd92e5a3cbc78b925d25e633b463d8f4aa05b249c85695511c720dbcb8588131e2e0aa481692f318f649746768f9f191a3a6486398911a02448c61999712fea49c4657876321fa5dec48f94b121d652ac7a550adae1638e4493842305523a642db989106de1b5c856955118665fd475a8b6b16663bdcb8585491c7250ccbff8bab2e22416ccb8950d265a33b474c90c7225216dcc488d010dae49c465787fd100654945d58b332e1638e48638b1f1bb215249968ced195e5fd475a8b6b1dee50ccbff97112aa230cc89199712a1a065c493990d18f655d4a6198272abe200cc488d0124e2640448294b52476490cb1496052ec653a2c13d7f52aa230cc75a8b6b16663bdc71c94332ffe5c440cb8927321a31ecaaf8e991f6a62446808caf304e5d8ca7794e92d925c8aa92c91f16fe549427292bb32022414a5a94812bf25e64b2797632e1e5d9a856cf9f09ca1d8c3b390fd215a55c4b6f85fb123e3e0c772860d032e11e48a08e012f1a417a87ec5250a9224144818f9f0b6e1b5c27292bb320245cc3b190fd1f91431e493842305520dbc8634e99924e38e41b7891d1d320aa42118909218d3a6648e803b046e249ca31995b1212247474c970b188e2c847a39551124e3ad4c488e3906de448c619997116d62ccc77b97f524e232bcaa990c71b9a564cbec92c7191a6004676891f30f639f4b1b971118f64864a8695752ff65822cadc9270e76443c7ba58919c725c2c4938909312224249388e3932b6249c1b7970b0dae16dc6e98ee93126497484f8f792d3e401481a98970aae21947e25891923a6444be798632c061cec76398909c735c2c272970b124a38e46e985b70dae3dbc306978d120a240c36b85b71ede181cbf1860b0c0a5834c4985491026554493891312d2622d4388928d31b238bc7c18ebf23f61484b1698f30f9a417c4728ed32161374e36b85b7312624142a4881309ca5a4c9ca88b50e22374cc3b8f790ee6148448198f30f9a3ab4b4e560dac1a065c9724e399c722474af48bab124a554461999711d6a2dac5998ef72fea49c492098d932ca065ca2e971118f65434aaf98392ab938e6492970b0a921b5c40984e530c622d438898770ee6148471c98f31cb63de480255e9abd22474492970b0dae49c49c195e9124e124c4929551186665c4bfa927105525e546ff97612d6231ec0a693572956557ca86955c9bff5c2c48f8dff30994e0e9c197cf2d264b0aaf4c927124a57a4c6c5431aaa244a449384932fea30cc9388caf24ba430c6768d012dee4164a18570bae163a6448e8b1f2e163adc49085b7224631ec40789271756124c0cf93731d6a2dac5998ef7155a4b3cbff9551186665c4bfa8caf2f3e5cb4a86955f24ca602c646976329d2632cb858eb71d6a2dac5998ef7155a4b3cbff8bab26e65e7cb968921246216dc49393a731b2493481c8b8115364832918d55118665fd482d99712a1a3adc4908c7b195e5e64b27922f29de5d54a748eeb24623adc49085b7101e249c5d58493033e49c465796c92036340482c88b5265e65ba918d6c92461632e68098cb19da613c7f89225188e247ca8490c322e65cac99358cb9a0231ecbfa95511866557ccb8950d1242448c9328caf31962eacbb194e91dd6323411689272b1649c47a596091a1e34449da8edf1dea2264a5c90f729ee43aca2887d52e7d3a665d5822d124e124c938803b2bd2247c9208e99276a443c9c1580bae163adc63d97f52aa230cc75a8b6b16663bdc55692cf2ffe2eac9b9979f2e5a557ccb8950d1242448c93289270926067c9388caf124a33fcaae905931b2118cc0599412b7a3234ca594e29d6f2eac493849324e25d8448f92411d6e0c241859383280e0aa4816570b955a2ccc75a970b123a2c7c7da9417326a554461997f52e1624747da8eb516662c7ca0b979916d63bdc55692cf2ffe5c4482d964f32e254349178caf28e649c45998aad15365c2c48e8b1f1f6a3ad4a0b955118665fd4bcc8b6b1dee4b3cbff971120b6593ccb8950d245e5c04cad9123274e32bc2db98d92072486ca748eeb1c4622d4c8e988c9c472e04711927120b232bc8c489091fe1462667694652d924622a39c9251a025d8ca748eeb2e46))) (q (ReplayFast.packedGroup 6 0x5434aba8caf2abe5d8ca748eeb123649c482c969f28ca490cb1496f72d925b5473b971ca8573404b04912921854d0e48d934328554a266fc8e99124a4a249754df99d32152448d50659d32246c2a489211d32246c409892724e24194b0686d71bf23a6448d90652c1a374448c8eb51242119c40989272aa25b9474c891b20ca583448c892110263ad4c3185251dfa3e542ce88f5295e425cabf98d32a65618ec31955122523a6448d90652c1a248448c8347186665c463e8c8d15565fd44938eb5195e247ca2e8b1f2442557c916979730c63a6448d90652c1a49c449089092b9d5e5ebcb85b720ca241474c891b0dae246440992712a0e634c48489031e82327464f91450fce4e84ab396fb1cc61efc3de929b28a53d06aa88c332fea2464cb8922d18fa557c6e88921068e3d042338c8d124e32bc99a94e91dd65ecc736983f080a51e4b1f5797af2e378c74a987f19da4cd4a6194e92f655b9648e96e5123e4b9477e91e89bf35f3c6fc84e525f622d438897cb0e6e5504aad891f2c0e4a4494d85992b822424c865863a0ca2484c31990f123d618e74c891b10263e542ce88f5321e425a832ce991242249497d990f123d374648c89211d32246c493873b05520abcbe78dd125f6249448f836f08f24192946ce991236152436b955124e21394be5928d30c64cc4aa08ebea5a34b4448e4e999d32249c48c995b124e3a6448c980917563234bfa9551186649c475a8b6b195e40248918eb3188e4de48098c7b242a4274920836f084a3a2458f8ed11e8e48e4bff8dc92e225a64baa961529d23bacbb98c8d2012448c8098c7b213a249c74c891930123accaa8927124820dbc90a8e891da23ad45b58bab163e3d1c91c8dc92d3232bc61997f52ffe5c44baa94e91dd6065c129811d08f23754a2f8f6b0faa47f46ee89092f615dcebb990af19da1014bef595b923a518c2078237007604d4cad91ed02de57244ca93caaee749c46fc97732531427690a901318f6249c74c891930124024759880f188e448c5d59551186665c464697f524e23ad45b58caf123e065c129909d06de3a249e68df3023a11e458f8fad00f65a5ca2f8f470f821f2491392390faa5a64cb290eb2e225d5472894e91dd63404c388ddca13b3a6448f82531d6a065c90a901318f6249c48c980920123acc6239123175655446199971191a5fd49388b6b195e249467f890920b24274947809300fa63e49848f9927ea2c7c91397352e11485680989271d322464c0490091d66448c5d59551186665c464697f51d6a2dac657921524724aa448f99652e225434baa8eaf29d23bac73696b7124e32bcaa88c332fea404c74c891930122eac75a8b6b20123acc90a923925526594b88975529d23234cb8950d22463abc7758e6d123e5e0c7648f74ad6f242494752a9923249c492092a9124e3a6448c980920123acc93892411d6a2dac90a92392aa25adc15696f1202631ec62391231756562c64697f5186632bcbf997ff1b925c44b4c97552c2a53a47758909135e389c72798ad1d8e4154119971b1bf24a62b8dd7f52aa230cc9bc892724e232bc68090af218633b4b8d94bea0ab55444938e9912324024759873b101e41549308093288e019476382ad202631ec62391230b6e3234bfa8c3324e232bc887985d30a60ad4ad1967518b64a6487d52a99d3208dc01d92a932b5404e493891920123a648098f591212119c4938e992d6e49c4bd094f52482411448f4f59924e24648048e9920263accb5b830b1eb241c449392711d92247c920890925e13b264848ec8a01324644908f41124e3a64b5b8dd1201252a4154842d008e6034a18891eb01b0d1c0388467124e3a642db96b724e2094c8229071301a3af4949917d022e3ebc0c0860d314a458c01e981aa9533ad45b595511232249c74c96b720122c7c7a3923912420d1c7a08c7d30122eac6199971191a5fd46578c4726f252a48478919124e3a64b5b89211ba249c4920890925e1423e48f996504a64114b88980d1d7a423ca86905b2abe46cc676922f2c1656f4a6194e91bba5eccb488c9d325600dc6dd8313262d5a46bfa89272aa230cc65791b32d2256f498c8ddca9532464a548eb516d655444938e992d6e402458f8f47247224846e88f4118fa60245d58c8d2fea30cc65795dd2ffe3724b8896992abe4cd4a748eeb2862247c96c904508f2423cbd95431a4e2490448492f09cdb0d8c7364e999d322462916d50d20b648b2baac92118f6557cbb15475a8ea2482c78d8f1124d5c2eaa8912922465c2c65797f518664de4b6a955f2eaa53a47758c8d2d9250c2b85ccaf2fea554461993792daa557cbaa94e919fe32348614e99aaa23a6449083471d6a01c42338f4118fa5c2c2a48c3332e22dac5998ef72fea249c6578eb723063234a358d991ffe3664a358e992e1615242728921068e01c47a086d71026249c9388525248260dc1b7890929c258fa7ffc91f32ca4114b888ebd1eea5434aaf80311ffe508467694c3223e1b5c4939271195e16dc484990d124a573cbd998932a35447e48e8237223e641478e551baa3653a26ccce992e1615248c189211d6a01c42338d991b2a50fc703890922e5381e74c89211d6e3ad45b58b331dee249ca31846700e250fc58f8f471c0e5ffcb88970b0a92460c64684e518fa1b5c48f9449272a) (q (ReplayFast.packedGroup 5 0x3a64a0792fb123e065c48d881320ca3acc946892509ca11e48518d012aa230ccbfa961d123265c45b58aab321248e4cb2903917024b3c9859807245a2ccc6239123191a249c9388caf1f6a2424c88925d321a2c7c6768c7b2eaa530caaf94e9153642bca2597992e4e586ab3dd67b12393ace6239065124e3acc968540f9bf23a64a0798af281e41944938eb325a162be97d98af123e3eb40cb928f304205d44849102a51f3a6448d9065315e148428d86d71bf24bec48f8813124e2494484928f2f9e22d438896032c0e1664b68540f9232503c75a8b6b1d322aacc8492391e9a554461992cf2ffe487cbfa93791bf241948918c8d2f3e2eacb88950d20b63f1ca3197c92aa20d1c75a807108ce247401d8237124e103c6468e99195e44a415498bb1d7651b4c5394e91dd6641c73697b3123e63c48aa81a31bce4cfabe4d7c925f62494c87891ea8c73ad474c95512f3e503c48e8237124e518c207891b2c1233b423192c72512042ca1e960d2f9265147ba9519220d58268329123191a3ad45b58e991556642491c8f4d2aa230cc96797ff243e2eacb88950d2fea416c7e38caf2eaa53a47758c7b26f249c4b04912928ea402ab04ceb516d63a64555990924724b3cbff8bab2e2241948918c8d2fea55449388caf2f925822bcfd551281e247401d8eb5124e518c5998e9915562c84bcf840f16d6642491c8f4d18664b3cbff921f20ca448c64697f524e232bc9b997e9324a56a4a9b8ced2f56543482d8fc729865c2c493955100e20d1cb5494f8ae1731ecb8597c92c11503e74c891b0dae2464a078df91d324beaa07d551281e55d463d83471d6a01c48329123191a2dac74c8aab321248e47a68c33259e5ffc90f950d2fea416c7e38caf26f24d0c8948ebb29d23bac2338927123e5174bb893853201517674c8aab1d6a2dac5c0940f2aea31ec9a1891f032e5174acf903920ca448c646990924723d34aa88c33259e5ffc90f950d2fea416c7e38caf26f244a475d94e91dd62eacafc96a32ff25c8cc878cfea6873ad45b58e991556642491c92cf2ffe37e48329123191a24649a192fb124a24247f8540f9d6a2dac74c8aab321248e496797ff1bf2249cb88940f175604f448c849325f64ad2abaceb516d63a64555990924723d34aa88c33259e5ffc90f8df920ca448c64697f5124e32bca86955f2aea5d8ca748eeb1cda50ac676840525124d0c89490c319fe242478b542bafea4194891955118663ad45b58e991556642491c8f4d259e5ffc90f950d2aea32bcaaf976329d23bac9bc8c8d24e250acbfa9065224655446198eb516d63a64555990924723d3496797ff243e) (ReplayFast.packedGroup 0 0x125f281e3acc8328c47251a2494b3d8eb51bf2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008848000080080001000000000000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008848000080080001000000000000000044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008848000080080001000000000000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 156, 175, 187, 207, 210, 215, 219, 234, 251] 0x800040008848000080080001000000000000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
