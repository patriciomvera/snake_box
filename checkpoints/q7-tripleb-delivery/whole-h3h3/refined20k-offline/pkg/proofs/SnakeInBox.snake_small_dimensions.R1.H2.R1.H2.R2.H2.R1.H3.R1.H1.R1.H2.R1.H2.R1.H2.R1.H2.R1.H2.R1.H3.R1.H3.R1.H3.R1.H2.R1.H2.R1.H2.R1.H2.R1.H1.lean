import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbcd722e2)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e27c4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12c828)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc39857) (leaf 0x142854))) (.fork (.fork (leaf 0xba13425845) (leaf 0x12589a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10d613266)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61d439853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x103145) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x16e27c4b893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x130830)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x128820)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de39c678c7)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11762744c)) (leaf 0x1ea3746a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xc4581300)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x4f01e)) (.fork (leaf 0x16626c49883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021e42c839) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdfdb836e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1422744c821) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x111e1c436)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x123816)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13623445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xeadce252)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11a804)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11f637270)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc35867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023f478881)) (.fork (leaf 0x1a224446889) (leaf 0x14b866))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x12d8aa)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3945686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdd5b324a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10fe18268)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61cc29833) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x122814)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff3fc)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18628c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc728e3)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11b62f26e)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da39471865)) (.fork (leaf 0x1021c437851) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc7d8830e)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfe5f525e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10a17b) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe2dbe24e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x17a2ec568ab)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114e2226a)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1d439835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xde1ac1782b)) (.fork (leaf 0x17627c4d88b) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2744888d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xeedd63aa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb7d68236)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12363f272)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6689d)) (.fork (leaf 0xda1ac3284d) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19e27c4780f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf4de2258)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdc5b124a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10e615266)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3a473867)) (.fork (leaf 0x1e61dc39853) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcdd94242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4b817) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1025fd3f8)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc658523e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xfc5f13e0)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1da394568a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x113e2026a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd55a3246)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10960b264)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xecdd2254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb5d64234)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12163b272)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc35867) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x85)) (.fork (leaf 0x1a625449883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xdedb624c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x110e1a432)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61cc31853) (leaf 0x140850))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd1d9c244)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22e44c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105603262)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15226444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1298a2)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb1d5c2b6)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1388c0)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3a472865)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc9d8c240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e638c59873)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe3dc024e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13683c)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d432835) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4d893) (leaf 0x154878))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x133836)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf0dda256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb9d6c236)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b43584d) (leaf 0x13b846))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf3de0258)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc33857) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda19422825) (leaf 0x10de14266)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61dc39833) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x121892)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043c861) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe5dc4250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c668cb)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x11f80e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5d03a)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1101a1) (leaf 0x2bb))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1358ba)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd45a1246)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762744d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1328b4)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19623c45883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a824)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb4d62234)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x139842)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10413f) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c460881)) (.fork (leaf 0x1a22c448889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf7de825a)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x12681c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110619430)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd0d9a244)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722644a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe7dc838e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb0d5a2b2)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11c63126e)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021c434851) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x120810)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x104159) (leaf 0xfedf63ea)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021f43d83d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11562326a)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ae0e264)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12b8a6)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb8d6a236)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13a8c4)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc78881)) (.fork (leaf 0x14224447889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf5de4258)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xda1ac32863)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x134838)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c53867)) (.fork (leaf 0xf61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xced96242)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x19222424809)) (.fork (leaf 0x1422644b889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x102dfe3fa)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14624c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc638a)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be36c6b8d3)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x108a0f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc758723e)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x73066)) (.fork (leaf 0x1aa25449815) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12f82e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10317b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12789e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1de39c578a7)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11462126a)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21d439835) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4346)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x17627c4d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x109e0c264)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xeddd4254)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb6d66234)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12263d272)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x87)) (.fork (leaf 0x16625c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e82c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e434859) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdf5b736c)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c4c821) (leaf 0x2b3))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11161b434)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd259d338)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4e89b) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1922a444809) (leaf 0x1478de))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe9dcc252)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11e635270)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xcad8e240)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2644b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3785f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe45c124e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba354668c5)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x116e2626c)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a472869)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe15c27847)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10ce12266)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf1ddc256)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbbd702de)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x125e44274)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b435865) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x110a1f)) (.fork (leaf 0x19e27c4788b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12c8a8)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10d613424)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61dc39853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x121812)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043e841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1288a0)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1a233c668cb)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xc4d82302)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x5702e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c868))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe05b924c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13583a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd212422809) (leaf 0x123896)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62744d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x107607262)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15623c45883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeb5cf252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb4561234)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11fe38270)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x13c848))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023e478881)) (.fork (leaf 0x1a228448889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf75e725a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c440871)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110619268)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e61ec39853) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x122894)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422644a889) (leaf 0x150870))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13224444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc8250)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc738e3)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11be3026e)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea39471865)) (.fork (leaf 0x1021c436851) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc8589310)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2644a815) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xfedf625e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021f43d85d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x17e2ec578ab)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e22442)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc32835) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19a2b44888d) (leaf 0x149862))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12b826)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb8569236)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x13a844)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1da1b435865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xf55e3258)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdc5b1360)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd219c32863)) (.fork (leaf 0x13e25c4781f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10e615428)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xce595242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15222414809)) (.fork (leaf 0x13225c4a889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe260)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x18622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1378be)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x72064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfcdf225c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x144858))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12781e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2043e)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439865) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xea1941a825)) (.fork (leaf 0x1762744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b414)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15a2444688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xed5d3254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb6565234)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x121e3c272)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f23c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7)) (.fork (leaf 0x13625c49883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf95eb25a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e43a859) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdf5b724c)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3345688d)) (.fork (leaf 0x14227c4e821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11161b268)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61cc29833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd1d9c336)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e2744d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04262)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe95cb252)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb255d2b8)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11de34270)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61d439853) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xca58d240)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10f195) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e634c59873)) (.fork (leaf 0x1021fc3d83f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1368bc)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1d432835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10c611266)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x19e2444788b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf15db256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xba56d236)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf45e1258)) (leaf 0x19231c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdbdb035e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227c4d897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x10de14426)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13666527e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xcd593242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd260)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12622c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe65c5250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c678cb)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x118e2a26c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11f88e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6604c)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c4f89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11361f26a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd4da2246)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1422741081d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0x108e0a264)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1962ac45883) (leaf 0x148860))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb5563234)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1398c2)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 32 1 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10813f) (leaf 0x11e88c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5)) (.fork (leaf 0x12e25449883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf85e925a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12689c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110e1a268)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe618c29833) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b22644a889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1318b2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x129822)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb155b2b4)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x138840)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021c434831) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x120890)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a815) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xff5f725e)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1e638c69873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x115623444)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c54869)) (.fork (leaf 0x1ea1d439835) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b627c4d81b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ae0e41a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2744680d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf05d9256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb956b236)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124e42274)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1da1b43584d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc05792f0)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023fc60881)) (.fork (leaf 0x16224447889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12d82a)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdcdb2362)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1cc32863)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1348b8)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec39863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcf597242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xba1340e80d)) (.fork (leaf 0x1722644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1035ff260)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x18624c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe75c7250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11ae2e26e)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c437869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc758730c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12f8ae)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x104a07) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1622bc568ab)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114621440)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x141852))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd65a5348)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1b627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee5d53a8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x11b806)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x122e3e272)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1de1bc35867) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc3d802fe)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x4e01c)) (.fork (leaf 0x1a625c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfadee25c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e434839) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdfdb824c)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c48821) (leaf 0x2b5))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x111e1c268)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd2d9e33a)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11e23445883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb355f2bc)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11ee36270)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc31853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcb58f240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1005f93f0)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3783f) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe45c1380)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3946a8c5)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11762726c)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc39867) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12581a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde19c27847)) (.fork (leaf 0x1422744d895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10ce12422)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf25dd256)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbc5712e0)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x126645274)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2574490439791ea0e5a1e4c6210c4a24f21ddcd23078a34921dac9270e76270c39c43b19af2082c6bd43a990121cac1c343a58ca619440e24399860a22f21cbc5cb0cdd0e2e1a0892482ff05fc491438790321fca1bfc611135e184a1bec77d0efe24f21bcc71512590dbe498819506dd0d0648f86b906810dbe239846486d70ed44c083b686a317cc2fd8240869f1b3c352434d8f5a07121a5c64b12610d2610584a2868f118449843458dde1cea1a0c91f1012160219ac35507f509be137826b037d0cce1c6839501320f040e3430f924604c420e817485f309cc17c430b9246171c308417982f2248a184c009113623a448543078ee627043bb4305905a20bc0e243018f021dec0ea42ff91da24c217ec35708d10bee40087fd12790be613881be85eb248c30d89ad0c290bc607480eb038d0bbe22e82eb85ca0b8c0df42458f260912173c2bd0586071a15ccd9b1b5508b61168bf0856708b45f742b1845a2fb2157c22d17d50a7e1168be88427084c586429784262c2a14ac21316110a4e1098b068523084c5824217842e2bfa146c21715f90a2610b8afa850f085c57c4285842e2bda10dc21b15c509fe10d8ae084d3086c56f426784362b72132c21b15b5098e0058ad2845708ac53d4261845629e212fc22b14ed09761158a7482c3058452c42238446292212dc223148d08961128a3a8433089451c42159456085410c8a1c84b3085450c42578fe2271c3fa424984da0ffa123c7a7048b204c3f742419246186c4ce8618847f170430c423d83b614ac3cf852284670384490422f980a1c54603422d97ca00045f3417582ea248a114c79d1251015e49382a500ae0ab2110ca5114a6087e29b892884372b5c0ee8ad8842f2bcc57a81338b9a248c09985cf1259084e58082031605083e5618ac1152a259c54b400b9502002c10e822b157a083c5358a7b151a002c1158161157a083c55f8aa3154a2a5454b8a8914f208b4534420f955a2aac530895f14c5002e1178233045629f410e8a6f0452297c1118a4f0442084c10b821b043e083c0058da91b4e277a005c00b13d9083e10789fa843f087c502421b8436284a10bc2171445084e1098a3284430884520423395222a02117c22b043a05845538aa9152a2a5c5408a8d14f629b4116ca5914a225645294215842a281c0ec8a08842b0854505422b94e207ac539421d82c208a452e4161845608b410e8219042a28b45178a271436287450b8a0b02c22822116c225147908ae1118a4a845308a41128221147d08a61118a4c844b28d40018a368447290c0ed8a448443084c10e8a308427085c1098a20842f086c10b8a108437087c10d8a02843f087c1108da71b4a2772110c00b13d5087e10789f8843b084c10c8a1e8427085c1098a0e842f086c10b8a008437086c10e8da51b46276a10ec00b13d1086e10789f68433084c10a8a0c8427085c10989fe842f085c10c8da31b42276210cc00b13cd085e10789f4842b084c4fe8215042e367c6ce89d4842f002c4f14215841e27c2109c213042a36846cf89d6842b002c4f2421393e6083e48d89ee8017245c4f0400980122664005420d8012265c005420b8012265400542078012264c0054205801226240054007801225e40054005800a25340034203800a252c00341eb800a25240034003800a251c00340018002251400141dd8002250c00141db8002250400141d9800224fc00141d5923a246449c41c79236245c49b41c59232247449a41bf922e246c49941bd8016243c00441b79212002a0dac71f000d06ce38d8006835f1c5c00341ad8dca000a0d3c5d1000d06962a880068343153c003418f8a9a001a0c5c54b000d060628f800282ef147400141738a32000a0b8c517000505be28a800682d3144c00341678a22001a0b2c4e70005058e272800282c3137c001415f800e1374002415d800e136c0024153800e13640024151800e135c002414f800e13540024147800e134c00241458006134400041438006133c000414180061334000413f8006132c000413d80061324000413b8006131c0004139801213140054137896a002209ac4a1001104a624f800882471274004411589360022089c4370011044621a8008821b10bc00440ff86a2002207ec34b001103ee1a4800881f309a400240f584ce0012079c2650009036e131800481b3098400240d784be001206ac25d0009034e12d8004817f096400240bd84ae001205ac22d000102be1158000815b08a400040ab844a0022054c2230011029e1108008813f087c004409d8432002204dc147000902660a08004812f04f4002409582760012049c1390009024609a8004811f0454000408782260002042c111000101fe04f800480e70274002406f81360012036c099000901a604b800480cf0254002406581260012031c09100090186047800480bf01bc000405d80d2001202dc06700090166032800480af018c002404d80be001201ac05d000900ce02d800480630164002402f806a0002016c031000100ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x80c2ee454d83b601c2063c0c7123d0346068891e8193032448f40cb8196247a067c0cf123d0a9615289268a97076401b417b82f6248a151c2a3124d0ee61dc892c876f0edc496406b800601aa1fec3fd125d0fde1fb892e87f70fec49743f987f224ba113c1dd0b4d001e00382268a930ab449342ab8556249a153c2a7124d0ffe1ff892e8a771cec4934539841a241229bc73f124d0026004890a8a6722f4498452f8d522492290c8c11261147e45f893081bf037c49040dd81ba248222fc45f126114760ed85228a37164c49044f98d5624921e6c59512410f1e352892484d31a84492425f878e0f3449d4043808613e4493422584d2097c5658acd15862b04107851b04be2b2c1078ac115862b342cd8aad15622a6c1128a808a37247c0788aab15622a6c1128a8084bf097c28d851d04be2a041128a9d15060974255822104b6086425f8259142a254450b451d84be2a5c54d8a810449146e54a8a9b1502089228ccbbb0d7a2ee228bc9250d4626cc35345159006095a289c27704f206fa288c93111de192c247450f8fde27143fa44cf925e133c1fd450d9242082402780dc8a132d043138b4289fb0d840df40e381c62482274c1d90e5a1414274423f9246187c11f44fb80b6071a25fc4bf145110d621a8d6e89e310d46b6425f84be2ada110c22114a912ae2558a6488ef07940f18927038e08e423b82ac89db184c49144eb8e7a249a0e8c1cd12d60742162cc59058a316a273cb8d0d0a2e3a272ccab0fb632b2271cb8d0d162e3a270c2110686164406f44df924e0a9406b82a689bb1cdc3f844db92461b3c27e861a89b32f2c1088bc889af2e6c5c68977171d135662c878318b5134e3ee893c89a31acc35144cf8e6e1fba20fc89f083e24b2266c2530771132e49382a9855a253c154405580aa142449044c9883a0fd216fc30105be07520bec17d1245131e09686c712450fd61fe898307e90f0611c83c10721131648f80d1129e0332261c8c10f2e24a2260c4ef0e75084649284c104221b4c49144c18daa24821e8c3d112610ece49185cb08810c5e1ae84090719098e1d9892c843b0764274421b862e325a10bc79f0f360712073c92104662574073421398b20b4462d41618fe627243f7400b8982130c109821704462bc410d800b150205845448263041e2a7a005c263041e08745518abb00162b52261c4b31635130658e8b2a84ff12cc58c422384fe130412f8abb0446087455244c195a2097c55a8aab155a2b3c56189691581097e1118aa11502089610a8a84844708540b08a8a842b097c26084c30446089425f82148987088452b44c18956299a25fc4bf124228942848a26897f289402a8a26897b2f5c0038bd88977304c0028c148973308439b8c22896b12d44908cdd0686336a25accdb103a337223acd3f0816350221ac4351ad611d46b44435886a24c2130cd8b041a3632115cd930012365210ec161151e08ac255821d14d5058613084b50442058225ac4ab14d108865288221123e01ec52944b3961e24942f48b10845f301c117892d04aa3012258c0791252200c48f44af8076071439987ee895b2e340fd8b8e895729840468a628953314c6338c6918b2316c62689851889128e49384f510120ed2250c1d5093f07ac0e3449d849a09dc11842df8dea1d0a0d3c2df0f06249a0b7c9230c2a069c0b781d4834f248c22081a70c29126e17082d7038d125649186d70b8a1102249ccab195a1f84494448f926222f44e588c28917018403181ca891301fc03681ca849324bc20d824888c7118c49844858632034c18f44838bd2249223bc92703c2078c0f381c705a611dc49d447b8322064c0df40f5924e0ab402b8395071a03d404c81c6817f02fc0e34479880a103449d4477924e101416a82ac80ab142c02a892288df0f041e181c686eb0ddc1ba81be831f24842ca818f0b2511ae17382a688c31f14494445d83ca071a22dc2010d45116644e844088af348c4358d2488931f7c3f181d4888b072c4ab81ce8817102c497427b84f60fea220c61112450ea6496824b07820d361dc896d076501364088817127900f631b863b127900ee3d7834c807324942f286510d45009601c803b004a111449340258072247c01e844112420134012802704660ea4073403d924200ec4938039123e0134012802703b200f407280e7124a1b3435c892510120d0c353843f0fe5111648f880910321cac3f94441924a1ae42f086d30d4910fe324864708731cbc0e244378f5a1cbc3f844359ad235ac46c89288853106c2144433924a1b2432586a688631ae4351442f8d2224f2216c92d0e120f3c4368871127910ae5a38b5a83d32e340f48b8e8617177c185442984a60aea072c0e51241109e49285e10d55108e3e68928884324bc1b4841d07b105fe491817f12da05e220bc85b1382217a207c41512750fc62f283eb8b5a169a1f2c92f07ea26341fc43d987ea24ba1eacd53040e35521e9cd231a4a21d443b81d481c324844ad80e0811b02342a48920879731f4649438b99ce081467441739aea0f2a01ec923075200ec4938039123e013401e8025004e07641c5892510121cac35c8257070e05cc49080e104221a9c32381c50f3624a21d8c3b11afd0f2e1d88d7c87530f2c01d892700720ea448f43d188ce25d422e43cf925a21644e9885c8797)) (q (ReplayFast.packedGroup 6 0x2b0c56081050216071a341c68312791a2e6518cb6821b043449d42978ba233ec13f8d091a3634aa13fc5d9096a0ec42c5827f02e60a5a1dec3bd12751a1e34081d48d0b2db45c044fd89fa24ba29bc4eb137a14da2a3c921103624842a385070a35149e293851c82cf1bec29d81670aa519e635c86548ceb1e3c3c5893c8ccb1e340ea4661838a105c10e46558bc21ab21bec3010d1a0df22f6c2691362157a2f5c923113a0eca20bc5ed0bd607120d7c417125905be3b78773035e05ba31dc5e70bca071231bc4ef043918c609683528c4f0a9c4bd82aa8c4317941f5461b904620940e242df85be249a27cc6b3090613e2308c8230c211866433886903a9185e24184308c2b087c48f46138422157a308c6f30ae113f61fb897107fd0d7e1af84fc8c1f23bc4964543811a150c18e460d84a2155a1b8c37306e206fa1a6c34d1259182e01f814b0a95181e414882b03890df61be8687060118064028928847708ec37e89268bfb32e464f8c81191517ee49487ff08c117de49285e10d6614ba2f9c9250bda09a2124c409125e0d5412445e9881209b41fd45df9a0634622eecd031a290abe67b8cd3055d176e6578cc0853f0a7c6504595990e32822c4cc871935161e62f8c74845f08bc6244583986a312225ecc35189d12e625e84b88b032e4c5d4457f97262eba2bec4a116f915ee5b48b7c8af32da45c1447588ea2d6a2bbcb21167109961328b328aeb2c84599457389b2162465844d9853e161c64e429f853e160c644429f850e160463b428784b615fc630425b845e1364625422f845e096c143829f17f508be1178c3684b715cc12d857d178115ce268857b175513462598579172912ce250857716fd1286250857516d5128623a857316b911d614884b316910a461328291166909961428265164510d6492814d09a100de007800d03b20144137803687e30b843c4879105ae128215cc1dd105619441f84215842a1652110c2151562088423a8ac8850b085414282b915650f561ea8434897f12fc21a458f87aa163a2ecc4bf0b1d175e6908d308bab347c69845d39a4234ba2e8cd1f1a5d173e67e8d0e8b9b33f468645c799960aca2e1cca9197916f66538cbc8b7732a465d45b9994e32ea2dbcc7d192916ce62a8c6a8b5b315c63545a998aa31b22d3cc5718d9169614a8c40897712ec621422d976a08b22d1cbb70459167e5c58b9e8b3b2e245cf459997162e822cbcb6316e9002e0058b528b2b2ac414242158b2a0854543459595062a72115cd8304550a5e6c0822a851b360c6c3427f9b02361a111c223167909661118b3a8017088c0058b3e844b096459242238b2a09fc14b828d044a088c577459584b22ca22c9c259164d08ae6c2822a876335dc1d844359ace10d22c7cd65086913c66b184f08b17358427843d59a7a0f5225fcd3b07a912d669b84be895734d425542b399b20aca158ccd705610e2e66a838b096a33821c5c38b19d9162664c8587990a160e639858198ba15fe62384d9845e30ca14acc01052912ee601829485272ffc149428997fa0a2225ccbf9050d08be14f84b909762fdc1178c08897712ec60b44b989723092116cbc70459099e5e2826684bb2f0c12e44bd977e096a14fc57d053e12f45de84d9179912f625e8bda8afb2e9c2bdcb910af32dec2bbcb670aeb2d642b9cb4509672cc4148c265163d0a16563822084cb11d42598291050a2ba45628264896712cc5894475955e0ae65418a988433285c10c4261942a0862115c2b9045609846c8422b8456366215cc2b908ea09846c744758456365a1eac3d51aa211d46a343d587aa356a25fc4bf1a9e11d46a244bf87aa3562255c4ab1a9a11d46a144ab87aa355a159c2b3096a3392159c38b19e10ac615884b519c50ac61c58cee855f0abc25a8cde855f0e2c6754295852a0abc1178c10855f12ec60f4295897230b2149c293052a08bc607429589763072149c4b918550a261448293045e3032149c4bb18350a2625c8c28850f0a1c144822f18150a2625d8c18850f12e4613422d845a0a1c26c8bd4850f12f45f142678566099c26c8bd284cf12f45f0425d8562097426c8bd084bb12f45ef425b855e096c26c8bce84b712f45ee425984b20a541128aed051109662598b1684430884149828704ce2baa110c4b31629086612e84ab0442096c10c8259097d13de27b8043123d0d0e6a4841f1a950ab66688ccf100a24a2118c81d0686248205fc001124e0ab402b80bf0461130e239847d09850bbe498848d05dd045e0ee81490256045a269ccab195a124c269457180021ccc38686e68a47076c29285228a5b076c296852280e3076c03b80708adf249436786a0899b24b424684cc893b000424e450b8d42249222cc04f1246142c22c43eb83ba0faa1acc001046e0d64118430b8616248a13ac275048d0fd61fa892e86430c7c4c08320847b190c11e43238646257418e40e181c20392050c1eb014115b630a892288cb1194498446788ce24c21d7c3af125915ae30b89228ad300043734567840e22a22b2c8591259082e10589008ac7001439344b790ae24b2106c20d096d0336066891e8ac3160448f455f8d4e24922aec6a31249156e3e589288ab31f1c4944309902e0c222abc001046115563e489288aa71d0c49345518e82249a1a9c1dd022d081610283528a9f) (q (ReplayFast.packedGroup 6 0xc5c21181490d8e248a211c8d1124a1bbc49688210ad10ee628a891e855b24940a489230d72145a154c04b01c106d62d781d483171c243ef856281b32494223844f087a046c49389290f3a036406980f9062e23440c583e3077220842b4418b81f2034c06c8927124a0aa41f687250ad20ee2042c08504c622e422a844f087a129c25288ad023624942f6818b02921b1c491418b92521e740ee892506a61bbc49689cf055a100c20489270dfe1ffc0e28423047606d41c780f910ee062c04a8614884724a43ff85fb084601ec29581c9039604d404f8560855b24a41c6839301b208ec04a887710ea071c00181d50fc61564156853100f6149448f845b039118563a381c6831724a40c585228ac30ca449d445b8c76116a047c6b50a6a1582042c9290f3a249421e844f08aa1c3c042808f0dde24b430a87ff10021ff449387270c962492393c5ed0e4e1b1c491461592521e7412b407b80f618522f9c5f3124911de313804108ed1c9e042860f118e1b0c36588d1119224f4204886f0725024e04280930e4e1112387c925089e115408d83530292248c387864b12491c3e36385ec8de71acc31d855c8d07107449142639252113c22384550d061ccc13145698c9623bc463438380060cac0e342638de604fc0a186070f3a15a4131808f07de09542b883ae84c71cb404282630de604fc0a186070f3a15c2131c3830e1e098a396c13f0286181c1a989250ae224b4263864b0bd91bbe1a98925098e1cb2341c14312521e740ee8925087a113c223845508a61bbc3a888b1117220b40d6892d0fde1fc411887ff124e102408d83930e861a0c0a489230d8e17b23a8c73312521e7421e844f088e11543f787f10ad218043ff8751124a04cc2b887650ece24b4263812d06fd1d4649384090ae21c3c1d7826307de0fb41a9838101e91a0e1a9812f0266131c1cf86828ddf046c377446b924e09b423546ef8dde08ec18b89268e9f04b41d7474d80821be2086c10d0e97046c0e4474780060752086c1fd0236072c1c9813502190aa606c80f305511d0e1238813095f1cd4257417b924605ec4a9817c8e8320243f8473f82360e3239ec48307f50b3e167893a8e7708040e447398d7a1ae40638041123d1cbe49282110e5b192c2f647298bc20d3a2fbc5f712491c9e49281210bee248a307c12d0c1d0d0648f84f5068117ce36385f28bef1b1c2fb472581a603e41ca882107711bae6228c6318ca135461885828193032403380ca8dbb03b4077893a873324c447783988557083c14286e315550a8e49382a313060aaa366c8190fdd029e30082310ff10276053809d02f1080e10181d4855b24a436e855884c30984366429784c20ab43758c6918f6318c14b425986860962348c2610d2109fe130827e897f098425f45c7855a171a157c6eb055a0aba255c26109550e2e156838a8b270d0c2c944b98d1a12e2144c68d051113461a1821909a22eba149c68d0525169634685a4844b0d0c11242238686088a12dc3430d1a086412d422f84320d0c346822e8afb0d0c10c857c89670d0c10c84b289b30864346834309b10a1e10c83430d1a0a1c63a426584320d0c132472384320d0c2688ba888eb0d0c10c847485230d0c10c8290850b0d0c10c8284841f0d0c10c820e89430d0c10c84a11705165e0058596853f0d0c3468219053d176613085d887ab09841ea458f84c2163a25ac2610969173e37585ce8b9b1bac2e642b1855a0ac2159c2ad199a0aca390c6eb19f11c7e3758cfa8e3b08ec494412f825e0d4a38dc25106311a661aa892c8d2f1a6434b81d486f30afc102893a84ab09541bc47198f461e940e24717883a04b40ba43f198b20fc462d4711925e10940a583d88dbf200c36f470b924e00fc31347078a0e22743b74705971a07e45c747039262192c47885328b372b0c2cd8ac08d7f2494325892508661b244d886a08c0b1afc30242c184320d0c148842b08ea142459742bf857e0b0449d421f8476087c230470180f6118237fc7310dfb1ffc3f846f9923e032c4ab80ce8def0b146268c2f18711bc61308d1d0d8a175c2c784b50ddb0ec42c581730dd11b9e33889b50cdd002e1a18b1d0dce002a375c92f19e60d8c67a434395ca047c5734261868624ba10cc21909ee0982346c68d12511ba66c4822a8dcf089411146e5925a094c20d83ae808f011c012854a8dc72b0c0788ac08dc3013c40c89208dbf14d423046dd933e108a30fc41d080106ce27581b30a75093e127855686ff0dfc49144ed9246187c2e084ec86d711bc1b546db9246187c2df82408aa3249c1808550852f31e46488ca3052d1b5609982408217042c2a942cb8596071a369c40312751b4630f81d48d9b34742eb827f0d8b34ac69683bb1a22345a0c6cb41031a2d0a357c92d024e0f0c1b546ad971a1a3c5c7422196962d3410ac509165e15d2107c215041e088212ccb2f04b22d4459b8b1d04491aae61c8c4c8d532d0431a8b428d4f32ac1988cac8d4b341468b46a380f207bc0e8469f96ca2db22aac47308d111265c68693171d069665584491959062e0d2818b0aa91a7612883ae810302040504691925a344c1dd85d11a3634ac13f468d97e608ec5fa43bd877e0ef214bc5c30bfa171c66385cd05620a5a341c66f011a0c6233ec67d0d0515460ea82df0dea042e4cd8550820b) (ReplayFast.packedGroup 6 0x72409b809f00d2120c5aa8b650b2e1c145bc859d0d2a2a042448cab0916007c2b18c71088635c465f84531abe112c25389251746146435e85e1045a34cc4918b2f04b21b845b08b71170a2e6c5d88267052612ec4e387f102b2180411880531242205418d82b71252104c22e4159988a204c40c8c97155a135c175892919022a5c1a987ff02b2249c5a08c3104432c741128b37041e08845af8b6d17022e5c5d6825d051230f462885a7079616e42fd85c704b616242ed82af187231342548c6518f631e46478c8b1946327c65b8cb3198e330c1588566839f158c258825680d3114421d86b700d21ab40e746b788a210ec0e486ad924a1af434b469588a210ec2b184430896158428787f5124e12c40e481cb013e04dc0fb892f094e249435e86950d2e24942b184830bc2248c20a893b0d5a1b2419d89208d5b1ccc29646958962072c49281c90d7a01bc0fb809f0c021cdc244848b0ac6104c39980550a5a26e4363855d1246120c20a893b040a0b6c20484cf083a107c49687710e2a1a5234bc3c71372157234ac713063510562028415099d14b6492855f078e192431d4413924a14b41bc89b90826101439e83c68ce70eec1e9892c834f31640d38c5a8c67316c62c82db0c631354493461598b2261462d46058bb60aba2b3c71f0716173c3908d0b0acd17fe490833f00a603922fdcb1d058215ec2c084b90b060a1c2c385e38d520fc22d0c9250bc21b1c29745679a0e1bc22b1c7a1125115860b089288a8724941e389b90ab914c63a084398e6210e2296c9250abe145c10886c91246248402980de8a4b01bc0e5451b9262117c4c3846489d3248440c851a89c703c42d0891e89af24a43d08514898f0ef4081810908dd03ce07981c6895f072403481ce88ef2de42738b81172d11ae27a860488c3022c4bb81de8557247c54b82aa88bb1ffc493408185e2020222dc1e308b90ede1d780d5076d113e3d485450a3910de5c68b8f09c61a5449e4431924a0e94134425f81da03bc12f82f0880f101c369442d973a135c5bc8b8088471ffc3ce86ff086e07121f1c79d0df90f3e356844903a90f162f184e88773200c3f8439f84020d3e1a78924867b2e3434b8b8e863b12bc3f7417987d20f8c0bc42e1924e102423540938126087e2048926835f02242a64085814602940df404d889e10f40268085035e087a156c3c507be24b40e388750e8d09f619b893a843f2494325821f0812046c1c983c5125224b44378873124a17b436186cb05f6095a0d7c1af0235098e65b8d2b198e346c158823b8e3e34220d7c04d124a1154227823b035e043449689cf0ad21e74494423b924608ec32589248477249436385ec810b249c042879d1251087e3ce892883f71adc4448538810b021412b41b5880a11e436e8337067a08120d7c8d1125106b621285e882cb24b420e83ae81b324b420e83b6809b10f4227845501b2059406c804d035e249a0b2c11b123e22e445b88ad03ba06d40fd8925062e1c7449486df1006087c3f88461039206b429486bd02ca07120fdc9270e82271c287416582ca15720dac2ad10421bbc49641af916e021412b40dd81ba258406f410d829218c2042c7ff1251013608d80d9117222c445b808503ba249421e844f088e115422981af027601340d780d9117217ca026c9230292045c1a986ef026604844968821062e08e40e385e701f617b435f855d088a1b0c49086bb05e2012439a87430fde04342708565011a225c3398695009906be06c88b9124a06bc0a489230d8e17b20d7c0d9010a1294253843d089e111c22a8453035e0d4c09986ef04ea24b420483fb083e1c4c1e741af86a604cc45c88b1116e24940da86ef125a208418b823908120e4c4948095038e07ec1a980951252102411c8133083e0fec267875f0d9a2274140828304fa08c44908923063e0bc408b8049011a0814035823d0ce6044c0c481af088907ee1e7810d04aa24842a1823d0a5a1cec21941b586a604cc1828607125a04bc26384090cde0e4c046839f063906be0fd893a821b095419140d98236043406c81dd007624942278455035e0524491864b0d8e17b20d7c9250dde15a4496418b8e661b32086c44f08aa22bc45589250bda043408d814906a61bbc09981ae821b1b1c49140d981b222ac457844f08aa249408d85ed021a05243638922826b249431d8430821b0d4c3778133035d036622a844f01b2192c49240d992521e7408d80d9029217cc49140fb827e04ec379892481b30d4c463860f0be6248a049c477124d0216492864b12521e741dc89290f3a02143ff8256810b24a43ce80850c02095a042c0d9124a1154227843d04c6046c2f6808512521e7425284a7084608ec04989250bda0524363892281270d4c04981c7000603ec46b86b30aba18ec295823d0a7a156432d87df036a195a07dc9290f3a0d4c04981c70dde24b412b8003026624942f684450d8e248c08b86bf0d961b0c49082f101f61a4c34a868f05f607543c3818a81f7183c33981af011a22b441086bf1242012449285ed0d861b2c09a89290f3a095c3fe8801124e102402080030422077427080df0fde133c07d87370e6a107c20a810d054e0714216893b00f60b8429681f10ab214f43f081d505f618cc2b3854f0be217fc2ae4423924a1154227843d0236249c2f689290f3a)))) (q (q (ReplayFast.packedGroup 6 0x1a64540825b0b0e1d6c14346ed885a163c376476983d22de23b3c93107a2065c175476597322d942bd457f8eb22a0458e847482ff07c449d40f38afe0972039c8190ddd016631d8636806300c402c817e80b701cc02d80f28ebf15043a3416f831e05ba3aec9310f3a12ea3adc615188910b6216892d1ae223dc6b9442d9ae212646b941f9970e10b20fac1f903ea071a3accb5516ae193632689248e4f1c9c2cf4391872a25ac1c8475788b607422d1ccb30b451d4611d8d1a8e8f1ccc39a81c48e8324c423983470726046c17545818b0212e2170c927038e0104170473b8b121812155ca8112422ab43718290822f046c08b428595020a1415547318ffe085c3f846438bda3142320c6410c860712396c35d0b3d1c9e32689248b370b9c0f782be839704740e54285850a083c2cd8aac8e4b1ae41e343c184720f044b583948643020c190420386561f7c101449b98b2126c62d472184ba2e5c5d6454398b2150c62d471f8c02095a190c3310641168e05a8d0484bb182c12e44b98c1612e2133c60b04cd133630585a2845b182c116425b8c16096a117c60b045d0a1e30582868407080c0e3421f8e56087c49742438486155a1d7c35f0812100204ac92d04a6133404a83ae82df20640b7471786a61c561758346887f1cc421f470f92621e9c29946ff90321ffc3f9407183320b9404480708dfb04741e183928dd3322c65285c3036a17442ec83b10dd205cc2c584b51a56346c11d838b196e17f436bc4e5192d1a7e5cd842d09ce1a7a073c92100a6039a29bc9310c9623ac29042df924e0c0416f84f30a6d0d8e1b1892e84b3248c27f82588c732d0431c8b428a8f31643c88c5a88e3151c36b8920841b11c410646f38e6a14143b744b7925a12dc4e785648ddf1ffc39587f88dbf18f42fb42cb9a4e34a422b8d010bb90ab66918d2510ee0ab2109cc5918b6084c16546d98d621aec49e46d389fe188c2b646d1827a04ec3a146c1800a075235ec317081202641ca41e7924a192c34a408180f202020f0c1e703c224ea066c91f01d2033213ec33904f9089e2e482268c172eec1008bb88447182c11186b7166d088e1118b4e8d6f2d045a18b2f12e62cb234ccc7118de1e8449442ad9a460ab46924695924a1b1c2f782688cf3249c2048237054918fe294851c80cf019c0348061014118be65b838b04750ee610b83b880131b6440b88f3001118b605a8627996632d42728c970b1118463ce89288b9f2e340fa8b8e8b3f24c4239851a8b33167c2cc8b8d171e2e144bb8b788617248c44e830a8b9b13bc3a245c78b8e173a159c2b30b9d0a2615985cc84bb0974144460b84462d422e7c71f0b9d0a5638f8d0a85270a4c3468295188517ee1498c3e8bdb0a4c61e42b199920ac22f4c929034a18bc31684d284030804360891e849f0054127443b8c0210ea0d6c1ad125d176e49788a3113a1a641ff457782921c5a2b5c93111a2208445f45678bd224ba2b0c2730c15150e3c4849b0f22080a1e2c4ef07890ab61f082ac821b0db408645378a6e249a296c5ed1249149631389268a331e6c3084249849224ba26ec5930aed073e31f81ce8977235c29044b191e21482245c3750aad1176468893088971b1c325867888870da4496443b8ffe200c0678926882b1bec4934413925e0be41fbc40907ed0e2e66382b0819f247c01f80ce849f0dc412742b78f2e24c212cc6230ad508861b28367037d073e295844e839b2484071895301c906d62e385cc81ef115c49640638c66069c49d406180c2018c0e640cd923e01e426240c78e661cd409b40c1996602d63908cc3071502a635c8696813f04dc134406f84da117426e403d968200f45a140278ac6009c12b406980da01fc0e6406780ce01bc0e6405f8c461b42013c92f096218040348563088610ec228844b094e1294492802709061784491805f00e601bc0da81cd123e02a406080e90206248404f87ff1251027e493840910321b3420a873712760a941c0834880bf009c034811b0ac624a440187ff123e249c02f803f05d5017e492891f124e10244d884b10c02046c067805f05f20a9405a808512421b34399809f1249009e228843b018e114421d84b101ee1804034811b0d5a0bac494802710060332063c1b5096203dc30086ad018d06d64018928826f192432381c481ef249403781cd0d7a150a040c021003e006422d8080813f1b24296409d8042007c5618ac1020a03dc48f859b124101a649284510876073c2578137013e01a4221844b08a60274253892e813b14645d1870516f22d945aa84af0d5a178412c8b6116e22e145cd8bb104ce165c2ce822d052612ec59789231a6624bc24186bd15021224655848b003e158c6b88d5f044212bc35685e10906248c4978425013a1af424584890ac624a412b85150c0212c43ff891f0396249c0fb826d057e1cf420981b5046224842b086c90e6614b2110cc4504ae12c40e581f703de05644938c31056e2b042b18c7116aa32fc11888131032325c4908aad01be039417184d71902247c54b808504420d4c0ab8b40856f158420a8733127614b410886c912420cec06f41cf80ce14920acc56304ae1ffc494409f8876114401080190ac6116c0e584b104ad01a621d8451004200642b1806908b6072c258825680d324bc21d8451039e072c0378ac103ee) (q (ReplayFast.packedGroup 6 0x21ec493879d00de21f243fc515123d21f64908797084a01c41d7487b8f3a1ffc12b4873924201c40df804d01d2020c2ff418383c6060a438c6bf0e5e192c2ae86b9123e1e744908053067e01c43c68083009a095c3ff8927046e21be3cb81be8f23248419f87908e231094388818907b10ebe11b83af031305240df4183823a1112003c007030606240e3486d8a42274c28f45a98d6a15722a3cc450b6616a462c8c5b0a8e31443c485ed079e21ae5cb82668373067c0dc83468357070c0d5834690d3083c1428aad104e2a5a240c46d0901210e2f688428ef7327c61d877a883f107c49742ab923e2a5c155486798ce16da432cc810b11218e2c084e70971217e4988357091a0d1a42dc4b90afa216a42ec4d51861216e2738580882b105429d47858df61d122c5c35d082513a662284d50f1d12563c2858a82df248c36389210a0e1254274816e90b3051c0d248578a8a1f52317cd010b7632940da862e8ef7313418d428d879e000c0fa422b851a08aa317c62f0ef5039604180e4909b0c142b4484b82fe1602158ccb3056105be49189210d9e20640b7450192461b3c28048498bf63142423c2eb035d0ece1d98922906f234441d43b3882e071428286c707651d7e31e82870cad18ae49685cb106d17062e08564839f073c3a344e992421d7c27442ef891a1d9c177447788ee1efa314c6290c5624f2422c20f0ae9210e628884198ce1dda19ec7e70ef2151c2c1833d0b0120fe61784d0907b01c424e45298a5214c2316c5950c5920ee41085689073204c3774837925a23d438984b68ff7012c03547bb90661eea3b7cb6516da15e43fd45a5994a32da2cdc08b0399134625e84d50fcd12e65b284b30b021da425c41e183c20b6426842bf8b3607b415f417f971a2e3c256817e899b2de412d449f8276127a149c4cd052508b61168292876308b42d2428d87620a322dbc76f0b6d20ce3b78c908eef1dbc647422384461dda133cbb304cd1dce5a687728933126447b892c8e2f1c5c49847b1832a1ec23f5c7eb12491a863508924849f0044127400991420022413c827124900de052803680e3028c03846df8dbe24922bbc5771245188632388250b9218823d1c7a312510e5e32485450d8e0e5a154c92101d60aa2119c21104651a063408d248e4711cc22f407d85e208ca03ac07d00e912e639184b88f571eac69147b9836a32dc3dc47df972e03ca268c7df08b50976268825c811f023c48f4829885615e2280c501088105ce25a81728ef331943bc48278d921faa40fc2f10399207624683a889e3139c5cb417387aa12ac1d884f1051a05cc115449f82820ee21f0c7fd10221fe21e9cd231a4a0f4c1f083df093d037606e89208f231e4449040dd8116082406e481b871608ec37846a18d921a8240ac2951a351bae1a18c8b0bfa348c6928c9f07160f8443b823b0706168c378467d98b2316c2a3867c890312041a346158ef21854375480f989a1f9a087cac3021e2b023fdc27f03d22e5a197ccab195a0ca4197893a852f311426a8296820f041c26347f78dba1be23f6cbb104cd1fae31e86b50abd1c6e24681bf05d61c6a3f4cb4b0ee51f9e63187788a7b01e417345238a7a148a3f2c92109020c4436e81cc8fc31ffc12b47df85a607823ebc57508551f4e0cb8199037d1f4611887f8889b065c228844c8f571eac6924263992e0fc41c18c670b721dbc0da8c8f0ba2328c13147cf88562dba3e6c48508b51f2e215857a840732ac65686a704051f2627881728f6312443d847c78b06150c2c347c598763132101c7e304051f0e64f831b98c61de4645405b80b60c6a3b2c1f5000a0f3a14bcc4d052d09fe5b7876484c7098c13f476596f211dc5c087648f7f2eb412e407580ea15323ddcca30b8617f40da87b98716174411d8d1b1a5612d437647b381161432226c199089a06fc126c24d0aad1ec611085548f570f7c1f081c68db7248c36386da8da71b4c49147a989fe15b23d1cc8d193e32043134797809e02942b0449d893a06fa3cac089037d00de01f80368f23022c06e4339807e152a106c1ff0672083239fc4730e7d0b161628c2e8f1f160c2c3478d81ba248226cc9250c96168210cc21909b2325c27286048617248c283830a8f17046c1a9467598b219d462d47598c92151431f46e98a0a087234cc6a7038e0cae655832b19590e0e6558cad0d4e0e0c0d241f5971a07d45c7469183d60752346c22f0b0d1a064378873127919fe43a81d48cfb1e240ea460b8f26204c3fb458b8d0219fc33e878703a91276175849c859724b46888d17059515ce2c58172885b11f4468838c868710b437442af885a0a5434842198d322a043ac860b055e1a3410c83430ae63302130c42d04c11bc621686f0852f1a64216829685831d6454082c08ef710b4348427f885a09fa2c3c6990b0d1346540875909a116de34c85b687971a641e5422f95021d64117457d95021d642be44b395021d6425944d98d321d64540860b09b1099654082648e472a043ac872288eb2a043ac847485232a04148420f9502083a215c759085512863ac8a810941165e3ac859680171d640058b6316ed0a7e34c87591502182c14f43b1885a0ec20b9c42d02e51de634c8c788eef1d645b047738eb22d7a3b7c69918f51a1e23e84730a3d140e281876e850f19fc343425b8eb2) (ReplayFast.packedGroup 6 0x1e0c3c08755079e2e043f682bb04061fe45cb85ed04a61e743df8d111abe3204699828e8807249c20487970e7e20f203ac075037d08ce1ae824d0f22129425384731242014c41e844d10e614e439f878b0902126420181330dba08cc337453b9242014c3c682110a5914e61268873089a0d1a1f2c42509820f92294c7931071144e1a0833f12410c3e1ee812902460f6c178830f038d13061a0892106ba01f40a581491079089e1828226893b05240a5818900eb1f4c0428074875316bc3af43418d9214b2073c0e70bca179c10b835d090606b449387e0859b1ffc12b424f923e14a41a040e781ce1acc2ae40e786ba109424e824f093a14e4350891f059a1ffc41a883106ba01f429680e7104a06b4260825681cf08443ff835d084a24b406b80e704ad093e2b3892681cf24b449087a1049e021407386af091a0ea4178449d8a721a8448f892100fa0d740a4814b10790b361ae807d084a0b3420583fb0296052429c891f0d4220f449042cd8aba127425284a70d422484239807d04021ae448f853b0a260d7421285670d420b3229dc92708121e5c22684f88a731ae42ae42cd8df61ffc4908425059a094c496862109821f82289c55d0292052c350892106ba01f435c883d123d13e649384cb057e11140e8811d0a791276239835d00fa109427c879d07ca234446384990296052424e82eb08d112760cc849c89f310941f2835d029605242cf807d06ba066424e44d1814a152a25dc1fd127512c60ca8b7889471e7441b4405879616e21ffc7930a290836252820c857f0af416182be859f1b241ff42cd80a60cfc20241f1971a2e3c25681f503e20b3416741098d7604221ffc6490a590afe0f982be876b017c30e416782ce249a1c2c7d30e4505ae3e9878a80fb1c7403e893102d61cdc13689270f3a1ffc3fc8755021505ae03e816b06c60d54288892c86f724c432288d710d9019e22d8067038d045e0c88116861f01e40504303837e11ec08b416b80fa24c40b584830bce179438c81ad0fc2249a174c80d09ea0ed20b5c07d1262192c21282e906062484029833f02d61cbc1bd878d061e247a1bdc08903121f840d68926861f1ae42ae430380fa24c432586a085d301f43ce893085a324c432584b0830f061c0e3427f83c607941704109901609fa081c1030212071a150c9310c8a12ea14cc0b50f8632ca147cc390952314c3bb85a7194616dc2e187b884ff233429c416b8e3a02b411b816a84f70eec693421b90321d1c0b042138f1a247a0b5c9270ffe0a820abc209061d036e3a38244817b18f436484f880fb01f435c80bd0e6e200c3f8849f0f3618ec09a89b9078d02f603e86b906ba109405e897b0e7a15744dc83c6817b01f435c835d0e3a109406d8483017a185a06dc3af094502f64dc83c6815f020c3c6407d8e3a01f439b826d124e1ffc3f98755021501f63208921123e01c41ae807d046e06240d6407d8c82248448f807d00e20cfc1ae80530e3a109449387ff054202b40c48085075e0774260825680fb1904490891f174601c454b847306ba21c438e807d0e6e02bc136887d0a260624493859f03ba035c3c5811b0ffe0f9c090810b1a6602f406d83930eaa223426087f8817b249c3ff810b02663444556820f0b26248437188850f222de41118b73170a1a7c3f68c2f0bda32fc00585990526014c6af82f10bfe039c041821102d6055c0e38213165e2d0400182d100d616b42bf84f704fe14ec58e87bf111a15f461c8d0110c612a426885b7017a023424c821b0dce19c43dd84450d2619ca05ec3470f421d543fc407d8c82248448f8071067e0d740298425017a09ec11b879703121f4c0df878b024201f417881570bfe0a6c145808305c2071c14c806a84f721c43208921123e0a3c25284a7084a014c19f80bd00e211cc1ae871d124e1ffc15080ad04f6109438e892100a60cfc49387ff054202b41ae87d30296152c27b83af076909ee0c4838504f60dec20187e5068e0ba418185ff01d60ffc36e4385884a0d744938641124201c438e8053067e21c414787ff054202b40c4847307f6109438e892100a60cfc15084a5094e02f41ae83e90816100c1c2853b0fca13dc1a3854b06060bac38b85ff02420bc21ffc1f3069106260a58188875f102c1fd42a1924e0aec395878302150a3e038833f06ba014c212828f0f2e0eba147c9270ffe1c7421283ff0e22102c05684048217042c493428b85160a3c37c429b85360a8437c41f383ee07cc0e348878e7a1ab2092c12503bd221658e8214812b24b424680948f23248402982090f2110162028926840b03bc102484b9a6612d206cc12701b1069e0d3884a8fef18840e2440585761cac3c18552853b247c14e84050fed034603c80d080cf01e40334883911a1302372c92d091a1b92260c92713921e7c10b843909811906320879f0f3618ec364881902c2031c13448818f3e1e6c31d8161087e1a8243fc19509220d1a320c6411362179c364855f031604da43ec1970332144a320c81902c2031c350440d8d6619042ae420d881a083210ac4dd0fd208543b9487b832a11cc08b871589221c52438c35d10e101f649080bd00f921c63ce8871084a01bc39e887b124e25ea43dc79d0ffe095a096c11d088a026c1c940d78292065c096878a817b02f406b82ba90e31e7443f86bf10e2))) (q (ReplayFast.packedGroup 6 0x7bc0f9806188f201b202cc45308aa06fc04480850a99015e02e89251252264464081e5163a114c21e844708aa129425380690c9600e4494806900ba24940f28453088e015c0a088d11076101c1c2892c80af07944928929088e01a4296805d08a6015c368832304a2128c496405791a2000430381c5118e199c15c4039924a011c184891f046e10241ca82710aae035402c8255035e34043258cab044a088c0058a97050a08545b985990dc631145d18cbf0e5e100412b80390a5a30c4265860116ca0ec407a805707862db403c80810e0a1fb45bc86bf0d8e17b45c08aad165e2e5c2a382c10f7e0f2c2bd8c390b0212a462685830eee1de42dd8c8b036a329465b838b047601840d8808301410186556808116f21c140888b650dc6311465f80610d460c3c031893b0b0e03f416d8595063e1e34313881300aa02d469987711a0a107c68e86c507f6175c25a815507aa2d0411582190f9205cc2ef827b095501a6494806911a224944c88309123e1e5c212805d03ca114c22384a700e206fc0c481dd009a03a403c883b125a1074203808901420c7c0f781f704620cec23c84ce80d324a44c88309123e01a4074801908121e5c212805d03ca114c21e8447094a129c03c8075093a077408d8393080e0224050830f063e07bc118833b00db103c2674069809a24a4184891f0f2e01c40df405d92520c2448f879700ba01b40268069046e079403b860104ad01de02e892512522644184845303ca10f425284a7080201dc184891f04e202cc33c407781fe02fa034c077037d0176492892913220c2448f81e508a610f42238455094a129c20082570c02028c08f8271007202b44b082370aae034c02e827100d202dc33c405d80ba03fc35e40ad84e2249412b860108020c2448f80bf11a205e4056883b125a05941a6841d024e048c12f829d110e13120bcc0ff1249047e49489910612247c3cb842503ca10f422a84a7037e01341988327065a01fc48f8925023e03ec46b811b021a074c49681fd0946213423c852b06820e3208fc4890235017613881e5124a24a412b860108021cbc184891f038e1ce426c80410092015c151805d02f103fe138855711a220ec128892c817f09c448f81af081208dc08e80bf072a132c0668123022203fc25d40398002249432286b301f6235c2968039038a14ac11e842b023e16d40d7442b8cb6195a0d7c237062d028e05181ae884b192c49240d9925a071c23780d8882b32d405a4407889e1d0a201c7470d9910063ff825687cf143c2c8852c824b078c09242d58c02095a0f2c79d125107860f181e503c20b5416e81c687cb04c410481de87bb0c140e2803b0ae10c263ce85148113020c044830881cb248407480e4861301340df42cb8d960c220b9cd111a0e345c1658d2d02e50f3e038886e81db1e74076893085bf249c39582de87872db45c3869e875f24b444e862a870b094419143418e3a1562057c2850b262cdc3f48b6f094213c405743039a5612d437642cd92621e7428f42c78d02348a14bcc97052d0afe4908aad0dc6099215ac35f06050a3e344837c84f324bc1aa841d07f9063661784e8830f158c3ce848d08cd025e5a08b430a12248c0c681868123024404b817a84ef24c4476870e84bb162c4974233952e247c4908aad0dc612e2079c64d0b4102be1428593166e1fa42ba842b0ede2d94259825d0ed203ca03ec64d0a59011e023826d124e1cdc1f1893106ba011c13b827904da249c39b83e3126201bc3cf879b0c761e843ff807d070a0f9c34b86b9123e08cc057883d09de06b439f4233924e1bfc49041ad924e223420a40af842e077441e4047808e02bc1b183550a2224b2057c047126208cc490872f00a61e7403e864b051e249c20482bf10da10b40d6811d0c2e247c26582e7056a02ba15fc28f124e102402389310466248439780530f3a01f421282570a2a180448f8549057a0ad43c686af01060b82147c04712621cac1f1424f823a0f0c1c740e7926223440734233808e1afc49841b38306019a0bfc17f058e07c2073c6070a3d011e212835d01ce249c204873d008e247c35c869681db1e843ce887e81cf011c48f86b90d2e179c2f28217049d011e023863d01ce248423980ed008e19341ae807d084a06cc023843f0ffe192432387f30fe21e6c10b863b0eda18da0d9c92708121e5c10684cb0802129c15f8445023620f2077c11b0889039e076835d084a03bc40c80e681df159c49340ed8292052c17580ed00fa120c023863d01de080434b40ef924e083423984090c9a0d7427c84a70c96117a076c14902960d7403e80ed1032039a076c83d1241039e3ff88810fe9011e1ae8047123e1ae430b855d0bce17940d68217049e249a023c0470d660d7421280e7124e102439e855c81cf011c35980fb0aba179410b82cc80b303b407782f1023a0e341c783dd080d011e073835d00fa109423984c1008e0164023815880b3249c20486bd0802132c1738026808f0d0449080e706ba01f420184c1068224845b280e706ba01f43ff851307ca1cac2948c97049a14ec0468083008e021412b816103ba1e6c3cf876d00b2085a023caad041e164c1118b710f222de45c2872b0ffe10941ae83af001616644908ba3197e014c6808233008e158426887ab185e2c7427b83b1042a13ac0d98b6d0d3e) (q (ReplayFast.packedGroup 6 0x89e1138b708017089c005422384462dc21fbc22316e50f9e111800a85830b042bc43b3858215ea1b8c2c116dd0a1614284dc86af0a142c9420f841e137218fc5e1063d0d3600a8370868b0d541fb43418c92191c1d9426f813e2492110c26f044104660a48118865b11d449142d186ae24c2044c089126109ae1a28926825f0644097424d84d609320fdc8df03f508b6396893083370cb44964157827a0b42095c15712610496498849103360b9420c4123883224c2056c00f068101d603a8a97015a18f4364852c815b2e8c14285930446221425b822d0c7a1fb426185f7096501d65d186b507ce209c556820f0b26088c25b8b73045a18f40be87eb0fda12ec33485e5124201d4293879f125101d62608c31015a24c41f38531069a27342b1882704622e8c35a8aad041e164c11184b716e608b43f684bb09ce18f43f5808b092210f428b82110f1a121449186e10092049409a8123038e0004095807487cf209c556820f110902b62608c31124a19142638885041e2ab455580ad07cd131e2638ba3044e12dc11687ed0986132c184892889972a5c35f84b3965e248455686e30afd12c65d1822716f212c4434822d110a12ca263c9250c8a17da22fc59908be08b2259c4b30fd91316107859289872dcc5b781f889832e8c1d88227001612dc2cc8b7116ca130449286c90c7a14b2260caad041e221225dcb7909ce108210cc63d028217942d58218896f002c5b9859889672dcc5c2869e89632de4005859d0b32139c5b28b7086e30dc4306418d831a249a12cc923113a0962257c19503050d9e1b3873e8137026c22244a98b2a189a18fc89d0d8e0c7a250c923113a0eca022c921038e0bc402280e0890706542aa437780720dea090c2110a59046608c812106ee0d4a1dac151028e1b1c2e583b487f3120c1fc449d8c2a1f9a234c41900720da4234448b8fce1de43ad858289131604240c1730c721d9223cc93108e6217a1b0c3610c1102a649280a8888704cc2e584430dc911d636989ab04b111ae5618ac1013a138c2a1446799561f74656430384760c0a232c47303c9118e35c89248873248c59685090871117e1e187ec8833118c4c883468823104420c893a88ab08c440c878c80bb01742bd444d8e262274379435788e60d5c23244478b4e16b43ad8c50887b2e6c2588b84885f0a142ba437d8e3a0e320dec77f0efa06f4217837c88732cdc3f4442d84e2155a215c7291249109e36386548193032c26f80c8883f107c20e89230bc215b2212c8030c1510865c28b9a881f311426a880e876b17841da43238c720c8a206c8030a6a1612203c61910c109de498865104ed0d36404834c868b20341a243f78812187a03fc5e500fd0e1e3958386846b08d412143d987ee24ba1e6c4730e9504be08d812e831f120c1ec4169831e0f340b481d4870b1a7449640ad8f5a1ebc492863b015900c61088923009200c42bb879509c10dce13b892c85b71f9c16d8c5a86d71cdc36643039a36174c181433588120cd21b0c9b10c05055e3ce856a809f248c0a5804f02ad0d3621c87f28683046c00b87d308e612ba110c221037e0bac126c23704990bf624682fc813f1b1c04f433d842e1f820d0c677034219ba199c357077a0e4a174c2e9124d06b627781ac866311f423989290f3a03d2168c13b08720b42196c8770b810c9e29f87d90fa90c960ca844486471aa434880968193032427d8524863f172c1da40e792621e74073430f925a0d541b5417182e20fc2177c13d02761d0a16dc7e7067a1e2462c42d18bce18da167c133026219ba166c499091a12da15cc6f50e890a8e3638426853b00ec498405d850a0172147c91f010a0332127c6fd12f6093a13dc5170aba157c491821100a6120c0ba425f88e6130c498422784462c74112421f90f624c210cc13d044d013623a804c842b1c5449841f785de24c20dec1bd051d055e0ab892283df0b3c49241e590fe24c20efc5a91249035e1b980d683a7231449841099126042208bc361022d05f634b892482f31e643ac4173803a006404b41718046007c04b41658f6624820aac59b1241048e3e681de823f20fc49341118e3a1c02083c18908410406206892481ff1ae41a740fd80be090207ac86d1261037e39b821f09f90356492863b0819034e2638107020211ba03fc5ab08d5019603f806503bd00ce0be803302e902fe40c81608147028c49840af84a20d62056c9250c8a03ec20640a385a22744381408991a20b32041c92f02920ddc1fa4079925e10241ae84fc80ef122c0df406992420cfc06f40618bde249202ecb2d12462c7428487d6807300e449086be8073249401c892300ba192c492405d8d8e14b202cc1c704720cca02bc91f008203ac065404d815e1efa01cc1e5125200e44938400807324a40f28991124a01746408b1d08a610f42238455094a129c034804d04a224b42518038809b24a402b807b0612247c3cb8059009a008403482551252015c0f2899100f60174184891f0f2e114c2238455094a129c044805903ba01340a4801901d202840f781f300da0184307878a80c3095c3db831d02e21f5418f833b00c101b61188813063d01a6494805703ca264403d805d0612247c3cb8453088e12942538323102601a419182750aae08da034c08900b20c9402681490676006401080e90142) (ReplayFast.packedGroup 6 0x249c6af892d06ba249414b8c450c8632fc36f86db16ca11cc0a4824f18720fc462688410fce322c699862e84c732044938c3106ba0a5c6228d5f197e2e8c58e822508720fdc4918509165a2a5c21787cf03f21fb4321800b0b320a4c23a83cb125a0eec6898d01124a1b6c239824f1a66098a14bc927049224b20c3c92d06ba11cc0c387ff0e56248c36384430ff21dac3b6837e80e72e8c58e8225029610e41fb89230a122cb420b8a97085e1f3c0fc87ed0016166414986df16ca052422381e7125a0eec68983b91a02311426a884910ce01cc1fc8c3b0a5234cc6af8cbf052d01ce1ae8473030e01ca20bc06101510fe62848ba3163a1b7c11941e78296248c0f343ed85120c0a1dcc9251262192c1dc43199a020c642ca80b51972341440d40e984621bba068c91f01d203421b9c36306aa0dca1dcc14b00c2249449186c704d10eb62728c97193d011649080a500890eae496841d061d0d8639b82310fdd0d6625d8b650785075661c843c80bf017c0ea84f306c10d4e2f086da868b102c13c4343987612f209fc13f028605141ee803b124a213412b87bd12510c8617c8344863312a449442fb88fe11b4234414d925e1cf44c883f880c305340308922850b126c31841e390ce078426141cb83c6072a13dc49d02f5084e19187ca8417210426581e18eb63132049c09303c2249a0f5c931032a08b20d6c3550721066e326821104d106164968565033619fa0c0c2850fd21dcc35b842e82f732044948d13068505de31e85f682eb160404b87ca829320a43908419022b07a42744091963a083a041cb1d0765014e468879d0ad100c64948825125e249441188211262014c03684e30062052404680830cc6024409d81d90e6a036c09a8161123e08c4038871b01ad024630d821703b6145448f879701ae0bac0df80ae810714b403e813703b213ea036c92709ee1002029c9250292215442789230d8e14b41bf81770a0a186a018c929104224c41b18083091a0f444108931125e0604138827310aa20944278823124a00c410b82130fa613f2018c737104224c4411892f010605841f984a7094a0fb40c0827104e6213c28a87f1006220844988823104a24bc4928737048a12340418149011a05841188319075a0fcc1f684e310aa213c4e7805306b217cc2f0826e80a705ec31a85b10a9e196432d852c806309ec48f8053104624941228821126212340a4808d04620c641d680bf09c624bc429885510a2213c4e7836300622494412882306b2208c49285f30bc209ba018c7d3006204dc27e403182f624c4046848d046212140368817124a048c23e81150a5a084436180310cb605d402a8775012207ac190820b05f61e1c3324091838e02440c283530dba06b213dc923124a0d042f985e104dd06b604281cc8107208449781810292020c30d8177124a06b4498827305d6035a0d6c9230d8e14b2041c821126224bc0c0827305d6020c282892301ad020e09d8821126224bc0c0827305d6213c42a8823010624940d6845104e60bac086811a810704ec4108931104a208c49280830941084e1ac85f2835b248c20b83b8810724bc20e80828303249c41284f70fc101be0d6892680a7014c4118825124a24a42508069808e24ba02dc50f1249014e4118821126213bc2718149011a04ec0bb805b04d208442a2826f1246123419f825300a60c6426b821280b705240c0892f00de05240bb892f124a13bc20d84e3011a13c410889b30d36248c13d8053075a0eac0938545067e10a402d806889e305240bb852c89df138c0a48855109e208c2c684ef0c3605dc29644e39242138c30d8541029101be037892889c724844298825109e138c4118921109e215427744e39032138a277c92f0276249431d8501008e24a2271c13b0e8e140a0a4c149104a248449481ef043505260a4892488c310bc3e543b98d8e1102167c2170a290526411884f104a214442a84f102922084498848d059e0d040a486c70a590b3e363835909c60b3c33d820908c10d663638649026e031c20b850502fa19842fc861c8293209449788211262248c1dc87370e561d1c49381db09de052c0a4818905d609441ac44ef86c613bc1dc873707f624bc1dc872b124e1022287c63b01510ee649488250a1e13c441084fd104224bc41284f11252248c1dc891f0f2e13ea287c92709ee1f8227ec92f1246076427dc93101ae12561758478850f125414344f189e2186c0ec882112620d8c246876709e220844988929104a114430d81d90fa606640cb84fb125224bc3ff892705f202ba27dc25709ee24bc17c80ae89f31bec3ff855289ef249c37d888289e313c43268923104a13bc497882112620d8c0ed813b032e24a43cf863f123e13dc228833d124e0be43cb81bf015d13de4978931091a1d9c0a583f5067a249a278c64d104224c442a8851032a138a277c92f083a248c4928855109e208c2778925083a248c36386490a5913be30d84170a0a1b1c22044eb8d1e153a274cb790f95138e363866e871f0e4c4bd838e89c32494325826889bb1f4c11644d98f3a24c423980ec841f083c3f487730d6e2112267c4c50871117e2cb845e899731a43bb44c798d220ca261cc690b6d12de6338832845f08bc3bc44478bf6111a259c5fb18a511d62f68446887b17b462942679732099a20ccb990f7d))))) (q (q (q (ReplayFast.packedGroup 6 0x11440ef822f0f2e13ea117c17b124e05620bdc92f03be01d4143892102f61e5c498847901ae01c43e982f9015d05ee0bd822f125108d60dd8580845f18f4359855d0bca01b20bdc9291a0201d4498817709622e8c4978287155a1314597809107ee12ec3f68c2f08ea249c0ef89210dc618f407d8cbf06d2357c64b8047188a1cac26a8643045e219c54b817b08ee30e41dc840f036a07841c5827b016a1e8c0c68c811916327c65986a7065608d213dc23b1a0a34cc3784235812e2c74206420b8c7614ba0d5ca97057d01d6143892f04f624c40ef89210f2e0d7410f8929125e24b40ef8921041606ac6188ba3155a131404883f709761fb40238c450c861b8c31e80fb07de2a5c0bd847716f201d423a8c3919020a5c0f18c4d1a021b7c5978cbf035634444968d5f174634cc08583a8841716d431e80fb0d66238428c80d5038314b4295820b047906ee49086e3155a020a0d5c1ab086e24a20d5c931125e06ac1ae81df04f624843cb821e835724bc65f827b03be01d4688892d1abe2e8c5bc84e70c7a1b7c14380fb165e248455686e3098a02441fb84bb0fda1354699836f188a16cc4948c8107de0cec1e58a971a0205ec23b837d07520d442c08159126224845568473125e1e5c1ae81ab0376077410b8400837701c423986e306ba0be40df8235046e06bc2ab8b1d0d7a06ec0e082f3062215f417880a1012d06ae4988347035606bc3e9436f808e24a213dc27b07d224c4248892f06ba0dba1f4c9270e560fa405f892887d324a413d892f124e1cac0ef87ff1242022c4988991043e136405287d10a190a1e31e843c84f709ec31e86c90a59084e109858084f724a431e892f01f632fc5d18c2f09ce2de458e822507ce16741d88aad041e0fdc25d87ed08ea077c49086e3124e34444968d5f008e0cec6228d0109aa1cac3218d3310ce08bc54b837108ee30e420784b7075108be24f83e90a29059e31e89270d6616d444688e10c4214640b3806f04f60714143822e887b1b24296433b8c420cf2102c33b040910de39580be882f216c0f58b7887db13542078c9710ce12dc0f08ca3071616f41f6440d90b603145bc41df8c7a247c0ef80fb0bca0b3c49443ef8152179416743e98f360352131c6a90c72098a0f0cc970bfa078465143b9992e16f46518c810295078625b81e1098d0dfe249846706fd0ea664b8ca30b7a06d464086eb12510dfe31485e8863311cc18c805886fb3114424829686a330ec626849c863311cc37e42fd90ba1a3216dcb8f0d1e2e3216bc02300420a120afc147029e19f20aec15d02be19f215dc01900360a1215cc92f1262191421a4297908221740a5427b89f2249a131c6c1012d094e0c6858883f7201c0fd422f8a56195a105c65b0cad079e34382fc83a32a5c0c0891f0dc60dc45d18476837b053c0af83a8834312640d041b390b630ea0c3c48b191505ee58e837081e318f407841718fce131a04ac8490129052e61c814a82c71f3c414414b8966082a09ac3050a2103c60ef80f10bca058c09a8217125104d628a892881e303c4494410b9862249c5568921163a1f9c16d8c5918b611ac2be82d70f120c8a07fc92f06d21322078c515093e1e6c09a40e586fa042a047c8030d6a03c404740d18e921d4c3f940c98f9234cc255406580ca0202062c4651261030e26e893080bf0ecc2c08c31124e1e3c0b8825a80a7030c06281d0805f11bc0d6402d9042014a015c79d118d00a6491862309b5002649280610296248c363802f005200b41dc800912521c9448f86df08e6249c204835d03b21ab4137807d0f3604b4064860104ad002649480610296248c596892503b2002405483f9005615ba004c14b1246018449281d9001200ac2b740098296248c004864d0d2900ae21f86470e61002649281b30d722a5c48f8029005a05ec490820101a21aec5d1814b12462c74112843907ee03943f68b2d00161664149806101fe01cc2238c3b0966078c3ff83b908e62d94015835d030e2de436385cb09c2357c11683e9025a34cc1428c8103ce1cac44e835100121b6c12085630f3617d42fc81230682126433b81a1037a017a0f3c9230b961b1c65f89210dc62ab461d8d010a122cb4420872b0a521bbc1f080090db617ac120876d192e0e0c3128c450b72328c21b8c4d045e06d434681e680bf0ae402f41e799160c620d9c06102f9061e1dc835d09b21ffc12b417b82961b7c49140f181e2103208fc473036503fe492842f108a2a5c07f8aac81cb0f0c36f8b64812b210437b84ca80e714243e78072805700ac49440738a122e8c36f837e809b07a4390402b963a08940a5843907ee248c2848b2d082e2a5c21787cf03f2002c2cc8ba30fda0a4c48f81e71abe24b41dd83b906ba3404016802b005e018403983ef197e34cc0c3843d12422ab41fc86e3009a111c61d84b303c613540bd811f0fce31346228253012a0cfc15d80e505cd061e65f8925125a0eec6808c3108ea32041e581870ade031c05f418799022a5c48f850917462c744908aad07f21b8c0268c39096612f4265827a80e72c740a5841703ce0ee4030826302960ee4492818700e5098e14b826282f712dc0bd430387160c0a21ec7ff070d0dfe5b28148852f1394112843907ee248c2848b2d152e10bc3e781f9001616645d187ed052630c423a8c810796) (ReplayFast.packedGroup 6 0x1a9c1958c9f012e0fdc18d440f8e4212041fa440d8716102e3a883b888031a2c0d981750ef50ff607b8d008017089c00541a782e218cc0d343f78d560fd60b1804d809a13a420c43ef85ae0aec0fa41a782e2069c1b243e98b020fa21f6c17502a732040a943e787161a2c0d9817507cd0e4e409844c86ef31141bb839307cb21743554365988a1f141f240b586ae08641fb8b1d0169061e1a18186849b0d94171824c83f307e436b83a084f7160415c415387da054c13d42b9988a0ae21f6cc811252030442c827b988a09ea1f5c3bb1a221a9211dc3b9025e08ea1f4c0c107cf0d0c0c38c9e87cb05c442e837086070c0c42e836e864f018419343d58d4a0f2a0e2c137038902be17180ae864f0c9c49242f3926204f417943cb9a5a212a0b5cd2b02d504be695812e877334ac42543ab9a0e345a1d4cc3b096504d6699813482db34cc0b643a39a6612fa0dec86703790e8626181bc87330f2c0de439390ce16e21bbc4c30b710dce43385ba83f3130c2dd40b5816a07e21b8c48b098d0dbe2458c8c86071f9c64642bd8402157213fc2bd04fd0b8615e82e0811b0c0c4974013811a2492006c013001904b6096829081f7004407d4361852607821adc7ed08be078206acb1d01a90a86150892486a3204c3a387ee852b1dac22041c586a2071202fcc4500be0a52093c01f003624b409383aa869b11ec22d834c86a71afc55643518b8a0faa1a3c931068e14ca1a6c08b092e0f921a3c9d10a4107ce16b81f2868b146425042638e0a098a19dc28d04b50cbe5b28b1d16f20ecc24484b88523247c4928929015214542f385e5042d07ce15d81f300c5016e3cd805a805f1024017414996ca2c740c08b6d01aa0a44390870516ca052439082638892098a193c64b0d410c4664f82bb06350c0e01c80788387340469981c3197e168a15ec927081209b411c82bd0a910bf624a893085e70504327839885d3012c214409d96ca1e3c16b82bb050a07d404e42c1965a0b04491409d813a096a16fc3a107460e4a0bacb650d4e0cac0ba82db0b9e0e0a14bcc450fda190c14b88410e420b6c1f84267926212440ca847309ae048a08ac86b022a099a080c5e102010b0658e850908c10ae61a88c8a855f248c44e84ec8547249c37d888d05d10a862f080a8839f341c0e74295988a0bf412d40f7877603da143c91f124624942f080a884bb002412e427b8182105435387c70b1109e61ab843884d7320401d426192422ab437180d483f71e4c47a81fa840f0cbc10384d2847b2aac14841fb8e26204c19341c39a02070c36284b5023207ec115423b823208aa117cc9f02be0c6a10ccb1d041d07ee1ea81f78baa07341dd8d1083c734140e141e1988a16cc42e847483bf177469441d1852a174a0e7c2951a39073611d85d2838708ec68e41c1994a32e20decca30b7906ce6518cb882f70f9c2ce417787ce1662005c00b0b3105b66ae85d882d735742c741679aba15ca09acd5f0bb104be6af858e8233357c2b9400d801a211a086c1351261041e083892e82170a8c492410986ba0dca080c725124903ee171834c81e30d4c49140e7832e046206ac0b5058102f61ad812e812b02541be40b583020dc2047c3cb0b750236364852c805700ac40989290f2602342f281cf0fdd023631e86b30ab9017e354805e80ff1024205822e80eb2ab44228427165d00ae494892f00ea191421a892f00ea01fc3ce8401124e102413c892900ea191449780390eba00ac03a86450cd614b203fc0750c8a03ec015892d125204fc29680d50cd208f2015c02b125100ee6178927188a1354421402b807624bc015841d00fe0d540468075125e00ec322802b01fe10d2046c2b907e901fe03a89270f3a100201dc6b300ea10cc49780750072235c322808d17462ab42628177165e02441fb84bb0fda01d4497803903be24843ce82a111ca0ddc68988d70a6e00ac37184b11aba011c6228b791a020eec58e8cbf06122a5c699837108ee111c424807f0dde204401d408d8b6a1acc07d80e7038101fe6228849186230e40f18c4d0772042c0da81e1060500ee08483ed007a06ca015c07500561acc219402b811e01d4496864503be24bc490802b0f2e03ec10c803b081201fc1ae84350e5e0f641fe813f04e20d8406a81db05f224a411e808d0f1a05b40b5402b925224b403a864511de235c015882d0d66249c3ce87ff01f60c1429681010a5608f429181bd0cb60b7c2f88656811f01d4496892f007223bc322875d125101fe47786450eba24a203ac287124201fc4978075126205dc0278369043d01fe047807f02f601d405a8930811f01fc0bd892f126201d41b4848d03be24843cb81f70ece023c28d40b5817a03fa047c1c3021901fe64b893104f63204493892f1252011c26a8c45174630bc2738b790dbe2cbc005859d076216cc1e580750ac61bbc40c8aad098a02441fb84bb0fda190c4208ca30b7a077c49086e3102e271c3ff82e505c6062465f817b1abe0d146998b1d016a249c37788191242271c11880f109ea023c135807f02ae071411e808d039a035c04240b5952e074461c840f03c2322c1c58c9f016a1e8c659818d0d4e0cac04b8416816b0acc05a8295055e09846828d0103f6059a13dc17b125e24c403a8369091a0f42117c9270ffe0b7a0bdc92f126205ec03a82871242)) (q (ReplayFast.packedGroup 6 0x1a141f08cbf00e2192c622879701fe24b468882cb09460f8c0658257048e14b46808c31165e200464b86c30c860afc0dd82c70592103c0a783990d560e2c14481cd08ae0a640a940cb924a192c363852c810f249449185e1020d00b606084e504a50056074892d124a00540168928802b0a44043801509220d7401c819508e601c4241846502b2249c06582f90f16075c07740cb86ba00e400a8491090605640658926810f0054248835d00722484241892902b202fc493873701950056043801500c20a44074892d124a04fc038818912461b1c0be84310e6a063a043c92100c212441ae829101d224b44928039032a11cc24189290c220b8c1728465001206240df892303ba021c07786cf073e15bc0e488af0ca6108c0b4892704fe0c5c3008110831f141437485f905e9005601c801500220b8c3d84107924a192c363826881d3249407489230d8e1784325826881d310741b480391252063c074801105c61ec2074c03906d21074494818f0612247c3ce810703121b3405e8321056a2484042892701d205920c7c9250612247c3ce81db00e2248436480bf08061cdc328818f0a15041e39b8106849f0da42048318819b0334127416992420c2c0b440fd81fa248a174c3a5126103be0c880ee81d703ac3a6424f80ae093c174406789320f440388374803f006400f802100cd0b4e35f893085332d9414c426b955a08620dec92709aa31146178c970c8609ac0de4205927609f41698204861f1e9c49842e988120162085c64d02150b260a5884107de1f7a0b1c16300b9026604c811d071d0a5e49887af0ca614ca131c84109961d6c1f2424187860d6a11ac9310c96002c3ce834682d31d1c0b441f1840216820bfc17f059207c2117c20f12462cb4284843e83cf1fb46228643052e21042f1816282f724b420e836d0e9d045616d84490aa1036644687810899026e173826d067e0ba2036c865082901765b2886b04c60452005c929125e2e8c47782910136248c0158b65165e089c49280d907861fb44dd801312421b8c5568cbf001601744788c971a2623ac47283090f3a011c54b8c4506c2052442481e7011220ac3f0806d0a5a095c61886c302f6200435583650cea0e843c7836f03820e2c15981530831079e4978925008e3114148801312421b8c54b802b17462ab415f81491092325c689892d1a020eec0938c8108ce0e640da85d102da08ac0b383b90ea20e2c34581c1029e1a6415c8c31009205d407480dd16f105ee0158b650cd619745bc8b8f046903660488352819305ec0bb84e716ca088a04dc9250bc2249436389bb04d102364968355061e036436a405d80ba1cd4399808d124624942f0826e811b017439589270e6e023202ec8b30d9a23bc496892f05220c7c4908071124e08bc49288ef125a24bc01c88f105220c7c2328921155a01746188927013622c44598d1311d623944dd844b152e0da403886e3197e24a405781e707c2065c0648412845f248c3cb80ff81ae02bc0df405d997e23bc148831f08ca30c404d88b311e2344c47588e513760b8c172892907c21b3426b8921155a2a5c371805d019224ba02ec09b11de0a4418f846516ca22cc3668aad098a088c47884d7152e2484371821917460f0c1ad87ed12520f846408cbf1862311464b8d1311d623944dd805d11de0c7c229892701fe24b202ec1490d560df40a7839907160acc02e40c996ca1314111821917460f0c1ad87ed190224a46228c9703120524355837d029e0e641c582b300bb249449186c7174603c42d085e10d621aec36c86750792226418d8241045e327c336865f01822de45c7881500ba16042ea878f0e76032218fc3e31251094e64b80c1082a05d4129409b925e249404d80471251026e4dd892512461b1c29640998132026a002c58106ba07a422481f5000a1d941978b2f165a13fc18f881d1259077e4968497076e0e141a640c987560f2c0ef80c8805700ac49243eb87720fac1e54467812a1d6c4204465924a00ac36f89228623052c355868b06360e2c64f831088c324b468983bb08c10c4606082b3102a074418844618ba21d44188c1350621115e40a8456884f05b421343a390261e4c3fc40c98746032222bc3b90d4a0e8c69380c9819208aa213c427045500de004803687b300fc00484d086230ee408c822a829f1aac64b814e860f02140ee80da858b201412b42c3993e08ec22b81c2855f1f140c382c5063508be49181a50bd21ea2065c3d9125d029e05380ca829f08bc0a781b282d3206449185070e0e1c2418382af02d1080e07582c28367325c64089290d1606cc18882028587010416187fa815f09c4057444d89e61e1214ac76d052908be640814b0d563204494868b036608bc0d2443f908a0fd21d6c8130e561ffc3c987f8838316941d681c0860b0bbc1824335866a24ba21ec7370fdd10d60f681f287b30d741ec4401990210044944377988a21241bb429982ea057414c43e782960e640da85d102da08ac0b383b907ce1d42109c31b02bb0b5c0ae83ef042510ce18d83ef0b01106640a85d502da106411544278772059a20cc167082f0ee41e583fd0d490fde15683b882a7320415c8c9f02a5077e69383fd03bd08ee64f81c107160acc06081d1102a08ea04bcc970c8621041cc81b50ba204d4115811907721d441c5868b0366) (q (ReplayFast.packedGroup 6 0x562049c92f01c20d7426c851505220b5412b87ff010f1194239835d041a06540f28247004e0b8c253801f049e03ac04280ef017a0fcc049404f925e037c04380e10c9206541ae82470a5a007c363804f043e248a06fc14102760cf46188927059e247c260846516ca2a5c1ab822301c21b8c0718aad04320f0c5bc86850a8e1924043879f04ae1ff440081db197e31145d1852d0fda1b1c36586c30c86248c59782c70f2e0afc0dd80ff0292344435580df0282098a06fcc9719020b240fc814f0716171c2e881350772205414c8152810f11945b2813b02820b3c54b83570446247c0718aad04320f0c3cf82571002050c19e8c31197e311406f892f05d211740b487b50f8232045d1852d1a0232b428e87ed0482190c04381430276037c174879f04ae1f0428e86690a59021e5bc82b5089e1b1c361865b0d0a325c4918675171e1c841bb81bb02d61aac0da858106361e3c04340e382860092070c921017e1ccc01240c5924a188413140a792462cb41fc40818a2a2a5c58e891f174611945b2872104c201160c58024806b1e5c596401f974611945b28081125204f428a8a9706ae088c148801f004a24843718aad04320f0c3f682411902325c6888035003a008416b832b0f5610140a48cbf188a1f8410a403581020a442328473032a060c0828929003e00945568b65027a145454b83570446320464b8ba3163a060412083c30fda05241be8399174611945b280811252249409e8515152e0d5c11183c30fda09044c880c505c611cc0928291032a060c6408c971a2232fc622804507fa1f84013892718620a14185838301e2045c0c482f900690116040813d174611945b289290a2a2a5c1ab822307861fb41208473052206540c18c81197e1f841184025924a02fc39a8326803f11945b280811252249409e8515152e0d5c1118c810522325c688892d032a2e8c65f80010e6614640c58d0112422ab423981830dc601c4045821904820f0c3f6814906fa0e640da801f08ca2d940408929124a04f428a8a9706ae088c5d18291031624843718aad0432090464b8c8107861fb4496814906fa0e6423981950306344465f811712462cb407883f907060ae4345823c803f06fc042801f12ae009400e802100890096178843b0fa2055407080e31246015410885e10bd5007e232851908e606546808733000232fc00f8025003a011619587ab0d1617441c5875107720462012c473032a007c0c1811f12420bc40df8085004a029c022421598620c2a09ec92913221362040c929069a34045d1846516ca0c9454b835704462c740c083c30fda090448f8d11125a24944c88cbf188a14a4272879303f6249c618864306a204f40a281dd0bca17241938921155a1b8c0a486ab042a1f6c0408543055a05c41b981b50ba204d41dc875107160d3c0e0421588e623d43898813032a1f5403882150cd20be422c83d886a324b4131434f99020c6a131c92510261e4c12b871304c50d3649687131026249431089290f26095c131c7ef06a2031c22787b704c50c961ff8928847b0e2c00a4231992e0df41cc8d11125a31144938c31025e053c6918d25071621dc1c183f1046104be64b8c4506fa053c1cc812e806b30c42048465132203142398291032a060c6408ba3094a129c65f8b65188a0b540138093050a0c940778215163a00fc3858181054a137c1c48381020a071c6808d23006a025c268823c84631aac18d8c9f0182171c40a830b0baa0ff41ea813482db0e2c2e38d01125a344c1dd816c839b2c740e682aa81bb08c440c80dc86632e8c390411f832a047a12ec92d091a0da40e4420b925e08b4061819704b905e658e8181041e2a5c556842502f21ae43648733018e082a193c1370025098e47a8856825f06d4097416d8ba205b2097c5d1025d05b6205813482d705c413186ab1906011c622412f881a04d208cc119025e05aa09ac119026a05b2161c43d07f500562e380150585019e005801500cd07162f081c4843f0d7400a821e8133026414840eb81d6247a080c101124900de01b829084ef11cc198893081d303a413b42af855e0ae2190c2710cf108be27f83b482c72d940b1422b963a08ba08cc1190455059e491802b16ca089a08cc167002a046218fc9310d8e192c2f98430820f041c498400b801624c2188c01508c10c2e00a8310860b0c14498423b802a08ea04bc015012d04d600a813486130c9c498412f802a04ba0e1c01503850bf600a82fc84cf005413340c5802a031217ac3e3126107ae00a81ea818700540614125802a0492177c01508f1048e00a812285a30054168422d802a08b2165c2ef12610ad6165893085630f7449841b9802a06e20f2c01503c909fe00a885e842b005410a4275802a1d02129c0150e4d091e00a859e83af0f8c49841cd8d7e24c20e4c01507a1063e416893082fb09d44984169919224c209fc8cd126104463ce893081eb208449840e9905e24c206fc9310ca61e9407a40cb924609e42678a97155a118c1a740878b2a18b40e082b10832078c68881f70776109a00ac015125d00e6056828e802b005449289210c96004a00ac087002a24940238928802b24a400a8309123d005600a89270e560f8a00acc81124a021c00a8309152e00ac3ce835d0072037c3668aad04322e8c5b2835704460d641ad87ed16f2) (ReplayFast.packedGroup 6 0x32fc079801312462cbc4908aad00ea1b8c1078685081e111c0068a97065e0ea44948047188a0d943e281f9036a320415c81c1071600640c6862d0249006614880050c9a004c490820101e6248c0d1892f08e606bc3cb87d2801b249405485e50bce0b3c494400585222e8c232803512422ab437180050292009c54b4005800a249c00685291251003600c800d188a00146178ba308ca2d9458e8225044600d4556820f07861fb432183650d5605dc1d8892709aa16cc6808cbf037a053c03681b50716049201ac005124e10dc4944019925e0d7400c8247000a249c3958035017e24a201ac027152e2cbc0068005124e0a4449784651746248455686e3065e02f400f4027800a249c006815905de24b40298928803324942f086ac801b249449786ad0bc2248c023892880132d940b8815d06e100160028925125e24a402389230bc21ab2002c29108ca001405d8a9701622b04497835d08e602646808009125a24a40708c81001a2494000804f0c761ab2006c08503ba24b458e818108ca2d945d18225044609041e187ed124a32fc02780db04361ab455685e70292085c11887ff04ad002649483bb0522119458e800501762a5c0c08b65174608941118241188a0f0c3f680b7017224bc1ae8473013210246808cbf001208b413f856305ca05640138c8118620a140068465052224bc1ae8005045a11cc13f802708120c64246805f03fa07fc16c83bd04ea0294070400d8a4a0be41b583f302361e2c15582df1a26025a004c291125e017c00280b7017210241ae846503fa07fc2398793102614a4116848d04fe1fbc17680270e6e0c6415382d905ba0ef4199893b03620d22002c925125e10241ae8005046e0e442398009024610b41ce892d12520004126804f0c761ab2004c2e3000b24a4002881902c21ccc012400585222e8c2328b65163a0894111803500b62a5c0c083c30fda117c492892f06ba11cc04c840912ae07f46808cbf12422ab43718149088e024c178822d001a129c0028047006e0cfc4918b2d014e06fc28483a91902046c1b38467011e0e3c222829b036a04a4618818703820e2c0678b7901a607d412d812c800b0a44492892f08ca00d402d892d01260d74239809912420bc44ab800d17462d9458e822504462a5c0c083c30fda117c3718aad0292111c004846516ca2ab41488b1d006a016c54b89210dc62494497809306ba11cc04c82f1045a007c5bc808317460524112822303020f0c3f68c451092129c4ab800d08be111c20481fd03fe340465f8797037e046c1b38445053607cc6408c3102d6050404781c1036a0e2c07582910dc62a5c492892f17461194002832f00320104024806b165d03ae3c7862d0249002649185e1113a1b1c07781f10bd60d0402a870d001224b42e5889d08ca0d7423980990812340465f811b06ce0e3c14d8c81046223d40fd8184801306fc17c80090671034e0758203022609f2067c2a908b5024e4908291125e10241ae823907220f5c07c83db03fa07fc11684a70409018e497840904720d9c148807105f1016e4968925125e014c02382a11245014e492804f00b6145201ac92f00be014c17d8563125200d4497820102a610ac34140358a2a0a44232892f06ba11cc04c840900be014c1df83c1020a320449481ff03fa04e4199811b035a12b449082f1006a0a2c62c405f894e121c168405392520a440aa833708ca07f40ff8063125e0d74239809900a61074491805f0472040c1508c8108ca2d941488b1d044a088c497841d08720f0c5d1841b04823114596892306ba11cc04c840912ae340465f8a970536033c2178c3100e6079c355808f063606d40e0838b06220e9c1cd827480a7320449280530bce1ab202fc291124a24bc20e89230812255c0ff8367035a034c3638101019e0bf2029c29103fe07f4031815500be034c0298291066e2494356892f081217940a682170506145437c405381260a44497840906ce0cdc029827305f9014e1488465125e11cc18b81b100a6102405e82a481270a44497840906ce07f40ff806302aa017c069833712ae033c17e405f8522043c2328925125e0d742398099081206b41c783c10362046c0818b8d02a6017c2f385e5042e024a0aac29108ca07f40ff8063124a24bc1ae84730132102420883bd066606b41e081b1023624a46408105171a054c49082f102aa179c2f28217012505564978409035a0d741e081b1023624a4640805e8127145401a405f88ca0a44497835d08e602640a9892105e22e3408280a9006b24844978a97053600d401b82fc806b340465f8291174611945b28b1d044a088c556820f07861fb422f8149088e30c40a5808f036a24844978c450d560c6c0e0838b024a024c3168b7905fa00d402f4153924a24bc1ae840904021b2440c83c7125e179c2f28061042e0b0a0a0cb65010605243558433055d04f61ae825303420722074c0e9009e0c12074c2ff056e074c16580e9052e0ac43a387bd074504b631681259a02078c0fb83eb026901ae204835d08e61e5c3e9812d037e06241b3878b0472056c0e382f1051601aa08fc5190c36071208cc2570f3609ba077c89d045d038e492892f008e325c5d189270ffe30bc65f872b01e2096408a81a507d1037e64b86990d15023e1cc86d7011d01b664b818d0606327c03640bd85de)))) (q (q (ReplayFast.packedGroup 6 0x1c6188017001e344c44e80711a2202bc0df879712521b1c369823f034a040454b8b2d03b2142417c820d000203dc2398c9716ca32fc58e822b0296029c0c3868b193e0e2c15980c103a204d41dc81cf0c0a162400d833f04920144253842905ce05fc25784cc80370004027811e802f130423a846512522e8c64b8b65080a0e646558cad0d4e052c3f185431082190c6228069045500462328b65098a088c10c83c2801f001c618892f052211942f08929000a2ab403886e31746000436382a1152e003c0ec879701e205240a580110a32027a008ca97000a2ab414886e308ca24bc5d18797029230c42f08929000203dc64b8cbf125a1234053818704761a9c1958383034a006c27f8623083e0232007c6c7125e0be41ae8473000206fc17580af046e155c4968255113a172c166807d0245001e1488c31098224bc23285e1041a24a45b28005155a131411186e31746000407b8473192e32fc0078017032e046c0618445094e1b1c1508a9704d60f0c3f6847504d20f1c3568649018e1ac435d80ad02c2320440b80070022311432181490d560c6c42083a1005208ec10381ed0706134c1bf85b10b7e21e4275402983ba24bc0008d111a26035c1a240118d8e24bc02384430529001e21a8284800b1b3c494852d018e02fa000c92f124a000449185e11252001461887ff003d001665f8ba308ca2d940008227124a248c2f080cb07861fb46408005000e2ab414889210dc600441508a9702920df449486c704d2192432380db192e03c4014835d08e601f404c83830d160e2c680824106ee06d45bc8c450282327c0e1401f878a0462008c007124200141ae8029125211cc1488267003e03b41628086800f249400089230bc224a42b780c7017d001649280051242000449185e10ade24a40f7864704350016014824d04da001c2538001124a10242328291041a0d74494800508e601c401b833f04421f4c0ee80ad02360f341b3809905ce0e3c222807b0e3a08e409482f1038e012c1018429022602ac496827d12760b841bc83290ffe156c3cd879f0941001e014822d0332001c126820a800f08b40cc8029032e0be40008923124a07ac36385e108120d7423982910bb60cb40b7820b00220b8c11b80af0aae019c12e839504aa172c09e8184800300a40168291006a24843718ba3155a119400280290f2e24a4492804700e203fc4968053152e052410f8b79163a2d941d982ab009e1314111820f07861fb41208409000209c417c803900c6039c1b381c700b60a0402b400180760a4401a89210dc62e8c556846500521e5c4948925008e01c407f892d00a62a5c0a4821f16f22c745b283b305561314111820f07861fb4120835d08e6017c01d8929174611945b28925008e00d455684c504460014014829112421e5c58e820f048232041e187ed0dc601c407f892d00a62a5c0a4837d011e087c5bc83b3009e129c688820d06ba11cc65f864d08a21f4c00081af046e090c31d811d033e0bc45c6855d04d216040b0824503361ac435d81b70572204464b82c704761a9c003820680bf026402d824480af0c1c02b405b9a0232fc4948c8106fa023c0da8d11125a31142328c9704621354200838b0ea207dc09a83b91a4634941ef887710ea0e0c146827b002900ee6808cbf12522e8c2328b65124a011c01a8aad098a088c014829112421e5c58e820f048232041e187ed0dc601c407f892d00a62a5c0a4837d011e06d40278d11043e2de4622835d08e61cdc3958747186207740a082eb037e00640d7823704860e2c08e807705e21d44118831505ee0c4c0fb81fb024606e409a81a901420fda01ac929103205843998024805b08b403c8199032e0be2014c925125200a4497847306ba03b449387ff04ad00a649489270ffe0e1c02f8c971902249c01484d500b630bc62286ab0636327c01a8a9706ae11945b2822302ee2e8c1d885b316f2340465f826b07861fb401d81bd029e06d41c58125174624a46408465197e00b458e82aa803f07ac0ca80bd003d00a601a8a9706ae11945b28223185e24bc5d1805b1252320465f804712462cb413c83c30fda052c0398929125e011c5968035152e2c74217805b190230bc5d1846516ca0d5c111827907861fb40a58923088617845bc805f192e32fc014806b07161a2c0d98175068501ce1fc818700320e2c035c929125e011c01a8a9708ca2d945bc82c11a0232fc1ab822302ee30bc5d183b104f20f0c3f684751902016c0a5808f036a248c22185e100be0c44071812480bf249c2948928806b01ac4978ba3185e24a44938437155a13142328b65044605dc1d886b900b632046808cbf008e311426a852904ce1aac2d98c9716f20c6c64f805f006a042c2108b2f0fda003401d81b5029e0e2c092802d163a2112035c2a11245017e4948053017a24b202dc927125210dc1488aad125e2494494805b008e248c59684cf0bc201cc02f82be80b70a4449086e3155a249c49484651746016c05e892d00a62a5c0a4405f81522a5a02dcba308ca2d940ca8b79006a1c841358684806b0d74493872b12521ffc2398b8d05b611240cf807f06020392013cb6506460cea00cc1c112510036493892f008e14a40de40058522119458e822516ca088c0bb8ba3000a06745c6819516f210843f682930c9a249449782011a02) (q (ReplayFast.packedGroup 6 0xd5c58e817900de04141118ba30786090455682ab02921fb442486ab001200d40b68019190201ea001c0170522003c0018131125e1074015800d0402255c15e86130a2e01842f380330bca00c4003800d057a24bc0308003083a06440c982f90669001e034806d000a001c009847d06c6248420481cb00ca0162006c929002a0b140068003125e0d5400a892f0a2a000c02d8921001601d4066847d00090036148802b125e045c00183550812003420e801b003a1c7c00a8928803b007401f8043008202cc3ab819305f21cf4494892f06aa0a44497801500b62484098841d03be013c035806700761d1c10e805501b90076148892f022e24a400a82570ffe0c8404280451241003e24b8002801b0a440098790800724b400180571251000e148892d005624bc13b8929003a03843cb800f0306008c1488409124a047413b800d071a0d7c0c980031252012c0c1400f852200ac5b28015125e011c28a8a9706ae088c49680e10412022c65f8c97188a2e8c6808d1103d2008415d8049163a020422a81810dde0f0c1208c310fda1aac321807d02d606d40a7838b0ea2003c2ea81350772348c69288770706030464f8c810635008e11b847a804300ac5b280150a2a2a5c1ab8223125a32fc6228ba31a2207a434c8c81163a02040c083c304821fb42028095036a1a2c1c58751001e17540608135193e0ee41e9815f06361aac61887ff0e561fc200ec92f1252011c03c401b803624bc20e8131005e021c24b805e803724b46888929003a008404387ab1a02020c16b80230656006c497804700f1006e640892f008e31145d1802b16ca325c65f804f0a2a2a5c1ab822304ae1ffc61884c10b6610140da85d1026a0ee43a8838b01be210432187ed0786006c135408780ae24a202fc3b706c6017c494402f8042007411c802e810700544944033824200ca006c00d00be24a203fc0c1024901f60b8803480f72d9410982ae80f3000407440778002073203ac001046901ce000810680170004005407180020f9a037c001061101b6000834680d7000417940698002002a033c0010219018e00082f480bf0004044405b80020b4a02bc0010255014e00080a280a3000415a404b80020dea01dc001063a24c201cc00103ad00de000848e8063000414e402d8002063a014c00102f9009e0008168804b0004187401f800204fa00bc001069500560008110801b000407a4007800214ca002c0010a41000e0008229126100064948291125e0d7400289210006248c00f8015124e1ffc00084d9043e1f4405281648003249449780031246011c65f8ba3000a000400a82a312421b8c5568465152e05245b2816701220f0c3f68c45185e249c29484d50c8605ac0a7838b0482003415986ab003e1ffc06c811516f206ec2c0806d00de001c689800e802b007c492892f000a248400080150ffe1bec4468017125a001c0ab80d10b990056492892f000a248400189230f2e1194106816716ca2e8c5978aad0122011c1208c4507861fb43718001197e30c4321821f002e2de44968d11005a129c0628053192e2a5c01b814903761aac0d383a1029e0e2c1598051002a31143718465152e2de46408140802b005464f83ec800f000428c8006803f0014492892f12421cac3998735124e001c49680178006248c3cb807101fd001e0018923125e011c000804f0fed001640c81610e660092001c003000a11c2001c92f0052249c002800100060a443cb821f000e12341d74007800e24a44978003000a0a4449285e10052249c3c98001062a0c341d78045002e092c12883cf060e039c40f40079252000c49780050522249402380710052249c0008007075e05ec1e782f9046e03ea003c00500020e4c1cb811e80070a1c4948003000a1e4c0224003974624a40148c31003e0a842848465165a2c74119834316ca089c55684cf07861fb40ea8371098211d401a892f197e000c4928001007600c42f0889d065a00e2001cd13124a1784025838b0566003c0018c81030e18b436380f1004e110c003402788ca06540148c31124e31143c783f108e6060a001c00509ca32fc54b89251a2600a4618801f068611945b28b2d044e133c1e187ed03aa0dc4496804b0716130423a80350566003c06085e10dc624bc5bc86c700ae051c0a8800302be13fc31180fd083e04cc497892d06d200a4618801f068614242328b65091a110c1db8c4503ea009c181829e80af2de40148c31003e142454b86e3165a24bc493846516ca32fc64081870c5a096c38285cf0eca027404d8c4480a33444007404b803e00a461880191902061a01dc005075e000201cc0050e26227400088f50b9607ec203403583f224a200fc035003d00de0d5891e806b2494367852d0c92191c10d8928805324a42948004803f2e8c58e8aad041e14242328b6507ea0a84155400f902a175420b8134800b24940024007800e003c220401b8436051401240178276050c137401189aa1002007c7610ed60582003c7630eda0582002c00512421b3c2968929018e02fa002c005124e17841e289290ffe0462002c00512521ffc2f0801e800b3204003829100e224bc6188ba3000a2ab400887ed0bc224a40008017001e344468980af0a3206fc0ec86c70202006c1478201026e14ba00dc92f052211942f08ba30dc6001455680110fda) (ReplayFast.packedGroup 3 0x1c4948015125e011c28a8a9706d609ac342835704460f0c03a892d0e6e0eec6898cbf1a02325c007817300c601dc5d18c811862058c207824100e1003e0158b6500062de40038929002a24bc0238515152e0dac135868506ae088c1e18075125a1cdc1dd802f1a26032465f8d0103ea21ac14981e10fe232043ff8c31066204ba004c335163a01bc5d182ab030209845568241029202d402e8008801b0e2c03f40099a2634046228c97190202540978399186200440b64007925e00a41488cbf0006002c00b802b04be24bc084802500a610245bc8b651252011c6228079075a14544968c31152e107401783350dfa))) (q (ReplayFast.packedGroup 2 0x14402780e10e8e100c31d800d00020c7a006c7e117461b8c1f08aad04d6095c59780d51862090401e83c319021ed41328141009a058c04a8cad0032327c1cc828900190026148802b16ca001c4948015125e011c28a8a9706ae088c65f800300ea2de44968127083a00bc1dd8105001200ac5b2800316f2) (q (ReplayFast.packedGroup 1 0x1cac01c892880030a44001801700162de40158b65125e001c64b8929002a011c03a8037000a3114680801f004e145465f8a9706ae088c004806b005a) (ReplayFast.packedGroup 0 0x249400089230bc201ca000c001124e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008008000008020000400000000000020049000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008008000008020000400000000000020049000000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008008000008020000400000000000020049000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 84, 87, 90, 101, 154, 173, 183, 207, 219, 234, 250] 0x400040008008000008020000400000000000020049000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
