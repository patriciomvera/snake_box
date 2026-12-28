import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd8daa248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb956b236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x85)) (.fork (leaf 0x1722c454889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xf25dd256)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c678c7)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x128820)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120890)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf61d439863) (leaf 0xffdf83ee)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xdfdb824c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12e8ac)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x138840))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xeadce252)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x140850))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd159b244)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x105e04262)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10c177) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc48831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdc5b1360)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11d80a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6704e)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12d82a)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe75c738c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcd593242)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17e2ec578ab)) (.fork (leaf 0x16a2cc51833) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e899) (leaf 0x144858))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe25bd24e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11f88e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744680d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb5563234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd55a3246)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x108e0a264)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdb5af24a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c718c7)) (.fork (leaf 0x14224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbc5712e0)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac668cb)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe65c5388)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x101dfc260)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d459893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe0dba24c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc3d802fe)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xfbdf025c)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da39471865)) (.fork (leaf 0x15a2744888d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb355f2bc)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x123816)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e29c4782f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x107607262)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e43a859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12681c)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc05792f0)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x79072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf85e925a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728e3)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1298a2)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x108153) (leaf 0xcf597242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc4782f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x103e003fe)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x116a2b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc758730c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2b45288d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xfedf63ea)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x149862))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xf05d9256)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738af)) (.fork (leaf 0x17a2744681d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x124818)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xa213c2684b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x109e0c416)) (leaf 0x1be3746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xba56d236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x87)) (.fork (leaf 0x1d22e454889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1a233c668cb)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3945a875)) (.fork (leaf 0x16629c51883) (leaf 0x14585a))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe5dc4250)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x130830)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2d459833) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x145683286))) (.fork (.fork (leaf 0x10815d) (leaf 0xe05b924c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xfb5ef25c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13a2344580d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12a824)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd259d338)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106605262)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43b859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c638a7)) (.fork (leaf 0x16228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbf57723a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x6d05a)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf75e725a)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14685c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe7dc838e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x110197) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xce595242)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda19416825)) (.fork (leaf 0x17e2c45782f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x1035ff3fc)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744c821) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x19222424809)) (.fork (leaf 0x1622b44682d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da39462865)) (.fork (leaf 0x15e2444788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12b826)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd5da4346)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10960b414)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23746d89d)) (.fork (leaf 0x106a0b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc54831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4781f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdbdb035e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbd5732e4)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5b036)) (.fork (leaf 0x15e2b45588b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b235c6a8d3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe6dc638a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x121812)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be36c6789f)) (.fork (leaf 0x102a03) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762d459833) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12781e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc4d82302)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xfc5f13e0)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd45a1246)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x132834)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619268))) (.fork (.fork (leaf 0x17a1f41e83b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x143856))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc157b2f4)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf95eb25a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d639c71863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738e3)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe9dcc252)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x122894)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1318b2)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 62, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023846f8a1)) (.fork (leaf 0x2022043c841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba354668c5)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e821) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe45c124e)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc8589310)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xda1341680d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f73ec)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8569236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e460881)) (.fork (leaf 0x1722a452889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf15db256)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd7da8248)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x10a60d418)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4780f) (leaf 0x125643274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x7)) (.fork (leaf 0x1d22c454889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d639c728e3)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee39c6b8c7)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1101a1) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1288a0)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x1005f93f0)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xdfdb836e)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a62cc49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc5588b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xfadee25c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2744688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb1d5c2b6)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1131a5) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xeb5cf252)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722844c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105e04406)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdcdb224a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11d88a)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x6a054)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be36c6b8d3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe7dc8250)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcdd94242)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2c45788f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1035ff260)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac578ab)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e23a473869)) (.fork (leaf 0x16a2744c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc658523e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x15222414809)) (.fork (leaf 0x1da2c45688d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744680d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xeedd63aa)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1161ed)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd5da4246)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10960b264)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de39c678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdbdb024a)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c718a7)) (.fork (leaf 0x16224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbcd722e2)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5a034)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce39471863)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be36c678cb)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe6dc6250)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1025fd260)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e821) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe0dba372)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc4581300)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x14620c11803)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfbdf03de)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2744888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x107147) (leaf 0x11a804)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x110a1f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x102169) (leaf 0xed5d3254)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x123896)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10760740c)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e434859) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b448831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdedb624c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45582b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf8dea25a)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d639c718a3)) (.fork (leaf 0x19623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac738e3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xe95cb252)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1722644b889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122814)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x150870))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x131832)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023846f8dd)) (.fork (leaf 0x2022043e841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe3dc037e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc7d8830e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb7d68236)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1622a452889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xf0dda256)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124898)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x10a60d264)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc56831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12589a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x4f01e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf3de0258)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c668cb)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xe65c5250)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1308b0)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe05b9370)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xfb5ef3dc)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd2d9e33a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5382f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x106e06262)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43a869) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b454831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbfd782ee)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x72064)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf7de825a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x129822)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13225c4a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xced96242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x15a29416825)) (.fork (leaf 0x1de2c45788f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x103e00260)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021fc3783f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17a2ec5a8b3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822844e891) (leaf 0x148689510))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe35bf24e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc758723e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xfedf625e)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1da39452865)) (.fork (leaf 0x15e27c4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622a453889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12b8a6)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd65a5348)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x109e0c264)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x108177) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c457831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x114a27)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdc5b124a)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbdd742e6)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5d03a)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe75c7250)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121892)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe260)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x104a07) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12789e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11f80e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xee5d5254)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd4da2246)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152874))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1328b4)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdf5b736c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc558a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12e82c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xea5cd252)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd0d9a244)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x105603262)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x2023846e8d9)) (.fork (leaf 0x20220430841) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3946a8c5)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e821) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe45c1380)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x120810)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8d6a236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x5)) (.fork (leaf 0x1d22a452889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xf1ddc256)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd85a9248)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc568a9) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10ae0e264)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c0bf43b18e7a234a1d6c74311a50afe15f8990874b064c20e407f80fe13444c6420d841a263a1d1c3e713310e7e40b85008103263426880808737262423788e90b850e5613f827b02f90a06141828087271f3c0ac87d487230624317854f0a910e3e4c6811903910e062b785f286ff06242a785950a910dc638f87ce840f08344f5820686d71f5c52187d486d31da4520876c86b3217c430817e86971dd43b981828693263c21581b102a6080a1a3c821104e26921a2c40712c62632192c7df06490d0e408880b13490cbe4a68719116a2262196c15f0f6a0c963f1818285030a040be432380fa0702190c56f10c2152218ac5fd145217da181c0e101c6060217fc94712660faa0afc9930f62057c3da42fd85aa0b4c0be4241932a1e0c12042f58f06200a179c2c305920602174ce211c61085e10b8c7a85c7085c63c42e1842e31da16dc21718e906660cc8b8e859f06645c642b983322e2a15bc19917110ad60cc8b86836b06d45c042b1836a2dfa154c1b516f90a9e0da8b7a853b06d45bc41b983722d8a13cc1b916c109de0dc8b5e84eb06e45ae427383722d6a138c00b16a5079e0f38b0284df079c580426d83ce2bfa134c1e715f9068e0d18ae2837f06fc5694263837e2b420e8c1d11589067e0e88ac283372ad40cd819f154d09860cd8aa284a72614269424d930609a208ec983023902064c18080849720544ca424984c6265a123c721112d090e4ca8797048320943fe423f8ad217ea114c5ff0aaa1722110c18709621e44252421f81b2261a10dcc8d0e46323a10bcc6f000231c210acb650aba2d9a108c86510ce05fa0ffc9890b9617243af8471051d009e1488027053107ee4c485c9141e171a0f6cadb15ba078625d898a83732d5c0c48b58836b2dd42ba8b7683432e445c9819d8b2226220cccb83031a2e120cbcb431682274458c400b960e002c0f281e7167a065c5798b031626002c0f381a3167a065c59f8b25164e2c645878b0103da2bc20cbcb2f165a2ba44e48aea801707ec0ff81e7160a079457b81e115ce06fc56c81b9033206740d081b5032e002c7178e2d14d1002e0058a76832f065c54241b5836a2a3a0d0c1a1153906760ce8aac8333066455e41b983722b2a0ffcb07162d07ee0f381e503462ca45958b19160e2c4c5818af503db2b8c56d89c515b9066e0cd8a91030a2a4a0cdc19b1529079e57c818b15f507960d181e115c9068e0f281e70346067c0cd8ab715722ac45528aa715422a540698a9283cf074456341e5837e2b520f0c1e103a206e456441e1837e2b5a0e8cabf00062b020dfcacd030e2b3a0dcc19903462aea0ccc19d03322aaa0cec1a1033a2a6a0d0c1b503422a320dac1b5037238b47158a668373002c53a41b5832e2a0a0d1c199033e2aa20ccc19d03322a620cec1a1033a2a2a0d0c1a1034638ac7148a648347002c53941a1832e2a020cfc19903362a5a0ccc19d03322a220cec19d033e38a47138a62833f002c538419d832e29fa0cdc199150e066c0ce8e251c46297a0cec00b14d9066e0cb8a7a833306640cd8e271c4a29820cdc00b14dd066653e8197930629e2005c97f14d500260048a0d001506560048a0b0015064e0048a09001506460048a070015063e0048a010015001e00489f10015001600289b5000d063600289b3000d062e00289b1000d000e00289af000d000600089ad0005062600089ab0005061e00089a90005061600089a70005060e4c28981134106064c1897f133d05fe4c08985133905f64bf8983133505ee005897d001105e6005897b001105de4bb800a82eb25b4005417392ce002a0b8c965001505be48a800a82db2444005416b907e002a0b4c83d0015059e39b800682cb1cd400341638e66001a0b0c731000d057e397800682bb1cb4003415b8e56001a0acc729000d055e393800682871c9400341418de2000a09fc6ef001504f6376800a82771bac00541398b0a001a09bc581000d04d62be8006826715ec00341318af2001a097c577000d04b62a2800282571394003412989c6001a093c4df000d049626e800682471364003411f89ae001a089c4a3000504462508002821f127c001410d893a000a084c497000d041624a80068203124c00340ff8922001a07ec48f000d03ee246800681e7122c00340f18912001a076c487000d034e22c800281a3001c22b8004819f001c22a8004819b001c22980048197001c22880048193001c2278004818f001c2268004815b000c22580008157000c2248000812f000c2238000812b000c22280008127000c22180008123000c2208000811f1054004408d88260022045c32f0011022613b8004810f09d4002408584e6001203bc271000901d6126800080d7092c000406984860022033c23f00110196097800480c704ac002405f8252001202ec1230009016e07f800080b303f4000405781f6000202ac0970009014e04a8004808f02440024041811e001201fc08d000900f60458004807302240024037810e0012019c085000900c60358000805b0194000402980ba0012013c05b0009009602c80048047015c002402180a6001200fc025000100760028021000d006e002801f000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1ce2218c765132106560ca84308bc31a844c745df8d3a263a2eec7b71325176e3d9899284a701fc129411d8aea0472127c001049d175e3da89928937000c24d436986d226422e7c76f1321173640389948b931ffc4ca45c7900226521a7c34f132d0cc60c4810285ef0bdc4c942fb85f6264a180c3011325063e0c783308b0f06342c345c5830e01b2015c1850055170e40289948b830d5c4cb434d869a265a1a9c353132d0d461a8899686ab0d544cb4061800601822a4c1890a91070e0e1898c838b07144c64245800e09120e3c1c7131916fe3fe89948b7b17244c445bb8b8626222dbc19512e516d649289988b6300244bc45af923e26622d5c6a3131d169e32d898a8b37249c4cc4591924626622c4c9211331035e06b898681ab03544c343e587ca26622c2c209131d082e105898e840f081c4c74583830e129228ac515130d10e634f898e84ef1a6c4c7426d801210e20e8c27704da2d2c0cb8b4116862d342958b2f16662c7458381d084db09b42c1826d160e074458f8b0904d213dc0f68263033e144c1308a9f13762a822c1cb19163a2c1c0e845819a621244699457f931e1a7451886a08513262c25c89330aba196a143c287051205f22bec6af097214122bdc9950ffa291c2504579978a181c5e3442d871a0e8447f842c866f0cdc0be40db81b6261a11fc5ff047d04be18a812f0c06060a2bbc8ff11ae292446745138a262aca1fdc3fb1be9158e1fd8df284db09b459c41ed83da2b7a27bc4f715d9158647a88d68abf37444808dd28ab733841658ce28ab3305c3418c188aaf262c33e85550cc5154e69887e51a6505064ca87ff0282128a03bc29100ee0a4a2a8c0050301153662a823118a5151e6128c27182e306460689ed18091516670877719c5150e336898c8a831b5c34d453f8d5a1a7229ec29913720a5229ac25f05f114be12f89928a5b1b444c64521925a24ac4d2451f932e24cc49b899304be0d3a28ec9950686128228dc7e10fba269228cc99704be0fe41a742378b2a16740bf42318db6263c1188237131a1b9c4c34517836606c40be445d8ae617ca138c30b0fca264a0f2c99706660e341a741b9830a11720dac5a90b4205fa0d1c7910f1a05fa0ccc9951002293c3fe400b8a2e14640cc81b5037e2dcc0dc800b160e068c5878271032e2c82005c271032e07945928b3b00162d5228cc1a11739145e5d78b9e84f306845cd41bf84f2145c1368b3b037e0794593451796a209b459b8b2d165e2d3c5a189d3168109b60df8b23160e07460cd8b0a837f066c0d18b10833709b428b8519037e0744289819a8a3307b4570451789ee2bba289c513130e2ac42418aae8a272abc0288ab08a1f31840038c628a1b326c0028c9c89fb26546548757195513e64ca8d631056358220ec9971b8e0e846e443fb932e10746f883fb1bdd107620e899884df38440ca8e1283cf38640048e1a83cb068c58a81e709ee079457941a384de13e40f681a289f313dc57841c18382263227bcae900fe2baa27acb41168614ec29a818289e7336c6778cf119c2338c66a89fd199513be230850089db062c0c044e988d2172a273c5690bf1138e3bc84e289cb369c1ae8da889c71dfc0c144e188c2117226fc57500fe19ac0e044dd8f5e264a26dc659131504be2f9812f0bed0b3616882cd0301136660b8c190d22262a26bc999123e294449241c9839226321fdc3fb132d0fa61f4899889a726644a88857123d13462e28988899f1e4c4ca44c18a4a060a043c299004e265c1ab834f010e018c0c044bb8e421f6219fc74b0ea205fa050c0a1014605f2160c341067e05f215ec991057a0b044df8837130d12de1798292840b081410789ef0d49128e3d88992877b1f641de87ce8943200c4ca449f91d223ac4cb825f0521121629989a480a301442428990893b305c0ed8c188933341c3d38d08892f14f429f89a4876f1e941db441d9bde37c420e8935132512562fd8a130bf1124e35a869c89231fcc3f68182891f22bc45a89a4891b216c42c817e85770aec4c84463905e118a245cbcb17c10e062c483808913149c2948434890f1c7c239c7d9143a1f4a06ec0dd130d11b63dc8992821f1324087836a88d71f6450f87d688cf08144c7446586c6268a06fc9870466037a231c6e912f1116e2b7889688b3376c0c88ddc88af242438c89a50fd61f6222ac987045a037a1dec1250779114e4c7822b07b511466d38da9117222ec0c1444f930e08e406f444d81be261a225c82906d5112636f86e3043d03664c389c701b1111e2c788d480ff01fc2678986888b341468c44439ada063c6b7443b9bf610ea220c9870466036221fc9ff07d510f633b898c876b0ccc1f2426b876a09aa20dc41b1c0910ee20d8e02886f16242b78390886b253c4a489a48867146c509851c826726242e281330b8510be44c8a5d113910b62cc88d6882b10544c6441392ba104a090c3b50241109630085fa883f180430289a4883b37bc2008df0883737fc0c98e00883318f431d817e882f0d6448f441592a6104e2b9866c881b163c4c786b50dae1a7a1fbc8250fad0f6e4c781a904050f4e2c788da878b04a409a8182878317cc51685f4849b1c8c12643bf9312170c51685c0877b059c0c1439f8d6a0e7a196c32d1325080e101898e877726543cb8825100d0ee636b869e876f)) (q (ReplayFast.packedGroup 6 0x56e0ad889e8edb05fc246857106fd1dae05b80b105f11da64aa89630c311d9e4cc87970ec51d964c4817f046e153c07f4763933225542c84761942e140a3afc5270a5226923a5c9930492128e25c84a28e8f23a41e947418742265a39fc991120a120421841358b4e04d4305431b8636207c4c947398112042618881808203042408084fe82b7056c44b4737870e268a384c98f04561c220b1c5ff030504963e781630fb204940c14735899a1f3a399cdb31b2e366a0f6c39d07fe06520cdcd111a4a34e20cbc19b032e07b2398cceb0e5f32fc66a472d8e0a1342380c70113211cae3f184c30fa91ca66c58d9a8e4f24744684611978a18445e341a797de2fda08fc125023e175a0d2c1a5034e05f2392c07b013118365e2860d178d1c6e10c82131345152e2a5854881e715cc47f845d01e617ea388c67b0e211c5e4c3823301a91c4634089a48e1f34a469e470d98fa092463f470b931e08cc384c14b0405099e133824e82c7264438a87d902c6173a383c22d07b50d2e4c8834b03061c542e740ff8b7603fc2de470591be239c4d247039b3e36c2380c72111fa173a37fc27103011bf628784f90836144c130843b05611be648185b08def19fc0c146f591d21bce2c788ff11a51bc65fb8c0c8ddf0c940c187150fb11bb625685828c2f26342b3867d0c2d1bae2648582874f0e9c1c246e7903611bc372c4b90d7a1402112c98f0426089410346e3931e084c11185848db7100c4d146b18d6a1ac2200c9470802264a366c5230966141235dc6ad0d561a9235bc1c313b20712359c6ad0d63162c352433787f20cda2d1c5a30b3e05fa355c5970b2605fa351c29313ea0a5a350c6ad0b321a9234fc43d145617f234ec14b13120674249469b846208ac2f043378802162219ac335066d06b60d781ad02f91a6612b824e8d2f0cf434ac3f907dd100620089968d2700bc0a7802a8d232654346c7550b7d1a2640a831b13251a164c7858b0d5a16aa33bcd891b3919d66c48d98857335f46ac82b88ce734d46a346719a1a349a337cd0d1a4119b66738cfc8a7f32ec66842a79976335a131c263054d143660e8c3289fb307461c44f7856a3022274cbf3181113565f98c0e853b0a745f044a5974a2ef222ccba5176d1076174850d183d0ba615a84fd18150ad615a84f717e90ad614e84e917c50a760d082b5179906860d0829d1771068613981a1174d05460a5898f02a214fc4c442cf8f3e12b40c386330992129211ec96b09a9020e11e80828337066c16741ed83362ccc0f68459169109ce0cd827305d22cd21fdc41d07f5153620e854c8a1f143c2a6466b9b4636da333cda51b69198e6d18db48cc3360c6ca465f9b06364a32ecd5105c1196e6978d428cb334b46a146579a5e3502329cd2d1a8119466828d1a8c9b3374679464b99be33ca324ccdf19e9191610d8cc6842f30fc10b46439882085a31ccc15185118d660a8c2a8c632fa45ff400b80162f62167cb3304e5066e167819b16190b3e5848b1e83cf38240f342b19c0e079a13cce091c1909867038e0c837f06fc5e0400b837e002c5e141d184c22ea20dfc63104f20b3c15881d1037e2dc2318c2611759158e1308baa83cf382c0f3441b9bfa106a1fdcded07f515366f583fa8a5f37a42b145139bce158a20ecdc50839143e6e1841c89cf370427344f99b7e139a171cdbb05c50b866af82e085b7357416d44439ab6110c27c8d668887110c6b9421b9916086a15bcc89056d0aa664382a8854f320c153421798a2085a13acc4f04e909a6626826884c73124131450d980e13f65f884f797be13a65e482b5976a0a760d08ba284e72d1c0f641a188b2068415a829d16d22d1413941a183422e5222ccb3105d32c2458d419f9542067a137ca9f033d079e17481e704de385a0f3c1e71c3d0ba6174845904de385222cc1e71c39107622c8dd9083a373a22cc4591bc5139e2738dd7083a3732273c4591bc10b8e1718dd5083a372a171c4591bbd0b8617084f91ad50b862218d7685b70b6c27c8d6885b7110c6ba42b9857213e46b242b9888635c210dc2b905b6086c64c42db8a1a329a15cc4fd19690ade15b82b90436325a15cc50d19490ade27e8cb285530aa415b821b19290ade2868ca2855313f465842a7854e0aa410d8c928553143465042a789fa32ba10bc217054e153462f42a78a1e31b213ac2e304ea153462e42758a1e31aa134c2e104d2153462d42698a1e31a2131c2db04c6153462c42638a1e319a130c261057207445b682a884c306845cc41ed83da0adc153827516d507b60d08b96833f09a427b81ed04c6067c130851286730ce44cb432b906e261c19588331321115e47c8456880f101c25d41038312051c08d81028957061c25584a489c317fc27343b191d20ec21abc997126e24cc29783568137262430184e880db061c04d807d00d9118e0c284e080130024231422984522622142c27d050a090c4c8432183120c82110c6290441186e2818a190a1108264c7846713be08221f6c98b0cc6286c33043e793320fb44f583e681b3036406e443790c210da04cc18b01310fae1f5899887c70f8c4cc461987da266230bc67513191856338898c8c17197c4c546098cc6262a2fec673131917d6337898c8bdf172c4c442f985f2264a2f4c0010df117960c889168327064c4b445e3800a) (q (ReplayFast.packedGroup 6 0x172410e81a90a2e0b044c682670ed215cc47f88c9112d08764cc893311921622090c21d131612e4361850104fa265c4c486e70241087617a82dd05ce0c3417682eb023a26544148987139e1e0c01e805313160cac41288291322261c06b80a5013e029c476881312a208740a987bb050e262437386e508e211bc14b836f054a093a10ec20b100a232442241df932a20944148991130e036c43680dd044e08d44c6804b03be07bc0ee821d03661d8c4c5421d843a0a1c0d887631315087610e8737132d08760ca89a3074e0cd44cb41df93162654412899104fa0cac4ca882910da26344128991130e037402585c511da188c06d8339130e08d411381df132e0cd41c3873713460d3c4c4821d05110ce6480898d046a089c11889970e6e06542e08573082a268c1ae87cb11fe10ba090c4710fcd04761958055007a014c00d842b085226544cc8783104a20a44c8898711e207dc4e7898b11e6254406b8933039207142cd804f08160ce42078121132e23bc08e48f1933200f4029886d131a262c4aa88f092030cd44cb48f98c56162247bc0a50b8923ce215899912a223c649986230b2123be1c68057069d23b64cc82c107c90b6e6a682da91d712042f948e590ba215c1f2404d829200ae026802a8ec71d8c4cc48e38d3205f23b1c7871266188c3b1446f88de11c414848e18c0617e22dbc9410b6d23761f285c50d2d23561a885c10aba0e842dd48cb917a05fa34bc33b067a05f234ac6950d2e0cec0be48c58962214a45ec0970126187c3b642f5932a204c17a465f814a029c0be42b98572197a448c8910aa6264a456c813094122ae4c388a981b626fc22647c79a7210763e38d490839229e077852b130d22964c3804f08811ade35b898c91471414507850682c7180c0b1489b8eae1d3414c879d1321224e34488131326097c17b48919a620c44699488d96862d0407787af130d22164ca874d105a16fa441c4391476177a440c74d0b7d19ce67089fd19c509be339826e90ff26543cd85be90fb013c06b487b8b5a216c46748799026202243bc5fd144e1852200c401131521d62d088ff10b6235a439c85f02fe1d4c2df48718c42132c376486f960e065c5978b2d0f5e027c58c827290db261c11680da90d72654435885f02fe1f2c31086ec848f23f4123486b932a217c2df875302fe21a6256862110a5219e47f81b5119d0216042818090cb2634601855910c7303461047a9931211bc3d444f389e61e023fac7f51329128e49984a290c308443a985e88e4b0c0c39244138826263242fc7950f3205fa42ac7530f2a1722429c7990996160a425c155001a0a0c017884a90a300bc148473787161cda03bc0b3016e01dc1814547984e151c6018c0c909f082c4e68202886710cc4c3484d814e00aa425c17d014200aa424c47f0b1b1634423c461037121164ca878f1087204c2e448418b1a118a20bc623082d11966d38da909ca11923f2cc170d163062149c29513e60a4a342c3590d090e963f283a4896f0e3425b45358d12204c29a89928abb15744c4480186ca060445c8800904724cc411483f8d12128241ec7c11b1d20ee06a89cb01ad20e603f87ce8217262c08589890d5a169a41bc8250f9d20ce4aa89289057264c18089c305f5208e4c9882304be265a411c99306320c02403c0950122201c4c7481f914228a444d481b808a036240ac2f30529202e35784b90a01201e35686ab0bbd201631589331251200e315898a896f09f425b48018006060a3ffc99704be021a0e1c98d038e271c0e147fd809e261a3fac8170b911fce18c87e6883326542df86910ea610623a3c7430e8d1fbe47488da8977209425d43b98b160ee23f6c3b712511896312898e873f11bc1cf468592a224a2312c6d10d0900de10f803701a906ae31281ab13190e1e1c383a68983148c26047e784be0e34148478d902e171a12cc25905311d2e07280e713451bf604481808cbb1b5c35943b593320fe41da44179332254c20b4563851e27ec14b455f932624cc3a544438abe1bf215cc78d0cb909be137878d05710b8e2af82e2883b1e342214215842a158a131c70d04c50aa638682a8833f08540cf841d18710ade38682b68c8b1c3432241d1842a07420dfc215037d13de10a819f09ed0ba610a819f05d11f260cf8215083a30ca14ec215033e0a720d0c215033e0682139c215033e09ca0cbc215033e065a15ac215033e0ad46074631801618c2287c55f0a1d0fee2af83fa8a9b157c2a644e78abe139a27cc55f09f1198613786608cbf09bc32f42db8f1a0b6a170c78d1aa60b823e3c26f1afd1f061378d808f7f1abc3db47bd828a05240be45418a82263a3ddc15302aa05f23dcc54717da2fda345c68f0d16060a3dbc6d70b4a1a923dac5db147a175a251c81309451ece01786a28f630b2401a82968f5f2d0c2958b408f57263c0a5822b04151ea635e85ba8f4f263c116809f0b091e8e0cf8215034215e4245479f902617223cec2c5058e268a3c9c82510111e064c8855b19dd1dfe20d851308761e022a1c5f5146a150a312c6251315002e10a8b9f0efe002a137cd7910ba35ea10ac989042a262a0cfc989033e11c4137478d9aae0c6c6aa47819c1e079a3bfc1d1037d131e26385828efb163c4c4477782960534468477592a6215c494477382fe06d43b7c47b0371) (ReplayFast.packedGroup 6 0x23fc0ad812d0b521c6408885e88aef16942bb48ed863223b2430c99704be0792389c719022114362868262891f056438c881f0fb2208424744b7830200d425b402593161e5c0a18633004a18bc389886090cf265c12f88f0905f11c44c44025812a18cc3cb81590286166c4338719103e22e44cb8333071a20bc01288f187f217023a2c8170e8a171a477c25f053123b601a829a90931d3c424486790ce059647f8235025a056a0abc15702ca207a44dc3f904be0ccc2e0482f932612e426e4167982e075460c415982b2059c40f46f9905e1be23e9c74d11d91f463e98a530fa117a60bf885f0bd1094e23982530fa518b65838987165a1ebc0d04273960e09ca0b0cbf9181a226a0a1c14302c2207a0d5c1ab0c5a263a3b8c48110621dc2476c82d0ee1227e2a18cd882270fe419983b513d21862088c11302221f4a1f4ca0307d12276313862902fd13764c984dd149e176a139c273032e1ebc59744a38d6a10e2014c89d1486227a012c24904be128a011c02500520a52010c02300420a52470c98f0d5e15fa46ec55d0c11235667082cd19c519861348c21186d128e2518992808f0be4023830084d3198413442638cc2098a13ac66104e9190e3308642842f198410b48c7931e08ac1014709931e10ac38448338f2e20ca279ccdb09e523164c3804f0e2d22f64cc87970b5d22a635786a4834f30942a38559034d0e861d0885d069d1eae23c88e08d171a2c4c54709931e1eac4e687089137308c5f684e890fb1d3c23f84308f3f369c6d488bb0f3d21ce1a7855d8aba262a436c4790c0617da0edc1db038d21ae3008605068d21560028182909f18ac32e405d931a08b40e2805d0381210e05980b705211c961928725098a0daa386c99703ca0e34031c0630b8111ee23d870c8d73157435c860109ad21064c7814d08a5200603d88aa8f8726543aa863880eb01d41ec82d313260f441f0898b05fe26543cd80011316264c4ca88130972175c4ca884505ea1d543e287c30c5e1bb4400462f8c5e18cc0bf48238aaa19f42ff85869003084449445498ae215223e0c6230ee90eee4ca874d077509064ca874d04811ed61d089968a6314c429b84508cc3311425e8c42837f19840df87ad177506fe0df8bd28f5b2f145e389e517651e7e6d382871b5118b6316898a895f12bc2c1478f91b228bc467477d8a2e1a5c19847699a2a36c46948d9f1a7a0b6c41e424b9326092c2eb4767932a068c421470792b216c2241c707131d105e00080ab0a2e06944cc8417131901462418051130d1d8e2b988ff112d1cde3c789948e4b0c940c187190fb1118e04a8462825704ac27f470d8dbe117231cc9950f2e20a42df4463846e118a105c98f08ce273c10546358c7218d460b8c19182230144f68c0287cf1a5c1fc83e68dd71d5446841278a06049c28046c383521e9a1c0c90b07011a4e46e89988bf323544cb42e18e86226a102c2050bbd0aa617085f884d309a41544661837e2f522fcc7c10cc10ade3e08d9084370adc386821b1991172e15b8cc48a870adc66144d788e2172a25ec6c3131512a64398994894b0254048875510cd007600e8724885f1004411442990aa265220ac79f1329103e31484b10b050c16141869285db02b445e42eb88f62102173c7990dd50a1e1b38800848b213c4c742278f6a264a10ec621095212f42c141ed862e07b20fbc6270a9e164c2a441f3842a12920f4c99510261282090c98700f6036a08ec053007a0bd41958121023a07cc0fb80db1052265208ec121023a0bd417582e705da0c14186804700aa00f402982dd048a262c20781e9082a07a4195899510521e0c40985c9132e03740258995050e108421388f7043a102c1f38227068a26543a987550eae012c47f835d112e099c0be818910d6072402b851907421df446b441593321e1c49989510b35103e4c88825132909164c38829132907a6195885714b6265c4cc8995084e10843c1882903c60374028835d03d21e0c0ee8813091a1d542e441e9931a08b443681e91026172446385f908160914303898888171d0c0ef889a867306240be41dd8c422312090c2f505da011c01e805305ba07744c88121132a262c4cb81dd132220a44c3832b01ba012c47b821d07ca0ce41434387846208b41b7c54313190d762ba8573039208b44c6433990ae0f92143c9330f06254449488450c6618bc11ac7550ea605fa10ec78310ba1a5c4cc893303e325442cd40dd930e03744e780d683c7261c119887c83bb20944ca412185ea00f402989951052261c09081e303ba22a2090c1ab05ea0cac17582e705da0c14186803d00a60874195823113ce07c41138235132a20a406e812103be265a090c98d0242012c0d5819513460a1c4c689970d2e25742e0835d0ae6104c47f87cb11310a1e3b1898a843b26543c1882901ae08740d484d2843b06ac3c180510096263409082dd05d6265c4ae821d0362145c34b898b000221c414380010eae1d54133817f10b615b447f8896850f0a1c2c68988850f05fc2b6839504ce23fc2468896843b26643b387ad09ae211442987550421077e1ce8399134504860d987631315047617a832b05d60b9c1768305061a011c01e805305ba04740ef830d05da0bac17a811d05ce0b744ca8825105226444c3809f1026048405380a5131606ac409878304fa)))) (q (q (ReplayFast.packedGroup 6 0x21cc61048f7968603d45a048cd9682186e07b861a878b10041fc83c4895f12bc0bf48738ab2301241dc47f091913b66d38da908a20d9c1b284ec906b305c60c81d51069201611c80d48337066c20e41d9982e30643f281d903aa15423f7cc17183207640ea82f2856f0adc6cf4353905e14021a6c35314060d321e3ccb7132233342ad83c681fb03f4280428791760a1a3bfccd5055d1d5e61d82748bc3187435785e0898f2f3c486425985860962258c4b1098d0abe675891085570aac157853c8e7b116424547318eae2652263c621098d027604e8da88e5b122c5fc43a18742234a297c48b09d110ee297843a8e0733ac4888d10886b10d44944641907a37943204681986e09a233dc48b17f23032332c2db0cc620f4320cd9f1b6213e43bf461f8f6a235a30dc0f91345182e3988910860b1c0c221409d86ca0d9c0c040498092027418240f190ae1664078456b8ad622ec44c459b8ade07da2a0c94112762692207c4c9081d119e36b8541146e10e220fc85712a220121e3c53f0c810eee30f862102fd031e06383250986112a1bdc83b130d0de64cc893311f10cfe19f890086ef305c2d38c18840715bc1bf40678406019c233436d883e07ea144c7190c1504e636c85b0826b263c2cc862b0bbd00960128813132904a64c4841f0e5903c639e87ee804b262401286bd1315009601281ab026a1e1c4c4837706da262c1448933069e0f1c4a88590804b04d43c38025131624cc42b89510b35009609a878713120ddc1b6837b06fa0de447f83bb0b1e262c25c86bd126604e442b895101e2265c1fc834f0aba0a2404d839b09b600940c1818b0252021c18c861a825f08fc0c18477025d0eee09a83af07762642305c8b9113103c64c4858f0bae0cb43ee87e108d2123c280850b11be239c29b80f1134a08c436c8244827326242c7898b04521554460813909b504d609a89948afb263c44e88e088e326242ff85550bdd0d1631b8918841715a445d8028826b262409a86bd131504d63c18135041606ac4c584b906da0ddc30586810cf6262447f887105da08d44c4858f1026202441388210e0a16dc1e9886b091a1184268421d931e16642ef420b931208741be86b506f212f410581e9130d08763c1821d1026172210ec13513120ddc1b688ff119223344618755091e15cc4c584b905da08a411a81a30c42087430584af030619940ad41358f0604d440985c8826b0de41bb898d133204d44c781a90f06204c4c4836d06f62334461874d0e8626444c584b90d7a123c2be88c3119a08a4196837906ee0db4466840105fe19b42e0870d068a11c22bec99913121464177855d08de0efa238c55d08e1123e4c4860308d21342177c2df05de18621d3c189046904d64c68783132e04d44784205835606a42ef41359316262435a8599102626641bb836d06f60df41bc88c911861d343aa87430ea616dc4c8889d074e0eac35085df0d8e1b6436b81a90452261c3d182050d6a262c25c860b1026266443986e50afa11bc09488f70306123c09a42058bbe14f404f82c50e360812238c98906da0dec46488c30b7616f423885ff052a0c9416582f30316060c0a187190bc722e42f145c3905a170a07ec0fd0a091cc66668991196e156c398491b9026140240fc721103d246626584ae922f11fc0dc48358b4e06023c9c8350b6117de3c1879281e303c408285f690a323242c4461b8c3620bc31fc63f10a21412247c48f068a0bfa27fc0f109fd245645988b7134915c62b8817e922726543c188250b851dee33f867d0e221dec0c145138a2610ea3d1c99907e2100c1f5468387e20fd44d1466d88020d3a0f4c783105207a21f4c3e9160e1e8a221c68308851906320866c833f2c1c1f4819e8ca3190432844458c82111227bcb0707d213da174cb0707d20ba23e4cb0707d21f2214ecb0707d20a720d0cb070341065e583819689170fa424542b587d22c1c15a463187d218c2005c3e900162fa4600441b8d06106a21dc683087524463208d00921f0fa45f3490d87d22f92483c6411a051e4e3a6879290e712e4357887301fa1402439c6af0afa21cc30d4571891a15c444b4901932220c423e843091ef0b7c1da415d82020c940c1815d0bb918664cc861913d20f9209ac13506590f160af83c48db7101436d41398ad204e401448f3835606a42bf46f78cfa1bda478c9951026172244dc07b01ad21ce417885186360a4240fc95d0ec5182e30583ed080221ca39fc8310e7d045e08b83308f27204c3c9477f8d0615343bf47b9800e268a3a7c74d0b8d13f627e82688be715d42f94749811201940c047138da618743504673999619cc66646839bee257c6fc464199ee26543cd8cf88a8f304c2a3433787f22664200833714ba164231fc505142214222d3c68303b226321e2c5a7078a182a26ec9930f06204c2eb43e997b606ac5ee4253931a301460887b8804b00944ca40cf93320fa41f1402582b21c4c0678024825b20f46cf41118e921d3c0bf40cf825a23fc0ad40258222050c012899902b2094c08880251332265c1c6833309ba009447f815b0ae6056425c80ce89bb264c38c881f1172219a129c4dd047a1c6440f423d9172265c1c6889a82cb20bc14840cf835618fc320823d019e1c643c1825282230564088871302c917a618c8850822323fc467814302b2) (ReplayFast.packedGroup 6 0x24d44ca46e192b2263a1c4c27d0711045600781148b6b25544c7447f88fe264a21fc61d0dc104e64848138883f1e1c20f4013801e004a1f1c999087e0f8a2c4c9990b6a29542c4487790ee263213bc277131d01b616a806c8643167c19040d5846203523c4c883131d0d163c48344881f1e2420746ff8dfe34c24adc95b131107c60f889988f4b1e9437644bf8f6a245221ac5210869129e25384be935f0e3401349ad8d6a03f24b1c98f0b32258a4d5c963131d1cd64ae8734935306342c049a792a21f62355c98f0d56258a37fcd3311221bfa4d0c9890d6a11bc2dd433f932223f419f41cb80aa00f40e5499f806a0a3a4cec857057d266e18181d30e9509de21c8a3704ed245648a88d280db01c403648ef871a23ba34fc98d0e22187434f4985932a1e6444049839a56196c15c86630a1e079c28984f91b62367c41e82db126e34fa15fc8fd0e9a1e3a15ec99106560af44e082be8e7b2ecc4c48b9f0af21cf24c0c5991311116e42d88ff08b525fe3f487f1134925f635e84708ee3242c3b8474791fe215c3a3497b8aa63422190c63b064125e6412846a83cb265c12a81e4907320e42264977932e097c3864975824e058a1b8c82906e1021e023808692db1b1c36c851a875b0eb448aca5b11a11e360be839500550bee42e88ff0f1d00ae3de802a834f2fdc1298c13034d014e4ca87430f1900fe2ba8573038100ce01980dd00a600fc17d4033806600f417d48bd8972204c2824873932220943a6872108610ad602a804105f5008e13982151776131c5fc82b50046262a428c6290b05201603f87d4833f0ba40cf47c9980a1f2239bc9151b4d12ae4c3807d1009048e09184aa8df71bec2ee44bf897e160a358c82910e514462bc898881ab01fc28880d48a9326643cb84d286f326644a888bc82a309f42a489991316054442e878706f105462a48999131624cc31586ad132e0ebc0a8838d070a04d439b885111e11a7636b86b08a9315244c586270c5226543c1823511e115264cb86b50d3a166419983af0bbe10ac1c6838480c7018c1a7435986b2152238bc71712d924664c3804f114a246410f4973888a194a1c4c389058e14f24b8c32b033125be4ab875e826f262c2aa85bd026e0fb22c8c9990c5624cc2c84945930e226c4a246658d6a1a92191c239064513ce65f84f319b620743248d290ca2196c332496d9232035208ac107022a004a4b5c8df11b525a60e6879c8c2b0cac1b5439f932a20a42bd414f89720e7a0a3c14f028d063e073818e8beb17d430a8a3b1319259e26683250e3225743ed496589921f3a4b1c6ad113a177a431cbf710c61a024adc1f30af2131a400c98701c220022a5c5650a95229e4538da6828f051c0be49598c561ab42ef45918b2229742c449558d5e177a4a4cc2104e9251e42e88ce928b03d40c0477b84e61dea34fc69f1319248e6778650919b14342ac898a8a8b151465b477b83e6131a1d0c3a1119d1cde215873713311de63bc877a90e713343ea477f932233342ad877e8dc31b442d2867c84f3209c4ad86e10b61079e13c81e68cfb1abc35245c39026170a21ec98d0da2187421e45a3919a2d0a0cfc4fd10e6067a25ac5cb19b106be028831480db06bc036443d931a159c33e843c88ff12d4491445d9686125c5a042b18b4605fc23f86d108b9098613082b09287263c31586af0afd185e2b48898887b10f450f861690cb21943404941832e116249fccef103924f668e866e924301f42e2490192023442487c91d165d24366958d3c920f265441484a090971d543a9857c89b3305c60c84d90d0e0d1a3bec65f03d2261a009c01700261df2321c011001e212a10dc6430435085e10b821a8c8b190c322441b842e191213cc41b04f1098620d82608ca3241c328487d920e345a40ec9071a2906fe0df890e84eb30f413a461997a224320aec15d1325105e30c899887cf0f9c4cc4095812a105a3b9c2350ee517862f0898e88cf119c4c740f191fa03c2089c11313311ff64128991065620a43fe82ba8f2321f44c846c38d86263a231c09108c5007600d801c8d831b0440e44b18f2212c20f4c1e913291be637486f88e8b1d144ca44d78aba135a3a4c0550e91098e49082628c6f18dc6d348878d2e18621a6c34d132d18de6d4888711760ef2209c98d0c6e132c36884129037261c071881a850f0a1c0144915922a36a249cc04501ea087a132c265049d1f263e48262813b02746d348a7916636a2332c2b91a7a199240ec81d0b6d226e4c388a7113523e63e5893886df26344ae86d106dd00e60e08039038d04e64ab8138890b308427e40d99b4e36a445b8da908a214c44598484804723e40b0402189da008401180d892731f3445049379a3a34923b4cc210c9a30f422282750ca6150c15c844399b2198c6778443120e1da237dc18d064909a637d85dc833f067c1344037806e0bca49ac829094118661fc82fd0c310cfe4c88721067d24c626f87da925f2644179818104ca0afa440c995104a2202493c99707f20bf447243058cc60c12492c6970c31248e3f185dc8917122c26a40cd904a21f2063c0cd018d066e683819a92432fb43e4473f93221d3439f476392ba1c7c42c87628e7f2644390873e923f26344ae84cd0dbe0dbe2b9836e923b07a44ca491199da244248cc2310b55240665f877e91f3)) (q (ReplayFast.packedGroup 6 0x129c19882290aba060c0fd8265000a181c1798061030104f647f86ed0f9a1f2c12f829d112e0a5428c857505e615741324133932a10a41f283ef0c561e5c4af867d0b92128447f88e50d8e1b643aa882112520a741a785c10a421574459832111f21e2a085c79b110103d6144818280c3011407a8060820f26543cd82fd074e1722020c1c50082015417b4105822e14b2050c25f053223bc25f408d932a1a244c981ed131205a44c5899510321a244c9825f1632342404687b5071a0284417846909d613c43518b43020a22743a989b0820b2e7c4ca818910be1ad46a286a5020a065c10a81bf0016256c5fe8635196e0fa45fc85470c8a0b246dc81891b2e2454276823510e22634602811702361fbc0b08d1d0dfe2ecc13a85790ed213dc2a18de51b0e09aa082c3310aba041c08581fb0c120bcc09e817304ca08d425488d302da0d1a050c18910be1ad440c880d026613442dd855d06a20cc40508575020a22743a989b0820b1a9409e89150ff208d425384ad0a1204140c184570511023635a899304be0a4414c846f0ffe0d3c2fc855d00ae135c2dd816f0c5618741f1898d011a101403d879d039e07220b7c16f132a062442f86b50d4a04f4132817f09520d1c24682d912be252c1f542d98e3e23fc45b88a0853b1ed41c688d684d713f42794265895a1bb4438860900fe169c0e4424d9326011c3ff41699326097c17e83e5008e1ffc42b842c8143257c4a883ea803f005c4c9820103f205a44cc83f9132a0f943cd88290b7e1d4c3aa824d003e06240bf82e7095a262a00fc98103f2080400b899302d226544cc83f907ca1e6c483839f110a264441485bf0ea61d54126855b10de08540df800b199a32dc34482d3006235146f28d09014205f432f8b19003e2cb43d7880d10321f9c3518989173e0fa46dc866512b61b2436986dd17fa094c4c68c050c6a19143f781610c9a365c13a84450e6e150c66c8cef103a2fb427484fd197e1dfc68889831b0d093644e898a82ef10041fc858882d324d44c5414f871a0ebc1c24137932a1e5c441412393260ff418682f681330a6418d802a80d714ac31f402b852a20bc29e8502802f262c00b898d132a1e0c47887551312265430e881308520d143b64017937607e40fe884503d624744c389951026029c10089890d6a09944c584b9117a202c0a789ad08c220bc2cc801711be239c01584b9014e080404b80ad0312189c35d8417027e0bd4413851b068e24ec26e402b8ece068c0158753046a12840c68117113a048c0c184170d4a057c09f893b068d00ae2cc899509721e8c35a88130ece068c3a68753046a12844c8889d044205a435283c500fe04fc0bb83e512f21c1404c893b05c9005e4c481fd040226ec0fc884503ea07ac48e8987132a029c05282651316053c2cc8813101620bc65b8461097226b435a88bd0f46379458c8273042a06fc0058b9f12b62ff431a8d45165e00ac0fc81fd040226ec422891d03ea261c0538265131626544c4814f0d82166465b88131016118425c89ad0d6a22f43d18de5163209cc10a81bf00162e7c4ad8bfd0c6a35145978001002e095444e8417004a1a9468e8d071b7204fc2a9878304820bd41e28991199a209c41083e512f2156c0358d9711fe1cdc4be83450442361c602825300fe1f1432284dd0c9a24ec22283470ca6064415c8305107a0b6c69e8d29103a33bc66c854304ea058439e83e9057a22342d182f3073a0e3c03285c0805705f40c481170ece068c3a68753046a12844c88ccd113a0884091855b0d4a0f1403f866908a20f944bc8c0504a6347432285530f8a365c32680991a0e0a742ee844505b2361c329826b05720b74015824d026e2152015c32b13222e7c139873d07d2013c15e82c300550b761248161004a09d46dc82dc85cb1f8426e42dd8a86110a04cc2e503da0bbc16e86a3058e1e74179861b039e0262012c38d004a0e12132c41f1315094612882648407189c42d8202908b26544cc88450a9218f431d8234937726543c189ba937b18a411a49bb932a027c4c38813120d26e636486a4822f041c08b41b98eaa06e2048c0910126044441284308927263c2cc8492841f086410749b786ee26da1f6c95f12a2033a0eac1d507d926de2ac87e5131a000c0b38180862b11dc30183148c2f22ec30b49b58e8626c2079c231046603ca44cc99912be25741f581a913191f6e26287e30fb5028e4ae872111310046051802f002126ce4c7859913621d4c3aa89aa9363166448a4371899a25741b848d991b208dc4be87551229236642c875311b125f611b848d11ad111e1c688ff088d25e64cc84051332109c0d483ea92c31d342c7890507411da62c7885711fe235a38ac58f11fe235a0cac2190329111e3da8447131117162c080030dfd01e619287150f0625e2037c06f00f21712138c6350c8a30343b4402b968600ac5a0425d84ba09c417b49598f6a24541c689968b5f23f446741f192a207c451c85ae92ab12f4099493d883a24f469d49458a621cda3c5c6ed02fd14ae417850887d30fa44c440cd819a2642125c24b04920a420b2c27d02c910260df81d1173d0b5e4c6896108110a764c9878b05ad067e0cf898a805714ac4a24023853a008a008c01100550d660498358826f04dc4c449358c561efa19fc091067d24264be89889107) (q (ReplayFast.packedGroup 6 0xfa60df800a851b0fa426a427387d213a210ac3e917f107ce13981f2832f09cc10a40eb832e07ca011c02301d50a2e145828c874f0e9c4c7431b8c4e115a0d2c00d034902b6056831a829f09f40a7425d84ba264a1fbc58b0d8e1aa435241e383c62652126c24d13290996132899480f3034403c427f92a22262008c27f002104d609a898e867f121c4c7410b9052042a082c1051329024e049833e822b051408a40c981920fda2e3c82910be20222ddc577196e265440b874302090ee631a83b88adb1024617856d17fa085c3ab8bed034d16a63ab821687730ee410b459f91d21d0c46844638ea2118a23ec1970429118e23e84628aef26542bb8b9f03a206fc005898b17da2fec31a8645034e256c0cb8b2f0f7e18a4313823510520414254859389f60f921acc61d012e164c2a783588b13096c29e4577973e07440df8c2f0836002c31a8bed17f515b60058bfd0c69159e39089a68a5b215c252426384c60f1a174c2e90a5913fe4ca8817020904d6356813481db03b427f428d85e60a340314561871a1c3440a455f84ce08ea2a8c27d028e053a092c0fb024914fe485886d047e060a11dc21f065620e2083c23b0652041a296c8cd0f91142e12f85e88a0f261c02784aa8a07237c2b044fd8d8a1a7a27bc88d11ee154427a42b192160ac2279c2f70e721f52278c987013e08b440044d982c617ba268c7bb048912fe4c3809f1035121e2cc86e088b31e142434431807616ea0f6c61d0d4e07b207dc0fb086111564c3809f060611521fec2af122219cc29f4211931611644ca886908b226543aa8753036a08d410883fd131111664c681a91286262a22bc59f1151111e4c987870abd078e41081e2888709f40a5814e88771d84283441d90da289c3d5441992be25441f143fd8ada0e421fbc0d10d1506960d2892087d733344c8855b0c990f962d487550edd0f165d9857902e90ee60d38756876722b44ca43a78f7a231a1c9c07f07ed0d3e4d486fe81a72644390890b0f2102360468d30812326440698090868b1c8441b433993320f9442e83330b5d0cd6324864b0ce63362190c7210ee10c6e4c8882d0e3a0444218430d84e61162182c5dd049219b2172c74f13290b8e47f85a50c3d0b763c1887882eb2eec263417182ea05ac0b889a485b308d424680d685070ee44c74271850617a2136c8570aed08be4a887871251088e111822f134509ae482874d11a509964098912849b206408242018c06126a0fec995020a12843cc823483f31d0c08241f58d9e1ba44d241f18ace208a0f6c6c50d4907ae40984b90a15078e40684a0833f1a9c4dc417392be1f3a0b7c017132d05b60f88998805b33342e58cd90c921e04222881d1a52196c15c86631a7a0b6c41e8d9f1b6213e41fd826108760b8c6d68d9b1b16107469c802d1a4905a66988d33060e1ee44bf4161937a23c207dc0fb0b9d04f62668829072504ce0c186f7098a19e208bc2350209042e3cc8964820f0ecc136402d997e00b2082c5c714a6172207ac85f110103ae5f6819e81431d3411a892f067100c64ab86dd11f61e4a016c77f1a21005e00b803113320cec19e865f130e00b43df898a805b005c018899906760cf44ca865f130e247441480a10f361e54016831b0b8e1d5444e898a805b264c12f8a0305f200b434b8185113a262a050c995105216fc3a98755113a262a046c97f1a6500c600b885d011a00c401680a5132a261c3cb882903d212844c98535100605da046c017132a1e5c04689950f2e20a420c869d131102364c380a70d2e134c31e863b002e029c19a823510ba035a00fc6170b81005e00b8731011a007c4c9408d932a204c3c185c8803f02344c3898b0d5e2cbc0cb8215037e002c6a28995014a007c65b80170e6208040fe81f904be03ac00b873103f2080412180a081d72644666827d0ab627e41ca8db901d626646f283f91a3a0f943cd887f0b9223c441088270d122064684843f0b4a23fc4c68c05122a0e844ac81170aba361c1478d9713122e7c0ff8bed11be1ae44ad85ff17f62fdc0d384d90e6e171413840eb90ae035e2d288ff119d02864ca899907f20f94412887e811b023400b87310c7102360fc8201002e2654398808d105221fa046c99513320f941fc899310520662030c8e91369007e00b8731003d014e3ad87590b75007e4ca881700a6294c2e34017802e264c00f83f91332262c31585491329007e00f8999132a1524315898a80a726543a187f4803f265410081f9003e26443a6804104860f92020c10b1329007e4ca801f00a61d0c52987f4803f007c4c38995013e029c00b8993040207f40fc81f504be01840f58201002e264c0f6801f130e2654053809f165e07f40fc81f50d121694046875501ae007c4c3899503d607d40fc81fd0402005c597809f014e1a242d2808d0eaa264c12f898b0c5619f442b80a101d6264c12f804707a21b444c6807b008103ae179810505fa111c12640d787c60f9417e887f13160cac3aa898701ae1abc3aa825f12b20a4428c882f0aba06e42e985ee81af19f430e898d022e100c20280a105e61e7403d80eb039e078c06b81c900a223fc2f9406193161abc2d2843f131a04cc3cd82fd020e17242508117095a18a437684a70a0a03f428087cb0f9a20bc4c488ff027a22fc030857500ae0d4430b80f480c3) (ReplayFast.packedGroup 6 0xc644c38999132e18944c6806d00ca1e6c1698791132202bc39883310d2e1ecc3c082f280cb261c312898d1332264c0368c05132a018418c8b2f08fa16646dc8d450d5a265c1808bed0b9e34745cf80eb0c922fdc606863f0f6a245439887550e9a1d4c44e8065067a0cec336821c80cb34242dd855b199a193422289971326097c18c87b1013a266417c81e10602263411c83f9132a365c044889d131a32dc4cc8d87031a059c4a4889f127e18d415c86630a1e079c28984f91b6204b416d870f0b0203fc3b2855d0f32160c1a8820500fe01941c745ab8b32005c2d5844c866326543a987550e6201844cb82d3130e2634036825f063216641fc86ad0ffe1ed43c082f3052e1ecc21882fd035a157408d83310f7a258a3c0c995132e1ab43aa8753113a0874345c1150cd902be4c3804f0472264c036899700c2097c18c859907f224543a087850c7e1ffc17b89f9051e02a4057868b043d18fe4cb825f06320fe43c545cf932e097c18c83f913221c8447e874d104a173c4a3895900c618ec166899e8c4b265c4c9899500c2097c18c859913320fe4356861d05da189416a82d30f22264431f87b5122a1cc43a987810f62185c0f0866d05ee0cf408a80888c7f264c4cb86ad0c3a097c18c859907f21e143ff851900c627e42ae828f03fe00d431d818105ee00140f086090cfe058a312c2ed0c3a265c4c9806104be0c642cc83f905f20c0403881e10c4a1e0448a87410f15189630e85990d5a264439088fd0e9a209431283a101f6173c3b3855d0c7e1822044c2f303020a5c044803b0bf11e463a6882510fd1e2e3c2863b0f0f00d4164828e8f0b097c19e86970bd30e542f4478190a608d2399c73305ed1d860758b9e8e6700f42d588aa8c83198c16d86408dc317a400687b513650fee6c583fa8b57037c11885aa87f7361c370873309f2144c13083fb0e3f365c33547078f8e13e46c587328bbf362c370419d829606742ef45459996264432685450a8519d633a8dae8ccf20f433346e1907a368232ccd2b1a7d18d6694865887d30fa431a400b801618d2287cde50a1d15366f2854c8a273794289444383c2160a0bcc17908851aa638f89928c4b1b5438344a38dc22632211c3330d510c6e251898e834b1b5c18d40ad814a0692055c0ab01590c76211831c8b5b16b44c7446788ce263a1a8c351132d0a36312898e80f308541464011819601e2006c00d00211bfe37f8760842b07cc10a4043930e038c021823a8eff0cac10f477b83ba08d2369c2310da51a7622286568be31a744c8436986d217c42e7412385e61e7403981228a6712443e8453190be16fa27ec311080d110e27e898c87ff204c4054107880a041a1c5c9450a6614c2138c25f04e10c761c583ff063a06521a0c74d08862642007c341001d1de60d082468cf319e4286473d8b3223a439e467392d20bca233c5a508cd181e2e586730c0d1dc65a1853b168116b631385ad0b691dbe42c88ce8ecf1664473891489df265425c881309de1d9a3b0cccb132212d43b0419f8c56067a3b6c1870469032660c80c9182d1d8649f85450be51d6e3ad8c0c87df100c1f7434592ba132c1a24617900e258a1fec3fd1a21091e602861682631c8447e88a10262091a3adc215173d1d664cc862b0a911d4613a8559129109d639682748e9f264c1fc80848e930abc303473d91fa123446d45c7902e1d0c2e3473593320fe4492472b82de177a27fc9950e8613fa37bc59912d509d66028c0d0dee09d238fc25f07f2011a38ec66d00e3264c18c807105f11bfe25a86c08dfb34c41878d328ddb144433446bb980a1bb22f9ccbf0be502164c9825f060223bc4d780470109185e39686ba89171cb424545e5915e17922f9c5f30c2d1bb65f686f10dd91bde5f6852e8ddb19a428846d38da600e2180c99304be0fe418042f99326097c1fc82f88dd330bc0b78c2c8d8b1b543628540802f005c10e46e18352017236ec98700f6038422646cf932e1a5c2e046c98f0e24a21c9c325072514c629884510a721cda360c55b127d1aee60686688d5321741bc46a793221c7407d43238646263234fc79b13291a7647e88728d171cc419585be8b631cc434485c889d332fc274414f8666053a107c8fb12ae16c20edc421041d040e4c6840303b5003e00781ad02051a0641887348ccb001c29042a799820a9a2c2c665132108364c7820d13c2161233ec1f3078a2e82318cbb30c6119e6288852e8c2f24fc30b86738ce63352336c01102f90d4e1c688ef05261a241a945898586162230cc42b06660e12263c55d132e0fe443041f383e6131c30c87ad061919a65f6898b0cc213542ac8c050a5d189630e86248ccb2094092412f8e5604ba32dc403080a1e72328cb9f01d5192e3a481c289df1ad4277464988ae094a31fc7790ded0d163cc83448c7b265441287990b7d0d5603f84c90996261c4c6822d035207021a8c35513ea0d4231dc86700c61bf2075c0eb098e18643d689408c6311f45dd8619078a2e844a0461f93122e7c2bc877a877318c41dc45a987d2115c31a82530b51028639880a08c2f33c440e460799e221f22ffccf10ca1172e677887c866b172c19a45f38b96336a2a1c543066913a62a18cda84eb308c13a44d598461a02204c40917f5121e2048bfc8017102400541bf837e2fea22bc1bf17f9))))) (q (q (q (ReplayFast.packedGroup 6 0x347412284270162038c00b87310e861ec435180bd01660bdc10f844d007a0c9c0c083090815005e684800f185e2cbc5cf80eb08fa115c5f681a70eae0ee45fb8865066a111466684b50d8236e400b898911d2163c48a40178c1634446c380168103264c12f831907f2261c04f830100e21aa41f3876b011e087c226832901060202071c99304be0c6409140b1930e1c8425d823b01620974181408385ae020c20840c1801e02bc6cb855b131e00344c9825f06320fe44ca8db91a122cbc23e8b9f01d6115c4c48c2f029a051417e814701120c043548001067609ec5f6869904a234740d38bf7077235143ab80c1199a0fac22280e30e8632dc3d8889f013a24fc070898d180a20d460686610c1634440848d8681c7003c4c4899307f20c6412f898f015e00340a282fd028e0cec13d80cd029a2452070c75505da232c1dd885f0996110a066c8e90e82021a060c987009e027c3a682b30882038c4ac863a815f26544c888250e9a02bc3cd85be815f26544c98319001e261c4c4898f0466027c04483010d5202bc4c888fd029a0ec42e740af8182081a050c1df0c75010e4c88721104a261c4ae846b0476010c2c280e10162063412e81808063361c1fd4017821200c46d3400f802e003c4c481510482264200bc00f03d226540078987014202bc027801709e201ec11c837b12e21d4c3aa89631311005e057800f13121ab44c380a101c2265c4c6861d002e166448c832b05e902be4ca800f0bee2642050c995001e1e0c2c88987132a003c4cb89890d5a1664057804f00c2033411c813506560dec03f807d044205ac39887530eaa1fe40878235040a22744d5848d0312153c0fb872b1232003425f866d0aea039407380e90d2e028412a81d50386101420181df00c600ac163868282d72654007878311e104d617a800e821f1d543a981dd119503c64cb83f90ffd03364c380af009e26242cc86ad132a003c4c6861d12ba0bb4395877b0ece26c446f81990656208441387170e2201fc2fa85fd02f21b141a3851b0326223c445878e815f003c4ca85f7132100c631a82b91a4a196416d812d0cd604242878da903ce22ec28985c50e0d003e4c48995132e003c315803110ba108c1bc899d06760cf419f8147132100c64ca80af001e18ac35689970062067406683af0c721cc43a9838d0eb2186430b40cd801e26544c880f1035900c60078951132a02bc414862b0f2e264c4cb899d0b32215c2a4833f006226440cf85031252097c00685210f8618e4250873102d6033441481890952043c17340cd85fa051c13389a6815f003c31589950f2e1ab44c98997130e033418c8337035a264405789970846265c13e838d0b12261c027899304be0c6403187ff0b320c0c039872b0e6502be057800f06b2265431587970b32215c3ba8503125a24ac35081ed0daa0d1c34884a90942132c0b8836a815f215c2a48017131a01b434d8801026a02bc00687310d2e10b43ff41ad8f2e264c4cb862b066e097c18c8825133a108c1c685c100c60a144d787ff00e60bdc39c8566828f00344c982fd0e39033600787471329021603f88c480cb0e341ab400f8d5a264c4cb899907f20194199800f019a0c641c6897704e2072c12c83af04fa166404287ff05aa0b4c17e81470aa206b408d861908720f2c3694259932a019400781cb13321ab412c842b050509664c88993132e20a4089874d10fd072e389898c819b2654007882900ca2664066842b0af61e643ca87450d5503360668065132a003c4cb899302261e6c1cf40cd801e1c4c4c6405b8e421a02007c999132e0194199899307f21ab44c3800f009e13fc18c838d04be21844bb804904fa096404287ff06060b5416982fd00e6154402b805b05ee0f2c02a803d0b5618740e14053855a0a7c0c7400f930e01944cb899313320fe44ca8991104a0b4411c80530f360b4c18c825f00920bf40d6811b001e01cc0e584fd05ed003e0328997132626641fc8995132220940298319001e0ccc1c687ff0e6221fa007c993133201944c38991132a0b44029873b00da0b4c356800f0c7a1cf2029c999132626544c888250e42265c032833307f2014c18c838d04be25dc18086a9010e18ec39880350ac60b341b440539322265439d863d0199003e0c2805302fa1574007405393221cec41287210b2e04140298368819b264439d872111fa033439e42d1932a26444128721130e26644cb80650666264c4c6895d05a21e6c3e784cb071a012443382fd0312044447e856b02490b461688065133210ac4c6861d06610b464ca8991104a26644cb806513260fe41da874d0632097c023899713260fe4430805b05a10cc6356821c85a3265c199899307f20c641c6825f060201c4140863b0e020b4447641cb932601cc0e582f685f3144c0f341098c6a349415c86590c8102264c9831905f101964cb899313320fe44ca859900ca20a4030831904be04243cd82d505a61e4443f89910e621d543a986e10f6222744d582fd0d16062411a84c90112112a084c997132626540328061063216644cc83010d5201c42e7863f0f6a24543aa8753113a1972044c44305ee09740844065932a265c4c9899907f21ab44c3831904be019403986a901c20bdc3cd8791007a264402785ab0c4e18a430e8235131a08e41bd832b0b7d01964c9899500c2) (ReplayFast.packedGroup 6 0x16c4cb81fd0d12023c0068089030e1e6431086b1088616fc3988082811f15ec03a859d10bd020e4c9825f0f62020a044c993132e097c1fc8319046a08dc43f891500e20c0435487410d2e021c31d89f9133d020e4c9831907f2097c044825d05ee0b4c18880818d16060202dc79506e100f64c9825f001a26540a2877705fa051c3988235067600f2021c91f002d00f6133810a80632624007898f006226340d48709132226543a68017012623f431e848d0f1d00d64c781a90456264c122802d02920bf40388734806326444ca801701261c8447e805b12ba0d143ca857080070c1c001402d931e05140d88244802f003c6178b2f130e2e7c075847d08ae263c119809f0062081c5f681a70eae0ee45fb8225002e00b44ca87831a8a108421385531a3a020401e804f0ab6020c4c68c05181a010c3a687430ea61d5466683eb196e021444f89230ca6265c6c3846501420ae401a40438102003c4c789870466027c0188207002e26543c1804f0085020e4ca898905da020c43482348107003c4c3898f0466027c0188207132a005c3c18081009e010a018c00f130e2624016898f085626540a68075028a005c3c18421084e0204119809f0062263427880910e62020c4af8957129a265c05988a511560cac03f807d06d619b43ee80b104aa1c143a080070a7a1e7417983f103a60d841d24083802e00b4007898f132a02443988081006226342788987131210ac0a68075029205143c1804f0466027c4cb80b3115608ec041807d016219b434b874104aa023a05ac4b909b902ce040800f130e263c4cb898d09e2108421389eb01ca02ec05a86a305860b1c179865b133604640e140b1802e262435e848f04520c9201acd87196e35142158db9197e182c303870f05b6199c28781e70a2613e401a8db0815f204435f85b68123265400b87830829023e29e826705e60f0c031407591d21d0c1d6403193120bb44ca803110d208d2018c017132a1e0c20a402d802e003c4ca898f130e027c1198989011e02042ad800f131e00346178b2f130e2e7c075847d08ae027c1198bed034e1d5c5fb8017132a1e0c2b685531a3a00f40278989029605146dc8d450122263460281a90d861b8c6068219015e23a43a089971b0e32dc2a1802d002e26543c18880805b333444f89230ca60ae4050860b0b961c3c16d803100ea26344c3804f00da12ac6cb8d07065200b203ac3950cda1a5c12a807504ce210c4a8823a811f0f6c047898c805b119401640a181421cc402140af965e003c4c38b9f01d6263c5f68bf701223014606898d0d86020400681451a8a052c6dc814d0ab630bc23e8457034e1d5c4ca856d002e154c68e89150e621d343a187530eaa33341f58cb7113e248c32989971b0e0ae4050860b0b961c3c16d8031010b24cc42b862f045d00c64cb8085033600c2050c6610fde031406186a28123265400b8989011f0bb43c18869046a1052042c06d110d020e4c38233114a22ac1958804810326444ca80170f062202024c721104a1f6a01acd970259005e00b800f131e10ac0a58035029e265a01ec987013e0c9c07388a4806b003c4c78017130e027c215870b036608cc1a4803d006a265a01ec9970666264c1fc804906320a044bb82fd0e9d00d64c88721002e003c4c78987013e264c119842b0e162654412814b07b626344ae834506660d041fc820713120bb447e88e9007a03ec34f879510be08dc0c2809112aa145c1a58257098a14cc4154017932e26544c9800f130e26244c78233013e005c3cb899d12a2215c4c88081035201b401a8225040e114c0ed842707ae0f64041800f130e00d44c48995002e26744c7809f0466081c4c8804f0f2e1d0c02140838632022404180bd022a038c47f86a30e621e3a041c987009e264c1fc8233013e097c1ca81470ed6157a01ac00f130e26244ca8017133a26444c7808109e2264c036804f10ae25443cb83f90466027c0a6814502921ef42cf82fd0d2e095c4158319072a094413387b1047600d40c080e501ce1dac0c686c3084e000a040c987001e26244ca8017133a264402789510f2e264c1fc898f0466027c4c686230f8202041128207097a0c6412f800d0106261c04f83e1036206cc1ef85170ed60e542af4083848a109c1eb83d9011210bc023876b03c2087c226855706560c9c03f836b0007097c1fc8491061e000c05040818f2e1f044ce899113260fe4007898f029a05140a482fd011201c418c825f028e0e5434b8001019a0384393404381721dfc2df403d92ba26442f8872111fa014402180b7047500d63ec87d10656021200bc99307f2265400789871312263c119809f0632097c057804f001a03041128207002e114c03684f1084e00f43cd82d305fa0f2c345818902360bcc01a87310e8608d43d886a306aa060405e80b304ba185410f4035802e003c4c780af001a261c4c9806d0d2e03044c48995013e0894119820708a6109c01e84f105a61a2c179825f06320fe401a898911d2163c48a40358b1e25641478035017a18ec17b403d930e264c0368219001a013c12f831907f208cc04f808906020f9c3b580bd011e196c10f83270816077c14788e90de5005e007898f130e08cc04f80c1040e086411280af1b2e0034027899304be0c641fc8995131a2574040879b05a60b546a285170d16)) (q (ReplayFast.packedGroup 6 0x261c035892900fe08b4495830b065621ac4138347092e04fc0d780dc861720fc14c830b07ba0f440788519038a169c46e430b819a1aa41e784a305e50c263a987310d7a10dc1db862f046a12b403585290a4e122437c8434860f1a240fe41578e9207e412782b91a12198c2a98156860b26442f882f9130a20ea181c1f10be6144412342f9894a003c2d080f485e30b6c69282a905cf1f1c16840b3930e148c05942d7854e0ff2168cd87002d0b0e283832b09410abe353818284cb365c33a417b932623fc4c4858f132a05ec1768869046a1dbc0c2417b932a264c04989910ab6262403a8cb7199a35146c38783015e204c2a986bd0b1e341c6178b19032e30140bd88570766041445f861f02f219242d4893b0eae1934435889f0b7a24fc32a869d17da306415c86f11a3a1984156417b84ca26544c98093131201d46c380af0b1e15e459788ff185e2c643c784a50a061d4c0428b9f0c3e341c4c9855310261e0c6a28ccd1322156c58c81970b52193465b86490eae227c49f869d057212e40f184a1104e04ec0bd845d0342091c3978703121a0b6c00b87c71a3a34920c2c81302d6232a080c2af132503b64c98783015e204c35e858f0972180c234809b01da040424d8539030a042c2a7813b046a209c2e642b3904a26343c1818d07260c9420384a2855f0cb41928304830b11a40768101030904ae35e85550b7204ac0c142ad8e5e0ab214ac2db05290ab6381870f1a4a0b6c3e380178bbe1c7c100801703cd0a7e3cf80d0852b1f1c13ccd8704f10a1640989948503235c4698755091909ee458858684f3177c38f820104c2005e28980171b2e1ca2132c91d132509762708a13047d092e417829484731b5c44e86a082c3189c0b041f7913e1cbc3a481f903ee0ae468486630aa6092a0fbc70303ee03bc11c41ad932a20a43df81a50359093e3a4870303ee03bc12742599a121c0a12bc98f0b320c6a12ac7610eb509466d6822683ef34740fb42398572198c11c424f85720b6c12741578e1e080416d815703cd093e0968667044a086417c424b8e1e08e610082db04c2055e09680d18432144a065c46902ad00d606580d1006908ce6d9854c802f36cc00b42279b66139a112cdb10a9908666d88016842b362c33b42019b72143a0fcc9230c6907de2ff863483e3111431a41ed9246194a0f4c9230cad0776396854683b70abc68940b18162261a0b4c6fd02d106e60dc899482e7089c0b941d5910e266205ec0bd096d039e073898e839b170c4ca41cb8d1a2652057c8e7015d02b631987a4802b005405641c39312163c2c684610bd6174c2f7855d0741070648182788373217c41281110b7d05660ac82da835b18a425440f581ea26520cfc995102e07e20cec7831329066e22f8475037106564ca874d04c9064e35e881302f1061629b849a82f3264c25c8229091e0cb20b9c24b0bb505c658c81970c921d820b6c41d03e2060a0abc47702ad05ae23086e482b30d3c38741578a4a0b2c10041518972246a0a6c2151819051e123872e82131f1c4bd81088277264c28d813a82872634262867f10ed04ee2a085d6826b0fe4178869282470cbc0c1412187e60fba087c98f0da21782085c4ad0a010426338893c81df24dc32c400788ca001c39b40eb86b60d7c4d140e78d6a16643c440e5905e1e32044c0eb17ee2c64606866109aa032404440e193460ea43fe40c1837e0fa205ec38d04fa096c1618298817726543a18817020901d62c7807481730b243cf85230131025e0ac8143012d02de6d38da9114e22ec45b8889068e0ef2058c0b112720602059c4c3086502c64c380ef024102a603e82550f750286458851a812f1c640ab85e2812726543c18880812324142c7841c811f23dc3b8834e811313d41394083832e19f2040c48704a501c6499862312a61b22000c001007a265202dc2c911d901264db86788087097c4cb403d93321e5c42b816c80631e0c018403987ea065201ac8290f06259a018c95d0091005e6dc84f88003005c0f48000805b04ec26d400f8e9a16ba006c1d30ce5000e6d884e68003264c018800f131e010c11581a900b6265c1fc8089001a0c6412f80010e821e1c01a82d305aa0bf43de868b0d2e00b408d83cb007218ec17982f700060a3a01ac993132e097c18c83f900e21aa441586970c750006007898f008606a43848989132a00043cc88ff11b10006007898f00020224018800d132e016c02181a90456005c4c98995105200d41e582d305aa0bf43de868b023600e40e082f300fe112c01e87310b7d00f64c98319131e1a8c0018082806b003c4c78001011200c402d804303521c244c48017132a00d426488ff11b100d64cb898f132a20a422585bf13260fe412f882b060e0c3c18583190d5201c42108427035208ac4ca873108161ec40c08081023207343918173038d000e05480bd040d00064c9899704be0c64007898f006200341fc804303521c241158989002e2654414802d048a00d449382fd028e05343cb895100e21aa4415800104f60cec28188d70dd600f434a826711f618bc04b8405134e152c34287e90cca000a044c00f131e010c0d487091312005c4ca874311d224542ce85950b8d020600686971326097c18c8301049e0c2c040405b801e263c02181a90e12262400b8031132a20a4266895d05da) (q (ReplayFast.packedGroup 6 0xbcc6848783123a04d4227850700d20cac19381df05321cc42df40198032059c04e80dc811f30bc58c8197173e07cc3248757196e227c2d48543002a265c68e8d970212156c6028987165a18b43d782550dda1cbc3a481f91b0e351448e82b91a12023a045c98d02f6263c00a89970116029c05287350192010466640c99b0e30bc58c8197131a265401e8997000e05ec00a898f0116029405381d5173e07cc2d48cb70c921d5c2a18c050d2e2fb437881a90f461cd434f81150212041c0278d451a3a365c12f89890d7a156c11580471a12204c48e80af02a222f417784a1165e20bc195882711360e2c17981f7051e1aec1cc839d0b460682023c89f1b0e24fc0fc82b9011e198460b8c1901920ddc34785c50f3e1c3c33182db008d023e6c385f303ee1cbc6d38da90e0622ec1b380ef1a4a171414a408b985e2c640cb89870f5e2cb43b085a9196e19243ab854302f600544cb898f131a265401e81a9123a34246a283f91a3a365c4c481090ab630145cf862d029a0c0c37685f301163334397870301de0b6c1548d870be61cbc0fb87031b4e36a40778d2511760d9c16d85c505cd022e3a68124802b262442b8263132a1d4c3aa862f010a1cc4003898f007a26341258453029205ec0a282fd03520824084808f020e013c4cb83f91312010c3cb895110ae1af411580150212263c0bd8995007a023c3cb81e312a2215c3a987550c5e24a449680850e62001c4c6824b08a605240a282fd1312210428181a9132e0fe402186bd045620a41678137107e08d429a83010a9e0dfc2b281e10aea1824045807d064607241e78687019a10d447d88d88117263c2298149028a0bf442083f903520e9c34b8267019a11cc07f8490802b022c0c38507058601f400a8235064e1a2422781e10a9e0dfc03486090aea040c19181df079e021a045c98f08a605240a282fd035208241fc822b074e1a5c34a8267024208ec03480e10602022c043426391fe1e3a045c08b03bd038618b8313107e196c070424b9312215c13189951312263c0bd808f132e029c052824a84c723fc3c7424b8eaa1d4c317803d0d2e0fe4021879712a2215c35e88ff086e163c14e82350d9e1464253855d013606261058097030504c6409816b08520212047c995131205ec021808f130d049647e804111ca1e3a084c3051329032e2c780cb091e1ed414c40dd8cc207da05cc0b90139023e3b487b510ae23fc3b4852d0f1e239c46f8308808f04b410082190a26079a003c989132a01d400340278d3e217c1f6845a804304c4092400781ba26244ca8d870af22c640418bb3185e009c4c38b2f0042216c68e8d45000e1cc408288131a122e7c0478849130a06e2003c00702f626244ca89970042347401e80dd10ba009c597898704be0fe42c785791632020c5d98047185e2c640cb80830c921d5c65b89890af22ecc5cf830d048e13a44ca80dd00420c142ad8d451a3a216c0138b2f130e16a42a18d870d7a1d343aa8ccd011e217c3978d09015e0ecc45e88270716365c0ab404792b204140788813008e01040844007932a263c0bd898d007a26244cb80dd00422174182855b1a8a347442d83f912f2009c5978987185e2c640cb80830b5219243ab8cb70a86361c2bc8bb3062e0c4c183882710422094666889f173e0c3404782471a121cbc05780071b2e055a010c027130e2cbc06e817b131226544cb825f0d7a163c2bc88ff1632020c5d988cf053a003c3988263132a009c4c3898f02f600f44c4858f001e26446a28cb7185e2c640cb80830c921d5c666889f0ab623fc467873111ae239c4cb829d01ba16a42a1825f1b0e1af42bc8bb3131a092c195882710422e7c18682470e5e008465b89890b1e26540078ccd1632020c61785791766037447f88d713221a241258b9f061a091c39788271a8a065c3248757113e156c47385a90a86361c25688a3071634746cb8156804308d40c4854f01363474156833b1b2e197c0108156855b0c4c18b89910ab6265c1fc8d87131a25e40038d9702ad098e2378d1d02a204266a28d87185e34245cf808f9322156c65b8b19032e19243ab8ccd113e16a42a1893f03f20ae4602830d048e1cbc38180ef1a4a0b6c00b87c70212023c131424b932a1a240bd89890b1e003c4c88d45196e30bc58c8197010619243ab8ccd113e156c47f88cf0e62265c14e80dd0b52150c12f8d870d7a15e45d982f5060e34242a78d97173e026c18682470e5e093c27684510592092c093402781ba26244ca803d0d7a163c47f8b1901062ecc0bd8c2f10521cfc12e855b004e216c68e8d45123a0ab439882eb0a610ab6684885b060e217458c81970b5219243ab8cb70a86265c12f83f91b0e163c2bc8b9f061a091c0d7891510fe0332013c9950e7e156c06e8c2f1632065c04185a90c921d5c65b854302f626244cb825f131a361c35e858f11fe301446b88cf0a060a740078731199a227c01388e710521af42c788ff0d1207f4366856f092a00a42d98163116a10ec4b7815a804f0a64237802701961fbc0a884ed1a1235146cb824f0e5e19845f686f0835f22fc3a68ccd113e24fc0fc82b9091e160415640dd82f626244ca899704be00f41fc898f131a06a435e858f11fe215c21b899d12a21e5c29688cf11ae140c14e823513221cc43a988e7059e12b431980ad010a) (ReplayFast.packedGroup 6 0x361c2c78579011e1af40078d450842109c2ad8cb7185e2c640cb808b1a1200cc020861f199a16a432680071632065c30f86490eae23fc602898d0f6a0a744ac822900d206bc24e866117da1bc2003c17b00661a7c4c78995007a003c0f18007131a08ac0d48109084e10841e58c2f196e156c6a2899704be023c4c48d87011601046668b19032e187c2d4864d0c921d5c44f80ad001a2e7c1ea802b1a3a2cbc2c788ff0d7a301428c855d00de1cc42d8887f049a07fc41385d10c0221ac5f68737065e022402f406f932a00f4007803307aa05ec4cb83f904be018c6178cb70212156c6a2808f1b0e022c0208ccd1632065c30f85a90c9a19243ab889f015a03c4344806e812f1cc44ac405f8e5e055a019c08b006600ac4c489950b1e23fc00a86bd007a05ec4cb825f131e003c2108427021226340d480070456025c42e833d06760f2417d82f9053a197c3988ccd001a0a6404c868900de017c08c832b0ffa071c45283a903a6186a02fc007132a00f40bd899704be26240458033012e003c1e4858f11fe217414e898f05f61cc417c8ccd131a06a411581fd0ade00a4037811906ce071c02f834c801b26341798119001a071a037ccb7185e2c640cb861f0c921d5c44f81090ab616a43268b9f011600ac59789891b0e163c2bc808f002a1af40bd89971a8a0bcc149882f1212049c27b806f0342051a04bc08b0066263c4c68995007a06a44cb817b011e001c08480150056347459789891b0e163c47f86bd07f2097c6a2855b196e30146178b19032e0e8c4af8b9f0c3e19242d487570a86025c0bd898d000e265401e8109132e262400a803307f2263c0d4808f0746100c4af8d09005634745978d870b1e15e435e825f001e351421084270ab632dc61787310e9a01a40318087014a0bcc34482bd05261c8c417845b021608d2052c58f11fe018c28c808705e61a24183829310b615bc41784d702b625d204bc78f049a04144ac83a110b61a2443380630aba0c04179809b0c762fb414781ff11ee01e413986b90ba2176426a8289108e13a43f2885f0a1a02dc153815680d32c640cb861f0b5219243ab8543173e23fc3da8399053a08a42d18779035d00ce0158995007a265c0078007131e26340d4817b04be0fe400a80690792257c084804f00660cac4c480a4811726244ca8015132e263c01e8109000e05ec409808b0166265401e898f132e023c0bd83f9131a06a405c8995007a263c08489890f06204c00389970056263419e833b0efa025a05cc3a3131a265401e8403001e263c0498ccd196e30bc58c81970c3e19243ab889f0212156c2d4864d173e262405787831026001c4cb8015005634745978d870af2023c35e817b04be3514210842705ea22f408288270e620e2c0ab872f048e06845a085a301ee0e6407082e081670b4c16a87bd05be013c12f86e5020a20bc3988297109a0bcc08a82fc812f1b9416180e481172fb44ca8093199a32dc617898900562cbc58c819702e21d5c44f81090ab6030420d864d102612e468e8d87011e1af46a28c0503160ddc3b086f10cc21cbc0ab80fd08a100ae6cb8995007a003c48e8d090212156c4c4808b199a32dc6178b19032e187c3248757113e24fc2d4864d1052361c2c788ff011e1af40bd899704be351401583d50d3e21fc68e883f0e6207e406582b9015a03c43da829d0452160438782db025a19ac10081e70a2608646d488890c6d00ae4c7817b000e265401e8109001e265c00a808f10522624045891d1a12156c6668cb7185e2c640cb861f0c921d5c44f893f0b5219346c3858f0d7a097c6a2898d1a3a07e415c80b312be0f24052802b10b607f41838301014e1cc445f82350ff6032c11484c909220daa015c58f11fe0fe412f878f053a1cc407888670d120a2c1058097098200aa059c91d1a3a20a46c3858f11fe0fe412f8d450842109c4c681a9074601a442e82fb0e2a0a74281873111ce02e4331820103ce144c10c812d05b61c3c6988d330fe21fa40fa820f02d21d7c1638098815b30140c5837700de2fb4431872e814f20a42df82eb10bd02962c788ff0d7a00f41fc825f0352062c03d86a9056a0c1c1ae885b0a9e056c14e809b10ce082c0c1408f801e265401e83cd07ae0f643cb8857002a26240bd899707f2097c4c7898d0352001c11588ff086e163c296878f046a0a743a98633015a219c04284a709be01a414340159b0e32dc084855b131e265401e800f130e30bc58c8197165a1ebc3b086490eae30145cf814d1312263431686ed09d205ec003822b0352265c00a85a90a8624744148d450166023c4c282f908c61232047cccd0e5e365c037408b930a118c24682be80df342468e893f03f20ae4381824f01de3494037879e802b247441486bd007a0fe412f885712a21e5c1ec83cd002a0b3c31c87c3107e1ed43a982350602236411b862f0eca0e442a58491112a24c2037c2db11220b9a034c98d00f60ad435b4015923a20a401e879707b20f5c31c883f0e62021a007c98f131a265401e81a9000e05ec0458453108205140a48927002a003c6664015985e2c640cb898d131e001c4ca803d0352022c5cf81f30b5232dc32487570a8600544cb8453028a05ec0a482fd019e101420181d5041234746cb825f0212156c602808f009e01f40378d4517da1bc46c38019008e)))) (q (q (ReplayFast.packedGroup 6 0x26544c8800d10d2123440f4027931a000c4c580071312131c4cb8333071a009c2c786bd0736026c47f899507f209fc12f89770b8200b40c488c9118204141df868902c900b6003827d031612cc1798352804f000c4ca8027132d007e19983f9076a1e6c00f8584804f001c0d4833307f226444858721001a09fc12f8007071a1d34013801f0b09000e001898b007a2652001c0070856000c0a5802d029e265a016c995132217dc4c940039326262c4c48995014e262c056800713121af42c789930132029414289950f06265c199842b005a100413f893b12660e346c3891d165e02bc6a28b19032e2fb40df8083034e03042bc8bb3173e0c3424587510436156c25c822d00ba264c4c58995015e351458c830d0d7a0a142ad85530972341c0ca86e9009e03f428286e7026233341f586ed104e036465b86ff0e5e347434e87030e1e349415c82db0f8e199c2ef822503ce144c0018dad1b2e1ca202ec05f06fa34746cb80b1064a04042ee84bb0aba09241cd870d09ee017461788f10046230c0f1836c80bf264c48e899500be0cac027402d931626244c98995015e1e0c2c786bd11fe12e400384dd02be05e43f088df118603b42e6832d02560d1c016823e80bb32dc6668b19061a264c2a98d0717da1bb419a897305721bfc387872f05d20b6c38183c7025a3494337871f0f8e09bc3948675046601740f340b19312163c35e800704fa23fc0c684e10452014446188810b9a0cac01b40ad932a26242c786bd091e237c07640a7931a21a43b1818480bf001c199899304fa0674012824904b603f402f8504814b264c04989908133261c48e8992811f085411981e70a2609941134089902605aa004c94f001101be42588f08017121c005406b8ca2121a02ec2270a25001e003898a806f00dc15d404f90261e0c250404d891619a2019c70f01de154c12c402b85b600aa011c8270271001e003843f0046265401e89971312001c02686270c5202941fc825f046a166435788ff05b20e8423088470aba17642f74023800e265401e89971312013431586270c52023c052804f165e261c11a84ef1a12166448a87b507f2097c2ad8b19032e2e7c0f9864900de018465b86450d5e2ecc2bc82fb05b2066c186827500c6118442485431a3a11c4666858109ee25cc0118032809f08d4053404d800e2624026885b0b3501364ca803d132e02b41fc825f000e26242cc86af0d4a01343cc885f046a070a026c0b7130e001c4c485990d5e2654352872b011e01742f6804f00d6265400389890b321abc39586a5016e261c4c6808f00ba013c04488190d1201840f1803d132e02b42da8731046a061c2568851094e01fc06a80df04be26242cc86af0e560fdc36c85d50bce013447f882f0a5611c4094853b02450136026849f052e07ec150855d002a051408d8012811304140fe823506560262035c5bf108e0cac06a808905b10176047855b1632065c5cf81f30c9201bc4ca80071312018465b86451102333432680b7165e261c0598d09007a265c05683f904be166435786a50e5635146c38bb311fe15e41fb86d9061a09d444f893f00ba20640588995000e26240478997015a097c01e83f9016e017440c86890b321abc35286d907ee2ecc2ad8b19032e2e7c0f9864900de018465b86451102333432681e304621cac11a87f9095a2144253807f115601ac275853b08e204a40c1894d0e321fac3ec406b8e622c640cb8b9f03e6192418689890af209d405b8b2f016634244cb80ad04be001c4ca8599011e156c6a28061196e361c3578b430a5601ac011849f05c61da41148d1d035d02c648a85bf119e070c17d895911be0cac42b848d00c6023468e84ad10a207a438780d505720b6c028801709c21f1c27b8d250046240202ec8ff130e166435786a504621cac2da803d131a08144cb810503fa08d41958187095a2144253850501fa01fc06a80db00a2012c07b80f909c21a5c0c180050162018c02e8399073a1b6a05bc0070d5e1eda059c995007a265c05683f904be001c4c485990d5e1a9439585b5131a023c10283ff10261e0c45e841f05ea2474478846908c210a419580b310b6166a059c9870f0608c42cc898d132e08d42578187094e01fc06a88c501b6014447f804b01ee03e42708697030625e400280b100c6017420181de815b001c4c485990d5e2654352872b0b6a023c4c984b907fe204c3c188bd05ea2474057846908c210a40f1813f0656209c4c3813b11ea140c46f885b091a12bc253807f01aa231402884e10c0a05742f28182814b001c4ca899307fe118416c4099895a0354428408f860a2652045c9470eda1a5a044c4ad0f32214203cc9930fbe09a2037cbed018101a639b80d080bf1bec05840339a8a04140cf8813196e342439786ff0e061c3c178402b85520b4200ac697072a0bf44714007800e26540e0857311fe00f4434895d0ab205ec6178b19032e2fb40df8d1d002a217442d885710b2123411a89971b0e06d4006825f07f2156c6a2824d033626245cf861f0d7a21241758461034e0ee46668b2f121217e43ab864d1b2e0a2427a818300f212cc09386610a12205c25a838b196e1cbc0ab4015800e265447f886913120bb42c78235119d003e66681f6801b264441280d2800f067c6cb898f132a00f40848997002a00ac68e8b2f1312) (q (ReplayFast.packedGroup 6 0x351401882bf05f6256465b848d00c61cbc3cc88d50c6e365c0ab400b931200044ca800b0b1e1b7c3b188ff0ae6257417680a5062a11ec1dd885f027a04ca005c9890002001400a80251a122cbc022804d199a30bc5d98631001615e40358b9f128207743ab821707d6365c176899500be21a411a405f8b1e23fc2b9805f185e2ecc318857900d62e7c4a081dd0eae156c68e8995038226644cb83f904be361c18c8d4500ea24544ac83a1196e237c47387870aba227c046893f12e61c3c15c82db025a19ac10081e70a26086427686bd013501364ca8345103e212424640458166265201bc327031d0096012898880631d0c37a402b976626245cf8579011e091a00ac989132624740158001002a30bc5978026805734744c980151a0e00140008d87185e024c4c88ccd0ab624742a98d45165e11f4318806b0b52094c326875712e61bfc15c870f05b6005c3e38d250e061cbc0188cb6804f30145d98b9f00ba25043764015932624740138ba1132a00045d98b2f0c6225040e0801500562f145e3860d0c22183c3098993064a1e0c4ae87251042150405a402b985e2fb402640158056156c68e8993132a1e0c002800103822ecc5978631004e257400a8bc5178e1834308860f0c261c9419288210a8202d200ac00b17422cbc4a0806b185e07743ab8217066a365c6c389971a0e264c04980bb199a32dc37f872f0e060052015c99301262642008cd971b0e265c6a28d250cb20b6c0088278804f000401389951326261c3b1802a806326543a186f4805723fc2c784b108f6232a013c09f00021d8c4ca82ed10d208d44c984b910261af42c788ff0ae6017c3c181c1015e232c02781e3108e1184195813b00a207ac30280e9089217ea012c2ed132a21a44098116802b349468389931a8a07c432c82b905b600ac008c12d0f8e19ac6988d33112208043fb829f03cd00164cc80050666265a002c989000a02b4008898d002a265c13e8999085606a41f1840306320e3412f831d04e223bc1c48417058a054c1118244802b00144ca8991132e1d3400f40119332001421580110132265a008c997015a0014013827d123e261c04f8319133210ac1c6825f07f20c7413888ef135e00c4002891f133210ac4c3809f015a009c13e838d0632097c4778271002200541da82d305aa1eec012403181620e141d582ab002a019c0718976802b0fe41c6827d036206cc00a82a3054a0a844bb861903de00da013c995001a26441a2848d103d00164c48997015a32dc0008579006230bc4c98005173e07441e28bb3011e091c683848704a6301433d87510be634742ad85530aee35146cb807f1b2e2664000800511fe02b4018898d1a3a264c4ca80af035230142bc87830aa6341c65b8577085630bc6a28bb30e421d345cf808f004e091c33d848704a61d442a185f312e61c3c16d8bed0a5e01dc154850d05ae34943e382b70cd6361c68e8999035215e465b842b185e35144ca852f0a1a0b5c69287c70e5208cc130851304a2369c6d48367008a261c04f822d0f4e200406280bc80ff333432689730e5e1c0c4868d2505b60aa43e382b70cd600045d98993011e154c68380ad133210ac6178d451b0e020c394826f046619bc13083c70a2609445f6804880ef209413e838d0b12264c3c187ef02ce0ddc4db853d017a1f7c1248689080e0bfc23640459b4e36a445c88bb116e229c2c780c709021f4c29f84e303e900d64c98783032500c64cb80050062264c2a98d451a3a156c68380ad196e33340008579132a163c4cc88ff006a2cbc3188bed185e2ecc5cf808f009a1cbc3818d250f8e10240d38757113e24fc38782db0aee19344b982a9130e10ac6cb8077056e300c335822d008a0894130851304a21ca46c340779a3a156400085791326154c68380ad185e35145d98d97056e19ac5cf808f0a5e14341e3866f04de020a01ac95d0f061b7c4148035025d00c64c98011800202444828995015e07042c78995104a1e0c000895d006215cc02f80110dde12ec050816c800b26240568999016e264448289950e9a163c4c681a9104a264c21587210e7e17c4380800501f6261c02882310566027c3d384830dba0dd41c182cd132e01dc29e80a9089900164c8800110da26340d4882513261e0c390823f064a101c3eb84bb05fe02ac03f894d12ae08b4251803f078223ac2fd80510c0a180422a8343000a047c29f40b7932a02ce4c88763001a0d1446540ab9322261c24083c10aea20940068381015605fc1aa8514815b26543a180ad1311007e4c8890b133206a4215838d0666097c1f1895f0e42007a058c99313320fe412f8333071a0c640aa815305fa1aa4180863a815b26640568993098e163c47487a8815b26543c18995101e1722053c62f0fd900ee01d83e4814b163c47f825c813326640d4833302260f8c16a82d303761342047c90f1281020e6c3808e80bf1b2c2124045930e027c2788da71b52139404e836506c60d9c02284bf08aa0c9c19481b70e36083202ec631176626245cf8579128219ea024cda71b520d9445c8048804f19440e68b2e8007001c4c58003085600f44ca40038006262c01e89948007001c4cb833300ba0e3447f80270ae6000c1fc827f04be262c4ca88690ec625dc43085c1036a157414489890d7a232c1cd8461005a136202ec0271316) (ReplayFast.packedGroup 6 0x3c4cb88ff10ae26242c7829d086e1d1c00580050e621d543a98235010a029c0c3899308020c64021803b0a161ec400d84f100e61b3c41484c909e500164ca8001001e26243a388ff10ae163c005878f085609f40028001132a00444998857045e18cc0058997131223fc3c78333001e09f41e988e711be25442c7829d086e1d1c18c80430a321fcc07881650d7213c43b980090025001631c8987000a1b0a009c51b08b1004600589970002215c4ca898911fe1e3c199800f04fa163c14e874713260c64078863909e1003e4ca800113221d34121400b807a2652002c9931266204c2238035018603141cb8290800326540028001105206940d6859303f900064c4800f132e097c00989871332004400a806d11fe00142d2899500c2080c000885d067a022c17185e88003004c002899500c232dc2dd8001001615e4597863117660204008800f132e2e7c4a082750a86261c00a84f10b4a0c6412f804d013a301402e86ad1a3a26646c3806d0ab6365c6a28019002e266200cc03b0f6a09ac666889f02ae1cbc24781d9090a2fb429740178632265c12f804d07f2265439889f912b20414147863b017e224a009c011130e0054278800f133201b400285a500260b044c486ad098e09f418c899704be0fe41c689770ffe0bcc474843105350056002843f1319004e02586428023003c00289951322242c00889970e9a216c43d881f003e2632008c0011322242c4c3800f000a26644ca874d001a209439085f10c7a217c02882d9091a05fc321842b0022008404a806d05821062008c991104a242c4c6843d08260dbc2b980a302220ac4262823d055d003e4c488ff000a16944ca8999132602bc00a816f001e21742cd8013128e0b8c2528503132e1cc43a982350472068c045889d044204344c3802f00961acc1fb802301aa25b4195817312761472007c001132a003c0028061196e361c0058c05002a156c4c980af0d5a15e46cb8d070b7635145d985530f06008c00e8b2f0c6201ac1298241199a004432686c71a3a25cc15c8b9f00ba25043a8889f127e1c3c16d812d0cd608040f1806903cd004e19989968023169400c8992801f0014356899513261e0c0128011002a00144c986ad133206a44ca842b0f060074011816f015e16944cb87a3004e1b1c00b840112760bfc4bc804f132e003c116832b10420d1c4358705032216f43a5855d1156087c0f2807d037a012c3dd801302f9009e00289930b4a1ab44ca8783003100964c3801d932a1edc414840f0c4e072c2544019932a058435240178b4a264c4ca88f1118600d200ac9910482264a008c98d087e0012007c31f073a108401c400b8da218743504005804a156c0028001185e002c5d98015173e07444c4857902ea121c12987570b52265c12f8d87063226646a28995006232dc2a1800f002220a400c8ccd113e00ac4488d1d03da0ae4023801700e61084213825f131a0c64022801d03ae073c170879d006e077a00bcb2d004e1cbc3a4803305b6005c3e38d250e0624746844047833221fc354402b985e002c0008bb3000a00545cf81d1131215e40ba848704a61d5c4ca8031196e0c644cb825f004a004400c8ccd113e163c02685a90a86156c6c38d45013a011c4ca80050002266400a8319001626344c4899704be163c47f802500620134008882900561d54398809d185e2ecc5cf81d10af205d424382530eae32dc00c8ccd113e156c6c3806d1a3a00ec3da88750502217c26484a106d6126449f8d971a8a2ecc5cf81d1131215e40ba848704a61d5c65b889f0b52150c0fc82b90cc608040f3851304321af406581590259011e59680270e5e34746cb8156808b263403d822d0352047402a86a90796071201dc99707f21ffc28586968057163c4cb83f904be0bec4ac863b033221fc1804019932a00c42c7874d064218f415f89590596123401d828e802326640078421084e001400a8319132e097c000800b131a26242c78025132a00c40268c2f17662e7c0e8857902ea121c12987570b5232dc2a1855b1b0e35144c38b2f09e208b403680271a3a02742748011013e0c644cb825f0b1e00c402683f90e9a011417d8959040e170403187ff0c76084c0c0805301d50046666872f1b2e055a007c005002a0c644cb825f0002002c4c689890b1e00944ca8031009a30bc5d98b9f03a215e40ba848704a61d5c2d48cb70a86156c4cc8d87035230146a28d1d1b2e003c0088995105226641fc874d10fe0ce2008cccd113e006400d889106ee07b415c8bed002100666178bb3173e07444c4857902ea121c12987570b52150c6c38997180a26346a2809d03ee00ac6848bed0de20062007c999001626344cb80151b2e3474002831904be00044c4858f004a2654018804d185e2ecc5cf81d10af205d424382530eae16a465b85430ab6361c6a28987165e13c404f806d0906009c04e8045001d004665b8ccd113e365c6c389971a8a1bc433080470e5e07dc68487490022023c0ed8049078d006600c8046809b1ec404b8786808b00c42c7899707f2097c3a6896105f6256402c83950ffd0096617800b00022ecc0028015131a2e7c0e889890af205d424382530eae16a44ca89911996151439f800d0be2261c597805108f2027c11680270dba12d468e8721132a20943a6858f1332265c1fc825f1b0e))) (q (ReplayFast.packedGroup 5 0x1447040098012000c4c74009932a1abc008800b033e002400389970666003a008c00b0966062c004800704fa264c3f188130f060ffc26e847f105e1004124875d132e0ccc2b0400f8012001c4cb838d04be0fe4031802c80171abc00480071312002c2158011000e00240058a0508562624357827d098e16641b9849301ce095c2d684ff03562634118800f09de04141268689101a23fc011840d0d8e261c4cb851901e2097c3f386a900f605944d084d7079600fc09488c102c622d40144011932612e44098783117a02241d980fd104e20842c588e10afa10e403c8141027e058c0c1864f0a82191c2b4827a80172624005800300121abc21f898d11e626242cc8007098e026c47f827d1096265c4ac833304be041443384190d12062446089a08017264c25c88130f060224057800311fe008c12b884b12c61b1c16e885910421bdc09d4009807a2652000c001131e002400880010016043c4c64011933218ac3d084d2801f1d543a989aa801726544c48001131e002c4cb86ad0406169400482770afe18a416c8235001e27fc12f81c2801f003c4c9400b8002002400584cf00de2652005c997071a0ccc008827d131200044c7828d0d5a23fc2d2800913260c644ff825f098e1fcc02d827102ca10c400582fd08ce17bc2fc88c1130e2184078860300ae062c039818905ee257c325401193220104004c0010012263c4c6861d0b4a16d2004c0091329003e000878300dd002e35688f280130024000878300dd00264ca800f1332002c000898f0b4a00244c9831913121ab447f8203132e087412f83f906021aa4314804d050208d43da89470c75003e0008942801726544c48001131e1ab414189930632002413e800b1332261c0368997071a1aa401d400b932618ac3cb899704be0e342118337010d00264ca8001131e26443a685a5104a002431380f505ca13ec48b40098002263c2d285b4800b189c31481b88003001421f8001000a002420f8992801326244ca80050002215c00580d70e620b8c252826d06322634004884f086e13c416c8187007600f2005c989131a265c4ca80010e8e002418c8043000a213c27888570c560e3405e842302ee018a004c995000226443a68242800b265c47f8001132a215c4c4858f053a10dc3a3800b12a200144c6891f0c4601c42b98833130e264c2008319008600243988211046a142c0c384cb0d2e0e1c28f808707b20bf402c8244801300044c48857132a00144c680711326010c18c891f130e027c3118833080225440a1800f132e23fc2c7829d0e8e002c3c7827d066601941388189010e03cc1a482fc800b00044a889950f2e) (q (ReplayFast.packedGroup 1 0x2644412800313261e0c409874d1011000e01e800300122644003842b131e003400240038006002c4a180091322001c4cb80410225002e087898c800b) (ReplayFast.packedGroup 0 0x9fe262c00089950012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400089000800000000080002400000000000040044020000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400089000800000000080002400000000000040044020000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400089000800000000080002400000000000040044020000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 77, 86, 90, 102, 154, 157, 175, 215, 228, 231, 235, 250] 0x400089000800000000080002400000000000040044020000010100000000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
