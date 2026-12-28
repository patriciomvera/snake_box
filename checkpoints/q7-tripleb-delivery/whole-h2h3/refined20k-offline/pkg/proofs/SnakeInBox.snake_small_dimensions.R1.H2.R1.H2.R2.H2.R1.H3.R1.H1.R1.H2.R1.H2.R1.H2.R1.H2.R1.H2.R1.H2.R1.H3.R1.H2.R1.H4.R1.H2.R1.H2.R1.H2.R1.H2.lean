import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe35bf24e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x120810)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb8d6a236)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12b826)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x114a27)) (.fork (leaf 0x17a2844e88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd7da8248)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10960b414)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822844e891) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe7dc838e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd0d9a244)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1035ff3fc)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239454869)) (.fork (leaf 0x16a2644a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11e80c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xf7de825a)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12681c)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x2bd))) (.fork (.fork (leaf 0x13224444809) (leaf 0x10e615428)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1b235c6a8d3)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1c22844f899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe5dc4250)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x130830)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c728c9)) (.fork (leaf 0x16625449883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbdd742e6)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12c8a8)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2744681d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdbdb024a)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x20220438841) (leaf 0x10c611266)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4d62234)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629c51883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12a824)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x106605262)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11f80e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xfb5ef3dc)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e25c4781f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe05b9370)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394568a5)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x19623445883) (leaf 0x11161b268)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1a233c668cb)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1822844f89d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe45c124e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcad8e240)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc4782f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xff5f73ec)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a228448889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf15db256)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x17a2744a88d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd9dac248)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d418)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1c22844e821) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe9dcc252)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762744d81b) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd259d338)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1318b2)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc357f2fc)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12e82c)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b736c)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x14227c4e89b)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x19226444809) (leaf 0x110619268)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac728e3)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c48821) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe6dc638a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xced96242)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1025fd3f8)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23a472869)) (.fork (leaf 0x16626c49883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbfd782ee)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xf55e3258)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdcdb224a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x16a2944a835) (leaf 0x2b5))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x10d613424)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee3a473867)) (.fork (leaf 0x12223c46889) (leaf 0x139842))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb6d66234)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023fc778bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xeddd4254)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd5da4346)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x132834)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc758723e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12789e)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x13583a)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2344580d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc9d8c240)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2c45788f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224446889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf05d9256)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd8daa248)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x109e0c416)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x14227448821) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1298a2)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b62744d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd1d9c244)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x103e003fe)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63b47586b)) (.fork (leaf 0x16a2744a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc2d7e23c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xf8dea25a)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x143856))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdedb624c)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3545a895)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x63e))) (.fork (.fork (leaf 0x19224444809) (leaf 0x1348b8)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(finish h)⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844f891) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe65c5388)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e2744d893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcdd94242)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x101dfc260)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x13625c49883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11d88a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xf45e1258)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdc5b124a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d452895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x10ce12422)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11018f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb5d64234)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c62cc51883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xecdd2254)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1422744d895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd55a3246)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x107607262)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2744a815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xc658523e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xfbdf03de)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe0dba372)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c578a7)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x111e1c268)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac678cb)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e821) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128820)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcbd9031e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xffdf83ee)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbcd722e2)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5)) (.fork (leaf 0x1ca2b452825) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf25dd256)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12589a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e))) (.fork (.fork (leaf 0x2022043c871) (leaf 0x10ae0e41a)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e27c4780f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x103145) (leaf 0x11a804)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16629451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xeadce252)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123816)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457831) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x105e04262)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc4581300)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xfadee25c)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdfdb836e)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2ec4f89b)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x110e1a268)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19e2444788b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f63cc758db)) (.fork (leaf 0x1c22844e899) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe75c738c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da394668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x122814)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x102dfe3fa)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a472869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc0d7a2f2)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5a034)) (.fork (leaf 0x15229c52889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12d8aa)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdd5b324a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2b9))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x10de14426)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x101147) (leaf 0xb7d68236)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xee5d53a8)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x124818)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1558fa))) (.fork (.fork (leaf 0x104a07) (leaf 0x108e0a264)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc7d8830e)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148689288))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ba354668c5)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x113e2026a)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be35c678c7)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe35bf37c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x120890)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc5388f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224446889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb956b236)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12b8a6)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd85a9248)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d459893) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x109e0c264)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 14 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb155b2b4)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x129822)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1762744d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd159b244)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x152874))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11e88c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xf85e925a)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12689c)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2bf))) (.fork (.fork (leaf 0x15224444809) (leaf 0x134838)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2b44680d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4c821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe65c5250)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1308b0)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a625449883) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x87)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xf3de0258)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdbdb035e)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2cc52895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x10ce12266)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x10d18f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5563234)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c629c51883) (leaf 0x148860))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12a8a4)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd4da2246)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c4568a9) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x106e06262)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11f88e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x17a2b45288d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0xfbdf025c)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba24c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3945a8a5)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x11161b434)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x115623444))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1da3ac668cb)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe45c1380)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1722644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcb58f240)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21d439835) (leaf 0xffdf825e)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a22c448889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbc5712e0)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a864))) (.fork (.fork (leaf 0x10316d) (leaf 0xf1ddc256)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12581a)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2022043f871) (leaf 0x10ae0e264)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x138840))) (.fork (.fork (leaf 0x102145) (leaf 0xb355f2bc)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x110a1f)) (.fork (leaf 0x14e29451883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xea5cd252)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd2d9e33a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x105603262)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744c895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc3d802fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x14c868))) (.fork (.fork (leaf 0x10616f) (leaf 0x12e8ac)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdfdb824c)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec4e89b)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x110619430)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de3ac738e3)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e899) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe75c7250)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcf597242)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe260)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc05792f0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5702e)) (.fork (leaf 0x1131a7) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf5de4258)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdcdb2362)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2b7))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x10de14266)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c638a7)) (.fork (leaf 0x14224447889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x11b806)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d5254)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2744d895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd65a5348)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b448831) (leaf 0x15587a))) (.fork (.fork (leaf 0x102a03) (leaf 0x1328b4)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc758730c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x11361f26a)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 28 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe214427849) (leaf 0xca58d240)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2fc588af) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x13a844))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba56d236)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd95ab248)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x20238440861)) (.fork (leaf 0x1762d459833) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x10a60d264)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb255d2b8)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1822844e821) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe95cb252)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd1d9c336)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x131832)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc357f23c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xf95eb25a)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f897) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdf5b724c)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be35c4f897)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x15226444809) (leaf 0x10fe18268)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x10f18d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe6dc6250)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xce595242)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1025fd260)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16625c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbf57723a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xf4de2258)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdc5b1360)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2d452895) (leaf 0x2b3))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x10d613266)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x11518f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6565234)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xed5d3254)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744d88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd5da4246)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x10760740c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc6d8623e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xfc5f13e0)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12781e)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x111e1c436)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(prev h 24 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 7 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac6d8cb)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844f899) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1288a0)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x121812)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x1005f93f0)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12e25449883) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbd5732e4)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x85)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12c828)) (leaf 0x1ea3746a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2744a81d) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdb5af24a)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023e440879)) (.fork (leaf 0x1722d459895) (leaf 0x1578fe))) (.fork (.fork (leaf 0x20220438861) (leaf 0x1338b6)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10c145) (leaf 0xb4561234)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1c629451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xeb5cf252)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123896)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x105e04406)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc4d82302)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef25c)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe05b924c)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f636c5d89b)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x13623445883) (leaf 0x110e1a432)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1378be))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc758e3)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe7dc8250)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x122894)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1661cc1b833) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1035ff260)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239464869)) (.fork (leaf 0x13a2644a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc157b2f4)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0xf75e725a)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdd5b3364)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x2bb))) (.fork (.fork (leaf 0x10ea1b) (leaf 0x10e615266)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 57, 89] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 20 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(conC h 6 (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x104147) (leaf 0xb8569236)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149862))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xeedd63aa)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x124898)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x10e1b1) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x10960b264)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc8589310)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x19222424809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689510))) (.fork (.fork (leaf 0x10615f) (leaf 0xe2dbe37a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da394668c5)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x113e2043e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xccc161437986ee255411e82c509321f6426b437792aa1f0c25384d684a3256420688910aed092e128824b03ad0dd60ee833d0cde1c021b9c95b026a0d5c0b343718eee068c3be436f83ca172429f853686db256c2aa859486c31dfc503877c869f0d3c3274353917622f40b5c16b12b50d3e2f5834d8bd20cf21a3c6fd140a1c021a0c815102e076219ec70d0e0e077219cc6b5115a1be2199c28f05161ddc4828962865f061440081d8864b136c4aa4321860e0c7e1cf837a862f1e1c18b431b85ba0b0c18cc295052e075a18bc78b03b90c5626f8954860b155440b8536860719a4428882886031c8439281d885130a3414481d685230954123428385260a440eb428185020a0c0ed42ed9baa379211dc23b18890b9e11d8c4285bf08ec62042db847630fa104c20916b50b461048b58857f08245ab42bd84122d5215dc20916a5084e1098b4c8573084c5a542b784262d22153c213168d0a961098b44842f085c597429f842e2cb214ec21716550a1e10b8b28850b085c593427f80162c7a13dc22d158d09e61168ac484e708b45614271845a2b02137c219154908961128a9484db08945494227844e2a1a11ac2271509085653b8235042a29a2135c23514c909a64a98430811b25440464259920a092633d8840848f0b5416142458b3e15142be42438a2a145c4b742418cce2144415423f8cce214434a423d81e6255a11dcc39000230ea0b3c16712b508be03a806e8453206440d81d8843f25642be89d50af5086e54e8a9f010711cc4ae8082842f2c8c0f28b2484272d045a181378aae04dc4ad4211966226845994209969e07ac5a842018952257a06ccb0f161a2b844cd8ae2816b2bdc06c8af88017002c5848af715f20384005822b045a2c2405a8ab7158e2b64005822d04322c2405a8b0b15de2bc45708ae315aa2b1411d8ab481c32b2c4cc8acc816b2be457b8aad13222aba005c23d016a08b4564822b157608a455582251536038410482110426085c100800b1bc63784515400b801628e2100c201148d085e10d8a508427085c52f4211842629ba104c20914fd038610f8a8c816b08b41158219044a089c56e8adf15962b345638ab715722ab45578aa7152a2a1c07082150422299c5348a6314ae02d452a40e194ee29c453980e1045d08f6116822b04322bcc57a8ae115c608e456c8ac7157208ee5528a9d131a2a7a11ccae315c22b2c4ca8acc846b08d452981df14a908d61088a56845f13b44ab422d957a07a455f422b843208a45544219845608b410c8215042229e453d8a7314ce29a45318a57013e2952116c227151108ae1128a96845308a4113821f151508a61128a98844f2a040018a82844b2a3c0f08a90843f082410c8a7c8413084c1048a6c8427085c1098a5c842f086c10b8a4e8437086c10f8de11bbe28a210fc00b146d086e1008a448433082410a8a6a8413084c1048a5a8427085c1098a4c842f085c10c8ddf1bba289a10cc00b1469085e1008a42842b08241088a588413084c1048a4a8427084c10a8ddd1bb6289210ac00b1465084e1008a40842308245248211042637646eb8a208427002c5174211840228f2104c2090422376c6ec8a228423002c5184209947e08064a88a3a8017253451640098012274c00541f78012274400541f18012273c00541ef8012273400541ed8012271c0054007801226dc0054005800a25fc00341eb800a25f400341e9800a25ec0034003800a25e40034001800225dc00141e5800225d400141e1800225cc00141df800225c400141dd92a6253c4b541db92a225344b441d9929e254c4b341d7929a25444b241d58016250c00441d3926e002a0e8c93500150726499800a8387243c00541bb921a002a0dcc8c7001506de461800a83631fdc00541af8d26001a0d6c691000d06ae347800683531a3400341a78d16001a0d2c689000d068e342800683431a0c00341898d02001a0c2c6590005059632b800282c7195400141618ca6000a0afc64d001505062b78006827f15b4003413d8ad6001a09dc569000d04e62b3800682671594003412d8ac6001a093c561000d04962af80068247157400341218a62000a08ec52f000504662968002822f14ac00141138922001a088c48f000d04262468006820b122c00341018912001a078c487000d03be242800681db120c00340e78902001a072c45b0005038e22b800281bf114c00140dd88a2000a06ac44f0005034e2258006819b112400340cb888e001a063c445000d031622180068187110400340c1887e001a05ec43d000d02ee21d8006817310e400340b787ea000a05ac3ef0005027e1f68002813b001c1f480048137001c1f380048133001c1f28004812f001c1f18004812b001c1f080048127000c1ee80008123000c1ed8000810f000c1eb800080ff000c1ea800080f3000c1e9800080e700241e7800a80db0f1c004406b86da0022034c13b0009019e089800080c7044400040618136001202fc0970009017603680008097019c000404380c60012017c061000900b602f8004805701740024029805e0002013c02d000100960158000804700a40004021804e000200fc025000100760028021000d006e002801f000d005e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x173411441c5804a008c01b803512b2008400f802f00662554074841b12c622441e783a30072077c0e281c6839b0f9c0ee41c58fe211fc4af81cd038a0e9220cc41912b1071e0128023006e00d44ac8021003e00bc019895501d211fc20d896311220f3c3f883a30072077c0b8895f038e073c1d2441b83be1fc412cc47f04b2257c30e84990c7a10121d1c0e9074603ac23f87f1006625541fd895e82c7058c4aa43f5892a11721d1c03512b20fd40748033005e008c00f83a312be106c1f443f9827e04ec2ba43a381d200d44ac803312aa00e40128021074603a401a895907ea224423f803312aa1a6c1fc895e883b151c0ee44158fb21f0c161437792aa0ddc1f987d905850fd6074847f005e008c00f81df0fe20fd41da8963083a09621fac95f01d200d44ac803300720094010837707e90e8e4b18163879e0fcc4af415f87c21dda074c035006e00cc4aa8039004a008400181df12ae022c1d1896302be03a420a843312be2564459816281d3057c1d1896312ae03a4045803512b200dc0198955005e00e40118025003e00840ef817102d6073c0e3844112c61fb41da896312b225540ef8891079e0e944af4441916211040b1895e8883256444883cf12be1874128857902660472219c3cf12be2564448861d04a215e409988b3023910564b183b512c625541e7895f079b256444889550c3a0f542bc813312aa1fb421a83cd07720eea1fec39103260e021f3c3cd03561b521efc4a70d32136436c83c582020cf21dcc45f01be0774337877e82c72244494869b10ed047634d84350db221e419e811d02c6117c0ec43b18b8214da1d2c9590c3a19ec4b183a508ca25741998268874b25641dd83b084d30e441c0415f8746258c01a8959006e00e401980250042077c0af8269007200dc0108025006625544b1803512b20ed41e7889103be257c4ac89550c3a135c1ea849f077509a6448869b116621e443b82691252257a134c959112225541e7843502c60f9c4af415f92ae1fb41d1896301d200d44ac80370066255401780390046009400f80210006077c4ad817102d609f41a9867b077e09a421983df0b7e057c09b83a482bf0fa434d83cf12be0ff40af43a3805e00d401180330042007c01c8957011603a401b802503be0e8c4ac84410fda25644aa800304b20f1420a87ed099a12ec3e687d705ea0ee44af84050c0618bc2e5841707c219d434b8777089210ea20ac89112b2257c30e87ed07aa15e421a8133079a0f2c33781dd08be0eea1e2c95912aa000c4488415088e257a1d1c957011603a401a8959006625544af844b006600d44ac895f12aa00341d1802f0046007c0ef83c511220f1a1e2c95b02e205ac1af813706ae0f12225c8910d360fe2224c70b07a1111e4ac87ed112210d44aa80030c3a0f542bc8133079a0f2c33781dd08be0f1a1e6c109079910563f684cd05ee10544af444583ba0cf434b865d0db510563e18959082a15e20e1c1df0fda00cc01c803512b20ed44aa800d05ea0ee44af83a3112225644af861d0006005c1ea85790b4204cc2d281c28887256c1ae816a8883224434d83e5116610fe43c8a1f10ed0f964ad817102d604dc4d288b507c910f62d085a512dd10ee38189df0e0110562d285a10f9a1f643eb82c307a20a3c20a877d0f2e25bc48b8637087322fc49d425992b605c40b5835f026e0d5c12c83ab143a1cec33d8776886f1b9437886d8886b1b5c50486d483e336cc0f88db4886325541bb83f30fb22714164437986f2255220ec033006a257c20dc95912aa187424c863d083618f4202441b92c60edc3024419824604942ba43eb91221a6c1f543fb92ae10ac1fd44178b9a172c0ec43c583be00341e243e18e760f8220ac5a50b3e0f441b881dc880b18144fd860a87fb1c2c44b86d887f7255c31a849909ed0fe60ef800d123e0e8c114887487b30f644aa43f58fe611fc4aa838b07e7255430e849909ad0fc64af861d0c6a1264494860487df128426b43ed8d362564448895512b60fa4107895f0c3a0ddc12889290c0a21d424f8229023a258c0ec89c502c60b243ec86d687d72484406887c87d31a6c448895b02d605c445a8137134a0f944b183b710ed0f9e4ac89550c3a094426b811d093e07620afc9591122255430e825109aa15e4099815f0b790f964068258879f1f0c1e743e383b2045c2bb437992be18741bc43e18e7207620b8c17112b50f76088813903b90f6e384870b12dd0f6626b89e909a90f5e3ec87c305890f562bb895887a704740ec41a782260cf40ee81a70da9070e4b187cd0fae0f441e986750cde07640ee85cb023a180c30488dd11aa12e431b876112de070c24943d38eee1ce40ec85cb0c12161c2c283be87a323f4481896e879f1f6414582c2879b069c0ee43cb8efe28543bc43c791661a6c48f822910fd0e2e33d838a878b0e8c1d543c3826a0d5c0b943bf8df6282437c437792aa18741bb43a586ae0d7c045803312aa077c00683bf076a0e944af43bf8cf600d44ac8037006625540168039004a007c01081df12be18741bb837905f20e2c26b849f077e00cc4aa803504a10efe4f883bb8a82076434b86610dad0ec62bb895887570d0412c43a982ca07621d3c89111661a6c43b43a592c609641a083a38e76127c2e6845c84a3256430e8250871f0dfc4b1438b8fb2)) (q (ReplayFast.packedGroup 6 0x57e4d1816c812700cc4aa803700da00d44ac80390006077c049861d12bd039e45683ea8127257c492895512be126404984170c05024e4aa8499012611144aa85050fe20c54073815e823b008400f8039005a00d40198955002e10c44ad8959023a167c4af861d0af1047601b803512b2077c010801f000600e4016803312aa01b400b843112b60f944ab80f90416257c30e892502c615e420286090b42169420b869705f219d439c843b0e120cf408e806d006625543eb84bb03860f441bb411d823a058426a437781e21e021b2c811101e07620f7c6a30dad078e5cb8bac83972f8c0f18be480db00cc01c8021003e00b40e5806d01ee00944aa803707ae00d44ac836511220fe404781ee86d3141407581dd067a19c436e81a9109503ae284850b01d50cce48287390cf2069e3c089e70ef503de07b895680db00d401b80330072000c012802103be01b4199416180e610d43f6865d02c2039c0ee411d886a069c3f6811c866725644b1889112aa0f3c1ef83d512be0ccc1e680d507750cce4aa84d7093e0eea06ec0dd0232076213ec67b11760efa08ec65d023a05820f7c9550d32126c36c84d90a0a0cf20b0c67502c21dfa0d3c95500e6069c26a418592aa044408284d482c70bd44ab41339b2a07bc6cb406d804200cc4aa803512b20d9403681cb006e00b401c8025003e077c0b1800306d2257c4ac89551122256404785790b42169421587f10c6a126413e81dd0cde061445f81330f9a1f5c20a83d112de1cf4199436992aa25644ab80f90416257c202849f11220f1a0b1c16312bd0d9630e895e86671e4c3c0418588561fc431a8499030a09f607381010a05081e2a081d8830b077419e866f0d361c120b1c06d006a256401989550072000c01280210c3a058c3f883f306ee18d424c87cd0fae0c542848505051e2244047857903ba169433783d10f021e4c4b78009122e10e20b1c033006a01b40168021003e072c0ef895701f2082c4ac89550c3a101424f8891078d047607681dc80db072c01a8037006600b401780390046009400f802103be058c4ad843112b22554001811d12be25544ac895b086210cc001849900da081c202406d92aa25644ad8431086610dc3f8817102d60d4c09b827d07160bfc080889100da19ec1df411d92c622441e78185026a05b41ab836512be09440e2811c830b25544ac895b08661fc40c289a302da257c45e827d05fe04041b483b8830b25544ac84330fe205c40b5895f06a604dc13e82ff02020da40c241638042008c0198955006a25644ad8433003e00b40e58431005e00e401281df02c6258c21b895b08620f644af895b12aa10543f6867b06660eac10189a312ae05b424c88bd04fa106c18a43b9886a25640c2841900e607741dc865d07c50da633d841a830b07144ac807303ba0d841dc8369030a15da0afc67b120a057a1c5c7c307560e2a21bc95b026a05c4103895f09321012219c61d12bd10c64ab820301f1106e27283be875705c41a98137075611f407c895687bf18744af41cb839600d401080330072005c4ac8037004a22441ef895e87f7255c4c780f287bf25541eb89590c3a023c1ef83f9858a270416041cb8396257a045c08b08fe255a1f6cccd19c10f96459869b087d07b669981ed1a690f4e459887e86f336bc1e941cb8042007c0128033007200b401a8959002e0de44aa83d707e6263c4ab40e9806a00bc011801f07f203a44af8959125222444ad83e90d3621dc45a81cb02d90e964ac843107da255a074c021004a00cc01b8017006a03a44b1802d0072007c00183a512be2564448895507ae1a6c36c87070c3a07140ee810107ca129c26c43f981d2258c1da801f004a005c0748963006a256401b8033005a00e4010800311220e944aa83d712c625644af861d07ca129c34c84d90db20404383808f03b90f9e183837a8707270c1c143e585160b021d2c95902c60de44c7895685fb023420c884684b304b442540e98042007c016801701d21fac01a895904b200cc4aa81df0042007c011802f005a005c1d280e884b300cc4aa81df0042007c011802f005a00d400b80e904b22562036c435086e01b400c808d03b903a64ab898f01e5005e01a89590066255407487f105fa0fc400b436983120da442341f183e236e21e9c1f11b6d0bf607487f1002e00d40198955005e008c00f82fd12c625641da895f0c3a1264494860507460fa21e2c84f109a25ba1d1c63d12bd0bf6019895501d200d44ac802f0046007c0ef83a501d21fc401a8959006625540178023003e077c12c40eb920223ec4b7401780662554074847f01d60bf400b436b870a26c41bd4185830a0f4a0e6c1cd09f90da60d481ad0da90bfe4aa861d093213620c4c18903421b5217ec3fb12bd07364ed84fe838b256430e808e82670cf434d86d8811f25642bc81330aed02361fc895880db19c40d48019908628744234017874603a4075847f006a00dc0198955005e00e40118025003e008400b800d011a023c00c82ff06d607141f28963079e01b2039c109039901b64ac88910fe21a6c36c806d12be2564448861d093218f412884fd0af204cc1e2406d92b605c40b5806d04fa22d44d282fd00e60da21f2c1c501d200d44ac803312aa00bc011801f03be0e96448869b07ca257c0e3c61d093218f448f88750c1a) (ReplayFast.packedGroup 6 0x6cc4ae447783ca045223ac1e100dd0326064895481a303444aa447383be00c20b6c16d12b505a60b4895a88c7056c4ac4065800601920abc15712b1117e0ae895888bb079429b41b5836a257222dc57b12b111662ba895888af15f44ac44558aee2562229c1f71261114646c8962889f23744b1444b801224ea224c8d512c5111e304895e888b17744ae444191be258a21fc8d712c50df61be8962887313f44ab443783c21172219c50112ad10be27b8956885b13fc4ab441b89f2255a209c60b12bd0f8e27d8956853b18144af42738c02257a113c0090791038644e80f9104d011e023841312b1029e14e80a7162e2c645878b0d01b203840538b1701b22c345878b190a1a2be457e8ae7044e2b2c1008acc81c325540818af715fa2b9c1138acb015a2b32053c3e304e62be457b80e104e62bdc20d83e3014e089c5748acf04e20ddc10d826d046a0f341358a61130a298a20dc27315ee0f8c4aa8ae315ce029c11340e195c22b9c0708226814f2b2c0538acc883333e40498cfa882f180c4af415982b22562131c25d04c6075a202c0b1015e075a1fbc2e30f760b121f8c95b029604bc0b343c392b604a40ba817080872e442d38b928057010c01583c281eb03d44ab43eb83be1a7421483f6879b0f3453a427384e62c021d1c3a31b510fa61d18da687c709cc581421b84362a821bbc37715610f7e6c688b11b1d0f6667c878d19f50f5e2d8818703ba00140ed43d1983e083c60e436b97e62f3c5eb431f99521c3c655427f8582264c16540678c6a1802031c06700c6059a13cc319070d00e601c842d12ad05be0b7895a84df0b1c4dc82c084730c7c4b1422d859e0bbc165422b86ba051419d42198d52100c36b420f92be0864107863912b5086631e8956842f0dac4b1421383262572108c0c3019a1b52104c1df07ed047e08f854d12b1035e34d88890dbd02d64ae85e513e61782059c5430bb9002e10883d10412084c1128b3f042e09e4137800b043208ac1168b1f161a2c845658239016a2b345658b0f161a2a7454f80b3096a255205acaa5157202d45668acb161e2c345568aaf01ae138c4ab40b5958e2ad45628adb15de02d4582426f84de2b5413f80d915d509e613f80d904f22bbc583800b16410f465ae8b6684232dec5bc83d116d208445b543d1844a2cec15c82d1053f2d745b24225853e0f441398b07044a09e457843d1963a09cc5808af715f22c6c587899d161909ce1128aed15d608e4113c21515a1089610a826f15ad085613983d107ae089411383cd04290f5e10d8aa287a30ddc55943cd879a255c538842d14e50f36538803914e50f1e615800718590eee632800518cd0ee6639869f18e90eae1d589571a4e0be469443ab9a4e1fc469443a59b0e227c6c243a39b4a03e46d143939b8a07dc6e3427b9b9a00246e7427984de2b6c13d837704562ada137c2790726086c137439386ee2ad210dca9d153e086c04089548717315c33e8c5887032574472837f8a9617721bbcaad01162aba1b8cb0d161e149428f81dc86d31bb4373884a86bf0ffc26b433381f223341c242ff90f6283443a42fd8bc6257212cc495092e076211ec69b111221e2105c95b11660db411e8677041508f603686f884170db40ec41c792b6165c09280d303b9070e4158a011059067e0c785eb07b506462ed895c824b256c01081250b2d063e2f685f10679058e1c0896282c3255c257863509ed04764b18905101a235208cc805100e0762084c57912b103e647c88e712ba0e4c4b140f392ae13ec01780eb8a0e0772074c18f0322075a072c4dd12a903760c8806e80db1ab435981d880b702944ab4039885e016c4ad403786260c440eb4035867e0d0c4b640338fe2255a017c95709f603b427b402d8a42148c4b7402590a6213c426885103ba146c28e896e804735ac42a8d6c804316544ad401f88ce135a00cc5b90b6e25ba00bc023004a007c01081df000600cc01c802f006e00d44aa895900da006400b83f112c60edc4ac8963076a22444aa895f0c3a12640e282510c06181408c83a302d6067c458887710f61a8c40989c501ba07641d2831501c603942e187f10a0a25740ee839106e20e841bf40178032258c0368035006625540ef80e9002e0edc4b183b512b222444af861d0c72094430286090232127c0ec86a3116621da00bc957005a007c010823d002e03e2074c02d003e00844ad80e90861023635081d8803300d44ac803312aa03cc00c895f0c3a023200cc0f300da00d4019802f0046007c0ef801912b222444aa83e90d36071c4af401981e60064036803512b200dc0198955005e00e40018023004a007c01081df0022257c30e8499124a10dc0b0810902c6228444b89550d2e205433b80eb0fb21f0c36782c90e7a196a075c2ff01d604741b44163882e180a084c95512b2257c30e843702c2249424c816312aa12644ac861d102a19dc17e84450a0a0c54084833282c7105c30140f38042007c016801901ee255c4c780f2803300d44ac88910031047612c884081cf18743014019806a00cc4aa8959003218744af401980320474019808d12a9024e3cd879503b902364af84990c6a101200cc03512b200cc4aa80190c3a257a00cc11d012601b4019802f006a008c00f8039011a10644aa8959086e039c0b0867b003105864ad835306be))) (q (q (ReplayFast.packedGroup 6 0x77433386de810b25642cf8545048a27642464071810a01c210acd5f1add06065c881811725036610a80d9046906e60dc896e8b0f0bb4023821a8b0b322464e457f972216d45c9457d972205f45c945378e1a14da2bdcd4f1abd15e65c885b1172515de32f848a8aeb098412d81d68ae71bf450186fe87cb22441f24571972216ac5c9456f988e19b4624456d9a360bac68e456b8f0203c43bb456997c617bc5f2410f8a92214c412410d961e2c34086810f03b504ee09d82fc8acf33c4682407180e211d22b2c2f512ad158e02b84dc8ac30cf40ee866f0e05157e16c82c28abb150c0ec40c588aa031422b455b9ac635ca2acc2f504fd155e33d88ad0e050ac615881da8a9f0f341d581f107a20a7c1bc82d08a9b0b1c4dd82c28a6f14dc501842311661bfa29cc6d913fa1b6a29bc42311661bf229ac42b04f9035e19e81dd0cce035a299c46f0eb914c64aa84090db2145c06689e101c914be23284368a5b209c09d882e8a57102c36c80d3021114a644480c78cd61b5c06386de8a4f102428380e48a4b22243fd85008a47255c282847b087114861c8837c8a3b103444e86d68a37141c1ee4517819a031c2424515888a041417e450b92aa141423583248a03138c27340ab815202ac0eb44ff8c2a183227ec19d03361352109c8e312c603e447b821302c513ee0cc819709a913e6200820889ef051c0eb44f592aa0094271840702b913c64b783c5112a20aa0e3c6f90dfa06840e344ef88060822098c13108ed03be0778111087113b647b866b105113ae4aa846d0a0a0c92274c1dd067a19c438144e7905e20b4333854903b906a641681a9104d13963ff880103b103a60eb80e90141138e428885303b907fe4ad81ff06e5020e041895482d7083c241415f92b6057c0b54205911621fa01ec255015600f20ffc1ff040a25b226fc2230439137601d80ab028611ca1fec3fd12c5136e1bd830f833a066c0eb4159861e0c340eb415782ae26a40ac44d982ea05e40ed403d807a053423944d7895610da26ac26504ce075a269c67509150fd603d80ce87af335467743c799aa33a21deccaf19890eee6428c98854f321464f426d84da0a9a1dccbe917f90ec65df8bd2874b2efc5ec428385062eb2125c24b17110e8e5b78b888727092c5c142bb96de2e0a142c285078e2faa142c28507762f52142c28507722f02142c283074a2eba141c22f07262e62117c24b05762e120f0c1e100260a0c117424b854a0a145b84031801e00340ef8055049600c21c5c5ab03060f5a1bbc80103ca15542a183b0831b0ef40c64215842a0fd211ac21515fa08d41c58b14854b0854152837715fd04ce09983a2879b0f341d144d19ad235da267cd671aed13366a48d58899335246ab44c79a2e0b7a262ccf71a15130e67a8d0a898333dc68444bf99ea342225ecccd19c512d66528cba8953329c65d44a5994e32f2250c2bf192108ee604823a893b302c11d449797c22fda24acbb51795002e0058ba4881f002c5d143f595fa0a9210ac3f5042a2b4a1facacf15d109ee6de827a85a336ec13d42b99b7a370214fcdbb1b81029e0538b8c84d7029c5c5400b814e002c5c7422584d62dca053c3f5053e0b4415c80a7044a2cf21fac26b16ed0fa61358b7484f736fc13d41f19b6207c21d1cda107450f466cf83e88267360c09943cd9b0204ca173cd7f05cd0eae6be82e685bf349416f42db9a460b6a0f6cd2103da0eac69641ed83da34e215fcc55057d0af662982bc856f314415b42a7989a0a9a11dcc1b04750a1e60c828684e3305c138426d982609b21e3cbd107772ef41dccbab074b2e541c9cb8105770a145b642a5962608d2142c38b07260aec1528b3516220a121c9cb5d16bd0e2e57d8377959e2b9210dca6304350bb6530821a84f70bb413d83931b9509ee13d8dd285db0bb41bb83931b910dde13d8dd0826704cc6c983a51b1504ce0998d9a85cf0b9c6c883a51b110b9e0998d9885bf0b7c1d58d3085bf07b469e42db85b60eac69742db83da34ea15fc2bf05b60e2c63142db877631c215fc3b918fd0af615e82bf0716318215fc3bb18dd0af61dc8c7c856f0adc15e838b18bd0af61dd8c6c856f0ee463d42a7854e0adc1c58c5c856f0eec63542a7877231e211dc23b054e0f4461442a7878e30da143c2e7050e0f446134287878e30d2138c2df04e20f446124271878e30ca136c2db04da0f44611426d878e30c2135c26b057e029c59c82b684d72d745b14235846a0af41538287166d08d65ae8b60843709c41bb821b04da08d413583cc823f153c08f895c869f103c023895485f3001c1a74115800e183c1a740dd83c2022406e40a183ca052c09781148067028417c803281431e84163406f83c20284044806e805b2564445854d0af90096426884f005a009200fc955093e007a1e4c1e107e909161228958847f001411f430583ca0c12190c32112c50d662d58183161e2c34289850d07ae04344aa400986b2002417983b3079105764aa84d913c60c520adc95902b6267c0ae43fb87f603da1bdc37b12c50e161c28962892717844ae44918bbe2572247c0070c9d12362bf89588917000432d43c1800a1a520fbc1f70781033e06789548913135c4aa448789aa2552242c4d912a9120e303895e8903180c4af447f83d2124a10ec00104391136001844c8367) (ReplayFast.packedGroup 6 0x20ba35fc5c10b860762152c2a501b2143457c46bd8c3a0a7235cc847140e212235bc14b029a0c6235ac95f0c2e105a359c95f0b8a105a2b7c27117da3002157c1ed1a9d017e154805f055d09c62b7827084db15bc13642878ade0a1a24ec56f093908ee2b7823a8d4f02c402984728d2b0e84124469387120e343274691871a07da18ec13506391a3e20689588043256c21580208d1b2e442dd8b928ad315a40e5895c824b256c215863502491a2e65487191955041e062810708ad1a2635884290df11a1e4208a171085123624689d908ad1a1600281dc86ab0d5418e468388fa10ba340c4e30ce6212a322c9630e7a11222f7c95f123e1912275c9550bde2754275456f981e07d460640a78ade029c33f8b86814f029c5cf467f97222e4c5bf89af16f913e625184f88cef0ed42afc28b0abd19be2a5866b0a33209450b88268a27144c28c81dc8b8f12644ab423384660872030c07b0192018415643e78b8a171c4b1839f05160ed41f346658d4a1fec457888910fd197641489ff1059196e4ad814502cd06560ca85c712b9193e0bd817712d918b63bb8a110ef118ae3f687e10595189e126862685231cf4148462785aa0b2a28ec6610a3917be2f789548993133426445ef88da141407245eb9ade0b9a24bc497179e2f6a2f1c8e5104d1336242810109110b7e1db89628377209c0dd882a856f0b7c266427184e20ada125c24b173d15be0538ba0899b17ac26642bf8bd6355215ec2bd0ade0afc64942db857a323a0fec2bd191907e668a82da83eb07e40fa895d0c5607f44aa41f992b2189c4ae81f90c5a25522bbc0150bdd14263e8864e879302441e444a192be18d425044d7812e178a234c6970aed0fae24c86310a120f8a184c5c308d2135a0f0c00d03c1097612e83088077014c01d430b88060faa098c30b0261177e2ef895a8cb30edc07c88cf02c50e8e17683a287eb0fd44aa46578d721adc0ec4441920a11020d2c891034919562e2843e8ca7258c01b837c8c9f11c4327465188121b72327c66b11ee1d72184c3090b29193668982da8c931c9423e83608bdf05642ca44c9834a07721f4c95907fe17ba1e4c0870e4219e4324420188ce0f220a1c2f5059902b6056820112a903de335851c81eb255c07a898701ed028e1f484c88077028c0a1803a850708bc14181e30afa2df2325c7fb115a08122f6cd0103db17b468881ec856b21646b6413f92aa0c944ea80e4820f04fc0ee401d99f20ad467d401b803a006c5878b0d021a041c4aa850d12ad192608c86630915191e65489bf19550236353808c867319ec19c464592be09cc4f584468a3f040c28f8954849322b412440cf819e2552321cbd717d9175e4ac840d0bad161e4aa8ae30b0d1906398873503b118fe47285d8839b07344ab4223844609da104c3ff041103465f180d117c918f62f58d528c730d740b346338c3222642294625896612c40ec4131829604c2310c11f1049187e42589f51089013e02783fa8107185c238848881030204041461b8b8a23a4470460d905227c4417460b8cf2122a304c7e104f9181e4ad816d130e05ba231c4630a291816448887e8c072224273438187022572300c20302cd17ce3fe890511c1117e08f845e88c7185430d8462870317141c045f1876a0a420c3c31f1965060e5c88b930306061c0ed40eb8a0a03aa2f7c9590a96222c22a458781b20a942d08af685130a242af454592b622ec1b68545077d038633080e08adb0e44154454f8f9a1f5c4b744c792be129c49184168943126420943df87be153a1f4c56d098d07b62b681ec85db0bb41f4426d8ade09b215bc56f056d0af62b782bc84d715bc250424b85da09aa112c2ed0449086e10d82ed0495029e17680a68727086c1768392850b086c176828517f90a0e176821b050508be176821b045d0a96176821b05490366176821b01b112560058494879b0f7c1e6413387be04ca173c3df05cd0eae1ef83aa899b161c26644c98b0e132216dc56d05b50b7e2b68d1905bd17b62c38d448bd7161c6a345e9893e128c0ec45e78fae114a114c49f094608a2033c06712bd17965f8836b03962ee45e145e392ae026420f80f281a317cc2f781dc819f03444c080ce8aef19dc2bb45e192b212344f881088bbf05a44d581708bbb21b424045db885622ec37c425784a6095c0eb450d961e143458645d98ffa138c41645d78c4611522d1cd6b0b4635b22eac21b05da08bc0f1828300862dfa2e6c7e10f6d172609a816e8b5f07c41e883790b5d16fe34b869d03b116f6165854d04b602aa2dcc69b10f116de444887c8b57187430a895500fa2572207c7ed0fc20fe2005c2ed081e16dc5be85b30b56002a2dbc26b001516ce2be8b688b0f34fc4098d4085db2cc408f8b328437086c2c3895508220bb22b6cd1d1a3615b42d8c7d912a916be6e1827a8b57089405345a986aa0cea2d2c04316d5168e430885f03b9168658781031619167e02987e712ad167616c82cc807700ec23944e783ba139c33381ad0dbd149e4aa85070812149c4f084848a4f149c4aa459b92ae077421080f2838f256c459842b038d16664ae809701361524273814105f9165e1ab833a87ab256444e854b07a9069636c81a50dad04e622281390925165611b821c835706ac0d0877a8a8b19dc0ec42458a22143c4b74235867a)) (q (ReplayFast.packedGroup 6 0x9ee16982f1058d096e12d849c83e307c413d4433924e12bc21946ff832a17141bd413982722572348c33d0d2114d63f585348bb719ec3f585da885310a427c44d7812e135a0fccd0103f1050e0528142805f19ec017406f833a01ba348c4230dfd04e62388617027107ee0fd86908a671e2c2994561867a158421185728f2b24141d082688f2710140a141b3836625723aec46d0f161d72168c1d909ca150c413429f83360c82137c29f05a100c6202803104dd131e4af85c50c2e131a3c8cb0f0a262c32041c9550fa21004041478d838e2724134478989ba0c6a3c3c8050aed128630b84a08f0b036415d478399421e0665b86ee878f33941e3472f85160b543894475811211d2134c28b04d11a2e0d682a6816725742e080b281a31d5c140868b077603440d6472799021c9a394ccf31a091c9e153831f0ead1c760c783d08b2b255c056806687170e2c5c842af855e35ba137c2f5063209ba24ec2950b2901864aa8060833f20442e0819e857b127415e423b84760af2135c49d04d50ae611d826a83e307c415c429f83e20a7a25ec71d09791bc638e8cde8ddf1c7466e424b84961ca2053c0a70e510a1e60382868dd72e7439346c98dd62552072c0e512a90c5618a89548d2b02b437846058e5e2552033c06712bd167e45686048aef1c843774141894e05021f5c39f0d290846008857681870c544aa402981860842013c0270fda00a42cf83f8824b0fac4ab402f92b6255c3f5842b0d920494017833c8ee30a2c362404f92ae03f402743e3883e0f8a086cb0f161a1dc4086477f85160b642a6455192aa1f4404184010d7d045e35c8117038508c611881dd09c6090408b86b88463214c2a886b8843b08c410e40b38166257206ec07701b90a160cd819d04ad09b6142826c8d63093416e86b1138a1b923becce519d90b2618b84e305920772024c95b12ae18d402444d792ae026426b42478516091a041c08312a91dd6444866b104d1ce636e8a0b0da91cae271884a80db19ec03644338fca1ce2100c47d040103ce4ab80eb086603ca284c3170a11078e0f183a48c4f0a2c313466988fa0732164c6730cd20f02140ccb50e5509de16a82c884b30a0413b40e581d6096407247738c62104a33ec67d07a10d364b1891f06990ee61dc826c8ee30014289476f90a219c4425476d8d5e1d6215fc2bf1ac50ee63a883b8837332a4655868b0371061e0c3872a8ed732743ab4761980a0a1a3adcb9b0e4d1d6643b8a1910e50e2e1c58b928eaf32cc39542438486138a0ccc1970332075a0dac8890ff621e20d9c1b3133e06d23aac1e317891d4e31889568ea3078c1d8474f99661cac66c45b789c6211a138cc0104e1156e3fd85b687bf133c31e855b07bd1d3620486d8847b1fec456823c8e9735ac42a8d6c8e931afc28a4605901a247c302419f8a76154422e418f831e067a3a3c8f70a491cee30a895c8e731eec35287b68d070c64160465f83b20c2623e830880cf18d403389f7053901264ab895b009210ac3f586828c37203448f89050c350ef61dd83bc8cab197c305434d92c623a432a406d80da0d321bfc95d11ee0dfa39bc95f123e1714240472f880e141c0ae46058d361812396c95f123e105a047c959081a224404741a78ce6069a35ac95f0d7e1ad238bc0eb02b91bde47f896e85471fec102429b85360a8c38c40b391ee02ca378c499094e1c5a331c7d90f7e0b12269c663100a134a377c66309a51b4e4af891f0d691b2e444869b10fd17663f7844a83cf1c7c37b4121812e026c2a485d881c719a40f3402192ae038c09080208a43255c31a859a89af03ac26b841f0867279c21940e392ae1fac4ad842b085e038c024c06d0091071e4b1828b0a4101264ad842b0fd600bc0e34017802e01221e8c6ff13ba1c0a0dcc71503b906c60d881b886f30f441bc42838da61b2c14145d58da61b2c2ea43df8de20f7a1dec6ef077912f637784bc87db1bbc1f6421b8d96086a1c9c6cb07250a1636586d3050908be365822e81b31b2c06c41e38da6078a24ac6d30929002e369800b176a2f320f8c6f103e10de637883788e571bbc66447298da62eca393c6d317611c763778cca8e37222448f88030d360f4a37bc6af0ded0d363f584270df1067e0cf834d07b5012602484728e33258c1c289b306f91c5e4ab82f505811c4e161899705951c462a988530d7100c601f80b100611bf608f81908df7101416046f78f7e249c25385cc8b37255c24c87eb0a46166a2d7c6f1026616ba310c11f1052286431046f38a86178a323c64719291bc66d589091b591bbe65f828f19810dae5ee836a8ddb11ac375c3dd062915964b1891f101a113a18ac32513ae0c520a0c0ad093215941fc413b828204ea108c211019a282c36e46e9876e12021eec44507ba124a369cba7032a2ea22f2cbcf17b61792157cd5f1a020aba358c2dd0da51aae31e8d6289ef1aac35881d883cf21444174149829213da0d6c3b904d906860d081ad0c3d06be5f181e717c9068e0d181af0c3d1b9e16489bd058d1b9617a80a505891b4e17a80a505911af625386bc89170764320848a8d9f0a6416046cd8f861f6416545878d96255c57b850d045d0a9636582a50b0d1b2e56580ad159906560ca895e8d9310ac3f587048d8f07f465046c585b2029416346c38d461aa40ec46c19112) (q (ReplayFast.packedGroup 6 0xc36223895e84b70c3412d43098e4a0c22019c13f0065007600e8cf8888311044b1445d876a0954397445192be171430b8446889b22b4365443d915a1e9221ac4e303ba19cc30f415782ae2562219c19501f223441be43a18a7a1972199c3a1066510b64ae86bf053211121ffc1950742234c1bd43fb8f7e257a1fbc7bf12bd0fd60f5841887e71efc4af419992c606640e343f192be171436943e989aa19da0e2c959112210340e243c98ba6174406143b38e1a11321d7c09d06fd0eb601c8372821316ec08442b185ae0b3c327405b8fda1fac02d86e6855319b4154401d99f6007415842cb87660bcc1654381813a0264457868086ff255c07581dd08f610b21a7c14512b10d2e2e288e5089d0d264ac853f0bad07de1d681f681f703ec1fa40d7867a1a6c3a680d6864b149c0ee4233844208ca18dc9d70db50c5635484f880db22b403643058e3e10ca031c95f0c2e1afc223405182be05bc0288062855b19b415642e5853a27dc139410b821621da171c06b02d326a40b442e18c2e1214192840908d6138a169c13702cd0b262e288e508a101be03a806e858b020403e838085831e7c4af429b8efa341a14cc0f911ca1c6214ac6610c1509d64aa87c30a4d09b645d868683b7172c182412b92b613640ed812b0c0d08c62a585e2819f01d4067421991ca1ccc2f9410592b605141ae81048277145409d81dc8427256c1ae80590079042e50d88748193255403d82e502160322103c7e10d5e19ec37c41bb815a0b020d8c7ed0fca0b1a0d3c40501b90636206889d0b01050e16c81428317170c21b41838fa21d720c0c70d0ca105fe5e7826c82e70bdc178864e803f25543e8801e82bb32041694151826616bc1bc879f04dd04fe17185b082632e445c9818312b2010c4ad818102fd04be34d88ad01fd04160bc805102bd03fe33d87eb0df103de12f814081d30404082848e81c71fb417a8522819b103408440bf875e0e7437f406b841e11b2034c20d044d00b6016869b0c95018e09481da809f02ac161403d84060fc2016c02d123e258a016c927005900c609b8686805b247c01e895705ea097c3cf802d06220c4c20286fb0d9e0b1435b83191116077c353834f034e255430e8663003e013c018887109a6081c22a404f8cd610d2016c03d12ae097c3cf8865019a0a5435b829710e2244c4368869123200b4066825f0f3e0d7435b833b10ca00f44ab82f500b21ac405286e505c2080c02783fb01fe02fc3538319025e066c1f88173014205442d3806b00d2062c0c6834b069100b64aa802d06ba097c35b833b05ea02b41628663079203dc2f4827503ca038a016c0e9016210144aa861d06ba01641e481170f6a0dfc0cc81310406028409f884f00c6057401640e992aa097c3cf803d12ae0bd4162866312aa187412f879f123221b4489887106ba0cec43280f7027e1ed413a81c30cde1a9c07441a7869e255c35882e30cd610d20aec7cb0879045e3e880f681d3047c07440e38d4e0c62066c03d12ae1e7c12f8713053500f648f83e9007a0c4c06682990632204c4aa861d0932181444580e3081a0572066c3e910260c1c01e80cd12aa187424c8605060e204c3cf8871122621a443289190792045c2828025034d045e0ae831507fe132c233813f022e0762071c50501c628043f582c8834f038c0e182130a8e0e840d340cd819a255430e84990c0a244c43488651232045c2758741027d069e18b81a703b903364aa861d0932181418083ff02ba141427180cd0c1a1d0c39f83f2819b1d143a083f2807b0fa418983110f3e02ac01e80cd07d1034e47b865e807b097c01e831a819b19ac44e8311062602ac409825f0f3e21c419b891312320f240d882990632077c02b84dd08e60d3c29c86d70fa61f241fb86e50fda0b2406680d30182178420d85f90bea17dc23e81d90826150427841b1860e21c41e4891910d2244c409889d0cd61f6c18883130156097c3cf855904fe15343f682e30a52086436f83170c920c041188541022e11ec3ba81bb04260e84316883b08ba17ec2ff84390a1e06c2337c3c906fd19261b0864908f6076427181168263070c08f813108ee04dc35c441d89322b8a1f4c66b112210741f4828a883b257447b854b10da209a1f4c79f0e320e421bfc95d08e218541bf83e90d7d038e271882d01c61072275c0e309d6151c429882c89d7255424c866f03ba0ffc27583010e7e1eca371c107105919be4aa861d0e2d197e44e866e8547195c151441b885a27b420d41d78fa2103421a414b8296075c02b837282ff05fc0ed458d84060dca27ac3010cbd052e0a6814a88db04dc2c68166827f13d4012846d027d18464938610856b0ad46b5455984be1562164c7db062e077c1b0864908f6138c16481c30a820764371860a8fb7151c429882a8fab249c32b87b68f5b0c4c3d646118d5e192a278c611037613c2121c84d109e090a3e7c8f705a11f161cf831c8f7f18543dec6bf0901190e5e1864304e11ed61a2822a8f67150441346fb85ea1bea0a5c14b03ad00f602b803c8f5b02ac18d47a98b8a185422347a58d3622243fd887e8f3f0edc48f8962888f12044f684468f3b185c25384808f372fb4143478383fa1e0a3cbc8890d3621e23c5c9550812141c242408392aa128c041449d881212121deccb709790b4e64a831f0779) (ReplayFast.packedGroup 6 0x100c1fb469188be1792316c39f03260eea22dc7eb0c590f5631183d4881722742a5840b017a116a243c7e1090d19be5e781cb17ae1e6a06cc0d90eb61bac33f878489e3134c5c386eb0cca2dac3c24495892a13c211dc3a508be125c2f2823a8b2716442c9421b89a6086a319ccb90ddd13de65c86f0897b32e425e44a5996e1bc216dc2db194507f60fe84a4850f2fbc143427197de09c2125c24b1791002e125800a814f029c5e3445f814e2f221d2c0a700150a0e14183a487630a0c1d843a385062f12152c2a507450bb615282ec81b303641d142e185c22552067c15b08bd005600a80ce805300a44aa4117822e258a1a0c34112c5009e02b8026891713dc24541f7900207da11cc23912b5182e348895a8bcf02442f3446788ce257a1a5c34b12c517de305895481f703ec4aa45d991e618ca226c7fb089913be03f84ee89970254265428d851a257a06ec0af01b9118e231895e871f0e3c4b145cd9232176221fc6a3087d01b603f806c88531a7421445778fca19043db42958d421cc414a45118d32173220ec41d15f113c624b84f084771d8411d44f18a2208ea269c0d905d9123618384f088db2f3c0e584d288d3195c43f434f805a0d3a1b6c95b0c6a0db20d2c95912aa1a9c0e281a503b90a3630a873681bb0a3406e42fb891a2562171c25f0dc90b1e4ad820f026e0b8a113c91f0ffa22b434d888910fd083610682fb044d04fe09f87a7058d07560ea83c488c7247c23643d78cde258a1e3ccd107ae0f1a1d4c0df0751117e4ae845f08c5033e4aa80ab019d05963ff857702ca11a208dc11b12ba23dc08f866b111214622b0c5f70df1121e34c85608053102401484868d4f255420684cc83070c040c144e99232244c0c7449192ba12442228619031d0eee1c883b5060e0e1a140c7570502191c1dd42c9920a0b221d0c66103b10e5619e83471176108c27441a784ca069c26a41f790a60e820f9c39503e60b5c0fb433b84aa0ed419d469180b2110a334c66912ad1a260ca8193089e25722edc69f04be176a276c54309d9100e4ac889d08061152341c909120a0dea340c8a3110621fa33ac9591116087a0b4c16902cd19ce1898311080919be18382208217249c08545038856140a17fc80305fd19964ad8b7d00861922288c5e50ec111fe288847e83df222433081ee8c7304fc2a6438f82c6272c1c74239828a18e208bc30f0471007e4aa840d0c3a045c00f86c2825304a44ad4663924e19921fac3f50039197e33d88bb0d1112a616c804e894b12942548647194115d617a80a50ae90aee15282ba8a071fac28145758aea098434146558d361582233c92708cd08d619e874d046918064ad81350c01190e33388510bc5172e5e7819317722fe4321418183021c3420485ca8ca319842f1464b804a0b82324cb870eb5188640983070c3d186e4228a1b1085069620681a4811f1a944ac8891011d1836459876c89a72f6c5f840cd91220332264cc95063e1daa047c9550f86103404784d30991179e03c895d0c2e1afc23285490889156e01b82e88a1f097c2f344e188e2138221cc0eb0c15090e352855a83ab0754287824287c7255c271824307c504a6094817502e1068e4ab847b0872044c3bc41a18ce6068c0d0823e888311044b141578c421834417889f02ad182e30b85d48c0b198418d4127824e25622fcc91f12c517de06087028beb22bc151422192c60e7c1bd421d844208722c9c4d70b26163c27186b88b5f076404685ae8be7164c2c786b88bcf1a7c0da4367873a089e1b382268bc720bc4f9882a82171a94444810a8bc318d426b45d9920e18ec45585d881fb03f44b145d7915e1c422eac46b0185174e44e854b0bad0d061a08440824f103422a41238246049a26dc909120a136c4b145d183b216fc21440e781ce257a2e5c9ff0db1049e09382fc81a332743ab80d119550f564ac840d07a913be03c808d09dd1726237847e887f203c21f405580720154029860912b505c64ad816f131205c2186c95f032a064c39d830c8917076433a848a8b7706542e2823881fb200c07e45b1915a1dba001c419000600722d7c64105291426459806485cb0c04284423192ba02d40c788f31132179a07ec8e505c9019608c86ca8077099c01d404d913a08c2020c9ff0db900ae0bc804d01fa0104015806486a30d441ad896c8b570bc416786e68b4f0c4c18c459785160ed414c458d8a96222c0d443d38d5e0f4a2c0c02d05d225622b1c80d115a21ca224c80d115a21ca220c905088227e422440d18eae034438a8ca8878f0f1c681453d876a097c29e453f8d5a1e1a29ec28b02850db64ad842b11760db2013c039004e1be229cc465018514ae4ad83570b910c6e18d86de8a53258c1f0811c84c7066c0ce826289e305142cb42838baa0a0c4ac40f1822603c420d424b84962e44053822516d62da44d68b9280a301444ad42a3924e0a8a0a5c14b12b513ae17a87ed0cf60efa269c52b12b1132e04b869080b71f8402d406d80f201b2162c5ab058912862c6895a852b1ffc14a446d8f52257a01ec03d12b5119e3ce895e889f12844af42e9849e1ed20fdc2e903f509a61348962888f1e344b1429f853e258a21fc7210ca90e0e391861a86f7258c1c1837a85cb258c2278a15087d0a4e172895e80df0a4c037441b8836255a130c2610ac5))))) (q (q (q (ReplayFast.packedGroup 6 0x8f44ab80a505ee00ec20986bf013e0a4c270886d020610c40448037017d0bde069895885c302bc0018617087e154420942d7876a110c1e142b992c61ff41f082c882db00e409b858f02d9078e0f18270817b051428f40af815e000c05e418d8d36112205ec9630b8a17ba057c0af076a08f2057c0af12c6171447289050ac902ee40f8823063502be145867b063e08f42b68d0d19a2000c01c86dd11121fec456869b0afa051405e81950b8a36746a58643015e325405d83710b36117464080bf06220c4c1968335080a12a4241840f0e260fe45708561059e0b5c0c682f70832058c5b5815f054a14d457c8bf9045d02f611e86dd028a15f434d87fb11120a2c18f856d1a1a33446a58643017a325438b8d9d06ce02b424c85f115f22fe464082b906220c4c196833509521054570848f046a0dc420c821b0d4208bc5b5848303190ae624c8957015a22b43fd88890dba0a2c11e800300720ccc118826504ce0cc426d81370b1e080c32d40bf84060a2c01c86ff017e0e641f581370b1e162432d82b106621c4a05dc8ad0ff6222433d8097013604b42a4833305c216da057c8890ff608f4321828b0006097c05780bb084e0c4418986bf0df6198429c859a845f356c0118ce509a60e9422f8497057212d41f684bf0146133c11783a306d61d84363878119e23414326863d1ac635cc0a882e71ade357c6a781ed1a0233b466c8757193a0f4464442358ff622240cf88530ca217a2118c69b11120a2c20a840f046a155c235828b047a185c38c85970722124c11884e908950d9e001861708250cce096833308ad02f611e80030c2e03dc20940bb815e173436e81450ff60a2c12f822d06ba03dc2e28195000600e4219837d017e02ec349855904fe057c0718592815f1b74145825f045a17140ca895705ea080c33d871307f20d9c16b80af0162058c01b858907fe22b434340bb8ff62224321845701d6185c21c80bb0792030c28087d70f9a19742e780bd072d03f648f80fc8bbf027421c4589807204dc2c785de8893258c48f84488adb129c0018927052513ce456835d0e05123e060874c831b185c0c64483807216240be815e88af025c04d8500888717144b143d1979e15b2096c67b115a212c09682488237046c05043c38f3e120a1cbc48f07890dce0ca841282c71a4c327839902c5048e091851503b908662e28923043100c601885de85c3242441b86d310590ad62c48456850f1d541434003800617ec22641d3862212a20bdc1d30ded000e0bd80030f3e03f20bdc003076a000c30b869b11121e7c37488750946127c08c40699ad635b415a885d0a9d000e36e8591041e00e411e814506e6000a004c35712c601a40bd8177060e0a2c246871306860b3c1cb86930709000e36e823d0e2e258c2c880390012000a068c46b0bee044405a4009902611344568335065a249c48c89130bfa0b1c35c802505c1000e2c886dd047a00e438b8963051613cc6ce8ce50e320e241c88bcf16fe134c5c386a117722f0c5eb85971a96083c0a283c30d22008c33d8d5b051615f418f86170d36222422688ad0ff6249c48c89130c861664686872117f20dc400187610476002464a855707a212d43f689570d8a11745708c8106360e4c363866b04e21d441de8cd11912034425f878119b2028c678829b19da133c3268d010c7a07b46b18d4f1ae6357c2f5815080130a2c11c844304be1c9409b8177045a0fac00480348e4b097c11547218c2e063c11882fd08d6152419e42e1909a213c1458311062612a417087d90a9e1c4c3a94717923e113238ac75709ed19fe33587ce8a73214c2f142a98bc603e415443a181561dfa05dc7fb1112190c30b80bb090a17dc29c82e1013e07742f1819f0741137e3e186a50aed0e6e056848084a7094c26f4287979e2f5c337867f050d01a61cd82f700d11bc616a824d0f251bbe2bf83708c67322431946eb884e13d2373c28b0b2e20b40d48719072204ea2b6c7550ad91b963aa81e28dbf15ac39544db8cf6136c3434459817a02e422c44f395f213cc57b453f8a7e13d236ec9590a9609422b1c1450ac508c630b80b509d208c2319c2db0c6513863e884e08cff2ee43a8451f8a3e2562288c6410a21147e2a5867e89e3147c2fb418d8a96063224ec41108e502ee05d849c8697258c3fe834a88870514221435f844e3672111c7c31112035a043c34505aa088a03fc07f010e0d7a1acc4f116fa256c57b895515c214341c983588b6f0c1c2db43b9979e072c1dc456d97ae09c613881cb0add0e5e1cd839712d901f603e856c840f22b410345398c2e14e2270c61709c1112e4558907089502164ac861501090b0e05682c28db7003c18780a0887310e44aa45118f861442323c0b90db50b7612a82dd076a013a2d2c02d04c225621c5c3b10ea2006c1c5451b92aa124c222851b01850d663aa8b931722255c57b83590b490cee1a2833a897b0ef432384bc8c27126430987728db302a41444665854a19945b544f196fa13c2319c7810c66191e3238c9c8b4b1d542d283a28cff256444e8126854b0a943ad86eb0cfe0aea0b4c16912b509c65dc8271179e1d4236bc2550ff622b43cb46d381f223940b146cf92120e7c42546b783c6072c2b746b192ae2bdc28683928d431d6c2d980d88d3b1d442d983b086bf17a430e835e87ef) (ReplayFast.packedGroup 6 0x3264aa84990136177a05fc66d10aa055a05bc8b30eb102a62e08466810f025404b81b8809b0b64026407b92c61ff4164404d858a0ab40264067800e01864b185c501f901163428130807b320439382a709ed001e01e8959111618542a580c5000e06544aa819b047a01141868463124e21b427e828b03a61b9a022c23d000e255401e895912ae184427e80a50ced00f6003895500721fec02289b3033a066c11e814504c60d740338045047a0d740038263028a066c0ce87fb032a255401c892704c20c64081830f0ab61abc14c87250002227c01e815f02aa054c06382d9043a13640f480610a0219b417040678aea098418c810312ae0c3c13f82990e4a173400087ed05de0bcc44f8343010e019c000866b0612109c16840678efe0b6410e80ad00f6057c20f8377084a019c2f9852503b2244c426884f048a19a203dc64f0d26136403d82b30555021e3fd836302b2096c11b831d053219b442a86c0807b16441bb803c809f1f042ec40458ff6008c2be8007032a2b8c1768955007232540ce819b03262fe45dc80a701a6343406d8421084e27742158b7f170e1d6c2f284950ec2013c06d80d3000e066c0ce88ad12aa00e402280b70dae02a4055823d0206021c0778252809f3204444823d0d360c7c36381fd09aa08d408183bd061e0c6414c804f0336255411e82350632067408182990d36064c0ca85cd0a7e155c2a1819f01be0cf2027ccd107d21e040528af7017e322464e875719b233cc14d84c50c9a0adc38b85571b3a1c64383838d0712352c02784570f2218f45b584d102fe05741e381ed1a9e35946b9815105ce35bc6af8d5b091a08cc06440ef8d361c3c33e40df88de124206dc0d3000e066c0ce895512ae029411e83e881a7249c22640c188f211840c540bf97f22b8c1768b870eb625542e583d1035e15a408683928173247c17f40b783360a143c440a9852e0c6412b84dc814319346ce83de807b1894139403586ae0c1c149402d8fda16f2003c23d12aa00e401a800701820284210803d12aa255c01687e101bd00b611a802c800f00d4054803912aa03bc11a82d7006a001c01689570516255416c805b02ca19ec33588f7084e0c2437584e505a207942a181f7017e2264181831709c611ec05b8311006e12a400a869f0a26116c2e4890710661c7205bc6830ef102a60698958814302e4060866b11ee02a42d280a106220c4c2d380ab05ba18e439c40a18b02222428c82e10daa10fc2a180a0815319ac3dd80b6805b25543b880a500de036c08d83e8800f00b44ac825f0b4a0d3c1ae80390efe0a2c16c8143045a02b4054827f0596255c0a780370fda1c941c187190ff6173448988690712001a077c0350f7619ac47b871f0a661d1a06fc6990aad02de06080b911121a9437040a1816e0bac27a82e312ad013e30a889d0a9604ea01ec40b12b100d616b8955014200f401a89550516028401e804f06b622b416c82d70cf61a0c34380df05ae00f44aa828b0142013c341859708420d7416c828b00b619ec456869b0ff6173419885250aae212c389855f109e02b40d1863107b6244c22640df92ae0294101871304f6162419181770d2607ec0778350806b256430a889d0a961164201854b113a1854145804f115a0b6433d805b0d0600d433d82d90516016c2a5889d0c2a089c06f403592ae0294037871307d21a7c0f284f30e0e00d43fe83e10dbd00d62cb80350a32198435f40ef87320e1a027c31106260cac254403d8142255401c80ef12b2185444e854b056a013c052806f007a0fa2027c95701de02844aa82d9051604541888313066a013a08ac9590a961854201889d08b20b64145805b0cf6152c44e86150b3e037e2cb86830516071c28c86610d7e10b437384e508fa037c3bb40ef8072255411a80a105160b5c33d80ef028a120c01c80a105ae10ac210895505b20a2c08a831106260cd40274115828a057c0bc8175003a15f457182ed16fe2e1c3ad895505b20a2c02d867b17f2343418f8cd10d060a4c640869b0ff622b409682490b9a16c44258791026e01ac0ee884f02d211ec101877915ee068c08980ad06be153464a85571a96045411783db16d6244c10240ef92ae0294362806f01b60fa44568683007a163c34340db92aa029416c8313006e005406d81e08143249c22640358d06071c2cb81230d0d001e34189570072028401a816d02be001c35c88410b2210941bb83e3078a19e40ec80ef08f611843c7847e829f00dc12f835d05161fec033814f028a08ac050815e829f256430a854b08c6194c07083f681430d0c0a786930c9e02841cc827881930cfc0a2835702be07fc26c815302aa0322170c0c10c8d0b5e1cf82d705c20c1c456879685c30e7c38b837a85af204c401837a818f23dc335852d0f761c7c063853309cd06a64ac86150a961454118414384be050a09dc65d035204ea149c145067508d613384dc84632564445854b0b1a1b8a0a0c24d028106d604f81b507ce08f20dac09f0526089c24c8957094e02b400182350d3622b40da830708ba03dc1eb84fd04610a4e0018617082502be250859a813f02bc04f849f0946222421f867e813f000c30b823d05ae027c4b18383015d040e01b84d509b902fe40084ec813f000c0578617087e027c21386bf0825027e17080af03ce10fc01c80030c2e)) (q (ReplayFast.packedGroup 6 0x256430e808e80a32eec5b4805112ba072c2b7411581da0d8207ec2f5029d03c605380f081f70b3c16640ef88f6073205bcae10d622552010c00712bd005e6ad80ee800f03f44b1895b000e1e7c1da80b6800f03f44b1895d0326111c010831f15c20bb45dd80a7029a17940788c8104d6325425a895d178619bc36383bd179e2f5c07e801707b22df44aa80fb16d60aec4ac895b0a6a04ac57c800702462fe4260811502ba336c0b081e71a1905866ad802307b21ca46728ced03f20adc26785ed057e35cc06c8d6f1abe352c6a740b78d3602da095c95d03962fe42b74021802e25540f3801712aa008411e80fd12c61172010c9570932256c4ab863512ae256c45d802112b610ac03687eb06da082c180820081fb257c38d895a81f719ac44e81d6802f08f40b1895f12ba255400b895b12ae18d424c896309ae058433d84e303260ed43ca8621038d005e4ae816312c6064c0b18017076a258a00bc0fb02c6258c00b845d12ba0e444ad828b0cf61f8432f88bb071e0df4484881304da1c442aa86410ad6121a07dc16312c625740c9816312c625741da8446802f25540b1896312be0a2c4ad842912ba0e4400b87c30d321f840c083b507fa18b445987191212204c0b2401799a22b841768bbb014e05342f28bf90ec203f424a811707da339407f895502c6258c145895b12ba0e445e18b7d1a1a0ed401185350cf62be40e581930c5a037438c87951a96356c1368653102606840518bcf0aa602c41338371099e2f5c0ab83930ade03ec003864d19b21aac67683371ae6005c09541658cf60594420412b825603620b2c6df0aaa19020b1c95b0e36257a0b0c47b0a0a140a08ac95d03962f3c5dd8ae112aa0ee40d6857107620e2c04e837081f7159c07d841919da15e408a41078046041a0acc255048d047648f811c82af19ec45d8423099609f434f840e829b0bb433241438496179209eccd90c9a33b407d413392c61ccc48e880d0881036617380d882571d2c1fa82ae822b078c08a40d981be0362077c6ab004603ba091c31f094903be26780ee824322cc32a40d981b609ba015c0d90b6600aa08dc4a70a21028625f856701460282077c0ef1ae609bc1d580da822f325418f84b4822b32040ac41078c7a1342080ccf31a0d03fe67884c281f733c468340f1874a125a005c00b092d03be6ce83cc81bf367409940db9b3a0de2066c3a707ca0b7a063c1c302ad02ae24d84de8153204c2db409380261b6200ac01512bd023635e895e8117128c104407f8152257a03ec07f12a901d61ac895680e3184c4af405180a20a0a033c34303e5014615283a2809f03344ac4047915a16e2016c7e9123218dc225401999f233ec20c8799003100ae10d875a800b001411e4015923e1142003cc8101dd001600283b500c10016030802d000a204c003866b11ee222441385430056255c1848311062602ac00a830502c900563bf808d018d001e030802b12ae00b41838115025d0016030806706ba097c16c802d102600ac4ab800706220c4c14583a1015606c4166809304320bbc1798047028a098406d8037061e058c03881e10116106c0b0842f041e05c402881cf000a1b4c444845701d6144c00a40478056255c16c806704be0a2c049802d06220c4c05581b10742001c40989590c2a152c0278295113a13bc12086bf00ea053402b8473008e115203ac95912ae01d431d891b09fd01d64ac854b0c2a0c444098957006e0c3c03a81e102ae022c083884d109e091420d406780ce001c0304067805604bc4ab402d805a247c21e402d8cf600ac4b1828b11121fec2cb8457000e00b42e085c307fe1b0c4ab87eb115a1c1419e847b01bd00b601589630516019c016888904c201f43fd86430b2e115c38c8391000e255c2e687fb0d36255c3f588ad0e0a1c2c3868709067a11ec20d810107ba18640ea824511fe0da206fc0f10ef1024e25782c280fb258c06f811680cf00ac4b18007025e255a026c7eb077d00b60158957005a2564335830911ee18542a58403113a0464413402d85b2256430a854b080622740158957005a0b644ac86150a96100c44e859705161464336866100fa1afc091402d92c60ae403d88e50ffa086409081e506920dbc379873d009a197422a8067018a046c41d88350d76024c23d80ff005a0f2a01dc7eb0e0100ae015811500c20b64145814302d2016c33d88ad0df100ae030813d005600ec0a283e706ae0b64052828b060e050c02d80fb05b20a2c02d80a50e36180401c8339043219da07dc221022e05b427e823303ea185c07d806704fa04aa0b6c28b01b60c1c01d8145040602941108719053e13f41c482890b3a05cc493852b082e12cc2588508827b01844ac854b0c2a0f9c16c828b060e18b40a185970a2a0bf402d869b113a04f2015c145040600aa0b4c69f0d321c4a0b2c5a504be160418887ac800f06d400340df860e1fec1ae823704ba1f1433680de82b332242648cd8827b147c17d80c5027a019c1ba4157855220b20a8c79f076a0d2a0a7c24d04ed01a64aa85a300d2149a09dc39d041904c625c84b703dd048e3fd81a88237031431f408f92aa129c0474115813e019a086c6710e0e08fa081c3130db503f66408c95063e1e0a077cc890991037e42a85e2809f245402740db868607ea069c3c50bc501162bf868d0089) (ReplayFast.packedGroup 6 0xc400f80330cf6256c04f803d06f6011c4aa800712be185c00f8031047a10f41db828b0642256c04f803d0d06071c14c80330cf6099402080c908d617dc2788111022603b40c88779023e1fb408184d5080a022407a4047915a0efc27587e90d9a244c43680a70d9d010634f833d115a15ca01ec955000e10f41db895f047a0a2c1908031006600f41898311080a256c04f867b081e21a41df403d866a08f2019c95512ae14d44ad809f025d007e11e843d076e2554003828b064200c433d895f0c2e17fc24f84a309ca007c1bb88b30b7e013c2358033087a257c1db8955000e127c25184e506ee174433085bf0bfa17fc056867b0c2e0cd420783cf0876147438489131232219419b832709d204c40f785e3016a10441e2815b0b5a0be2019c29906f6071c24984450d9e13a405d401f92aa001c11e80ad0516257c253849912ae16ac21e801f00620edc19080470c2e256c05e809f006610f44af895b12aa12644ab8007047a0edc1458321013e129c01e8335047900f60dd886909d500ce14c871906f6071c1c6839d0c9e00f44aa849912ae17fc05686170d3e01043eb813f097600cc27580b5068e07240c740418d3e25540c0852512aa185c2358515016a152c0c284110652033a01ec1bb115a13aa018c23d087a0edc4aa828b12be097c34a803d05ea1b34065800712be08f421e83b712aa0a2c190805906ee011412f803d05ea1b3434a861710260c4c18886fb0f2610143d887ab0f5e0a5402080b903ba0684484838f054211d401b814903be0154239803103b1032e0e3843d076e001c14c895f011e026404e8524811f255430b891312322194438886d014e023c2f180410802198430186bf08d60f742fb40c381920c92018c411006102e62fb81130229016601e895f12aa001c145843d076e08f412f86950642011c30b895b042602f4101835d0276016433d80b90c1622240b3813701860c44341886d10d22102061c95505ea1b3437d87930f620ac4347808e807b257c4aa8007051610f41db823d04be1a541908957019200f431a84d703ba030c003843d1026219432140c38532149201ec9570192255414583b704be1a5430b895b0196097c4aa861712b60edc444895701920a2c34a88130c8600f407581dd03a2030c13a878b010211943ec87d70f9a0282065c299124e244c48c886d0a4a141c3c580c30fb21f340408465014102e6444886d0c85029e325895481432224321809f062a02840798631078a178c06386610ab9028638988ad0a1d023e266853103b9021e043841880ef2034096407592aa1c1c19e80eb0ba901ce204812280cf01fc08d4053917619ec388855310261a0c136404f917619ec265837708520e540ee804f021a1ffc27287670ebe1afc2f4852e809f22ec33d84cb072a138c0ee861f0eca0432026c66b11ee25543e8847111121fec21f86430a32043c2a180e5081210040c18524808301044aa404787120e641c74041881214c428b8040808b0f544ac403d81ee027c079403192aa11941f7401f8ba62562003c007076e0ed4444869b0ff621d200cc77d0201005e67280fe800f001c1cf895f12ba111c14583bb111202e2003c01912be005c003895d12aa19ec456823d0ff61e543b78249025a007c13481c7073a0e641968031047a071c19a88ad0cc614842c784eb007900c601889570b36013401c82c6803f22b43fd891f0d95005e0228c8115c20bb45dd80f112ba029c236826b03962f3c4af801912aa1e54672804f0afa2fe43b081fd008e007c5eb856f19120b6c25e801712ba00640278047008a0a2c1348399073a1e541c8895f12aa097c0a2835d00ce014c0398927087901ce116864f02be015c329807700e606ca00bcd7b00a62dfc05b83b9021634346a5801680e707040df816e80a7255c24c87fb115e175c1c0863501e6135c2c781dd0d0e1bd429140478032013c022895f008e0bd44ae826907320e743ca81c704be00f433d86630061011e0298047124e22b41214053915a143a027c95d008a1e543fd895f12aa256c33188af0bae0e042878521008f257417a803d047901164af891f0ff622b4365403d838e19cc1fc4031828a0c441898067051603740d38405040600dc07d80530c9e0d4c018401f92aa255c2868af715c22f0c01580748037255c3f285228033256400c83b5113a1fec023401982562574223812b12aa2564206895d12be09442a081c7003202b42f481ef079e0cd411e4019847a25544af808f051604ac4ae81c7007a2fe43e687d70fb20cd46a5871315c20bb45dd80a716d20a942f28761190225644aa82510a82007c668858715ee006c3198c8912ae1434078826b03fa0fb40478d0d0c3a013c0e280231ab617346728019097e159c051864d099e1aac6b980d900a2353c2f68ced008a336201ec12b12ba257c4ac895504a2150413489090c3a013c0e2889d081a121424486a70196138c0ee81a500e6199c0c486a90d860ea41e080d50355005e0118d5b19020a9c0c3803d01fe028405183d9002e334409e412b92b2167c4af40519ab6008c10a404592ba072c5e78bbb15c22bdc1d8868b030d006e570805100362eec5708b69054a2f0c4ac895d0d6e04ac04e804482572eec5708b69054a2f0c4ac895d12aa014437786b68247141c21083b281f70bc407d408f92aa))) (q (q (ReplayFast.packedGroup 6 0x256c4aa84a712b20024033823d000e039c046807f0b86000c32b808b07f6000401f8957042601a201fc3650cae25544ac84a70c2e00242bb85cd0c621f1c3dc8231008e0a8c47681b712dd00264af82c10012249c01f82c100ce08f4003895508ba189c02787ed01c6256c0018054809f08f4003895501ee117431387ed009d01364aa89570c6a006a025c95512ae12642f0403f92be08f44368865000e0b04033895501ee249c22e8957007e113c31a83e709ae175c32181dc807f08f4493895500ce001c22e8957049e0b0431382d50516056407b8919122621b44328071068a256c24682e9009a1fb44aa895b013e04944ab8007007e025c04c80c30f9a1b44069403f800e08f41a28067049e138c2f1866d0c8607740f58549018e20b402580f9006e017c01f825880e308f4432895512b2188c2a5812680d30a2c378406792be258c4aa8067002a255a02ac95501360152033c9630b8a255430b8905000e2034099891f0c8a0e6c07e4065876a157c27e83d6807b257c002866312b500ee01d857b007a036c13782c103e101864af8377124e17d403c809109620fea02ec05109ca122a02cc5f108ba165202bc80501c100662b380870031009631480248017092c00540418dca09c200cc56700320f640204055812a0eba024c95512ae12644ab836d009101463f0865e809f255c28280ee808f152c33a404199a21d3a012c8f3004900f66b7803c801b0034049403d9aea0b9a01dcd7301bd00ce1de84be80571d541b540298502336a012c9110049009e15e8116804b1f1c4438452803f257c493828b08ce183418385ba802f220400b401d92b218744ab8499111600741bf85470b6a087a00ec959080e042200bc8a508d10026003814112a9001e0038017076a08f2003c95f002e1e7c0048955003e185c4b18007085200a435983e1093e0d02003c95f003e001c0ca8955003a002200bc23d000e005c0c9800912aa007c4af8025117619ec04d80970aa602a4214854910a60a2c01582990e22179c272402592b62554003801f12be002400b819d0326185c0ca803d12b607140a288ad0d3619ec04d8097004a0cb401b80a9004e0b4a012c61711120a2c14c85e70b32046425185dc803b256c4b1818d120a185c34d819f123e071403b85290ac600741d68314802f257c030801e801308f44aa801f008a1a6c00f895f0012255400b8025076a0a2c0038377033a064c29a89571176185c0ca803b009e11ac05a81110bee02b42f4800109fa0c3c0a48033079e00e424e8184807700940208009060e00ea020c22712bd00964aa895f0012009400f4031823a258a012c42900610026004895512be1b7400f4009847a256c4aa895f0082258c14583b5000e002400f809f004a255c0c984fd115a1a6c019c0170cf6255400f895f0c2e001c0ca83bf0ae613ac3f0833d03760342012c017025d00264aa895f12b6051400f87fb1112190c0048039000602ba004c69b0066255c4ad814506ae04d4303804112c60ed400f828b000e0c1c14c819309fa00940044041844e257a019c0170cf6255400f895f0c2e1264019403b92aa257c14580070d12255c00f8429007622cc4d981930d36185c0ca84fd076a1c4c1c287d901f2222406b80470a2a11ac24f8543016a01942f484e90c0900964aa801f12be185c0038195094e0094111403d841e080c2e383728077249c033402b8ff60c1c14c865c805314ec0ed4017802e19ac00f88f70056257c04189550c2e11c43e88007032a00a40c9813901660b92015c01712c61c8c00f895f12aa185c0038195069a08a4396401d8406171c0b54017847a257c00b89550dba007a00bc955003e257c01d800705160ed412f80f7002e0bd4366801d032a119a00ec3f900ba02c401b8046802f255400f895f0c2e001c0ca803b076a03dc209820f0bba097c1458bf919a2320457082ed12ae2bdc28680c900e218d431d8bcf12b62dfc0828193136606740cd857d028a00ac00180b702862ee41e882870252352c11d83150d3a322431981fd003a01a41f68017007a3434051804112b60514183814b026a16a42958299042208dc1aa815502a602fa020cd5b099e01044728299006e015c11c81bd17c606b43938cd9003219343558d7301b201446a785ed19ca33b2023c955003e257c30b8007032a17741da828b07e2105c0c9887110ca14c438c80f90b3200942734041803e222432180070326255430b819508ae146c061808108ca1f643eb87cd014100f64af807f124e02aa01dc01f00c2257a00fc00712ba064c00f895e806701d401d403186ee0ae2003c00712be007e4b1891f0879001e003828b003e257c21e83b70062001c145801f0a9210f4409823d060e214c32e8659121204b2018c09b012e247c1be80f90a4900964aa8095013a1bb200fc43d12be247c003828b047a10f41db8031003e00f40128031047a10f41db8955000e0a2c190803d12be007c019867b10260c4c188840502ae0cd420783cf008202742fb811301da1de448487950cb2023a012c29906f6071c3418871087a0edc19088b312be2554214867b000e185c02784cb013a11ac2fb811301da1b243bc877b0b861fa419786cf12260092020c42906ee013c0ee86970b7e068408686bf08ca1d8c3b48436807b001c21e83b712be08f44aa828b0642) (ReplayFast.packedGroup 5 0xfa200ac03d000100264af89270899000e1da8002800f356c011822700750016000800512bd000e001822712bd000e1458001047a000c183895d073e085a001c007047a257c004895b0006012c22e895f0012198c4ad40038002000c3fe895f0012256c48285d7004210d4331804e800700244af895b00020084000895d032608f400381c700060c4418980690095000e000895d032608f400380030f2a071c029881306220c4c21a8069009a013a004c00912be247c2264009802a257c003823d0012117200ac00112be25741c8828b000e0b5411e825507fa1c6419683371212255c3fd800312aa18ac1f5812d115a1dbc09b859b0a42083c035816f007200741bf817d00e50026493844c800708f40038955015a129c0ac400192be000c4b18905000202b4004823d000e01ec0a88290800700040568009047a001c1da81588003257c00089630b8a255430b800305821202001c009000e0b5400089630b8a08f412a80030e260a3c01840038002258c4aa801512ad000611e80090002001c22e8049047a001c004825505160ed416a862b08ba255430b8017060e1fec1f380350006256402a854b1116031414c84e31059005e000823d000e002412a828b076a0b54315845d12ae19ec4aa809f115a1be44aa8617000208f403688710d5a1ef2004c9550012129c4af4009826600241da823c8013255400484c712c50026004800112aa257c02880170122249c35a40178012006c4af83770002017402884e50c82255430b87e10cf6249c3ea801f004a0f4c14e80170f722074317858b02f6186a00dc0010c1100260048132800725544af86170006104a004c00912b6257c000823d000e25541038035013d00264ac806112b2256c4af800112aa081c4938003011900064af801b047a019c0008009000e0a2c02c401b80ce001c11e800108ba255c1da86270fda255407b895b0012006c01a809f024a0c543fd88890c8617344aa80630d46198434085e310a600fa01dc6ab007500fe427854f0185006e36e89548003198c033823d076a00fc4ad801b000208f4003834500ce093c1158311062601a2000c955094e00fc023895900020ddc2fa400180ce08f41da895912b62554004803f003608f404680030426000200dc09d012a026c4aa84a70036000c4aa89570fca0dfa023c7350181000601f8955094e00240338007008e1e843d1805501160002023c955007e11ac25386170012019c003850b00fa255c000c3f3000201a201fc66300ce08f41da823d007e256c4aa800700ce093c1a2848d013e255403f84670b86195c4aa84f90b5d00fe033823d076a00fc0308958807f)) (q (ReplayFast.packedGroup 4 0xba000c00512b6257c00e823d000a256c005800512b622ec00a828b00020ed400782d9000e257c0528771002e05a427580110fda004c1898147033619ec0298683005a11342ab87fb1226048414c826d0c3e063c38481370b16160c1e284770c1e03a437e400b8a6a255a003c959000e00944ac823d0002005401f828b001e002c01b83350019002e145800105b2256401f854b12be00144ad8615000e08f41858085003e0a641c8805b024200e43a44007847a00f400a8d0d0002256401f804712ae3394002895b12be021464a80ad051617c46408b6916fa00ec5fc8043044a19242af833504ca003c0118bb90082161422f802b0ec21b1c18f87150032193400580270d3e14dc20c8033056e168457c8d4b008a2b8c0bf815d005233b42f681070022001a023c95f000a256c25684ab13da10ac3f58544807f00144ad83b5019900f64af8005003a256a01dc2bb083a1e1201cc54b00ad0086002895d03260084004800512ba006e1da8003001a0ed4001828b0722003c00d4021800a257427d83b5066a008201ac003014a005c009c01305160e441da8197003500c629e8002804b0a344b14003800608f2008c01100c9008e0088198804300440e3401f80221c6200ec71b12c5006e3298011844e257a007c00f0022099c254401780de) (q (ReplayFast.packedGroup 1 0x257401a400585160ed4001895f12ae00144ab802112b6064c2ed801a800b2574002800112b61dfc12f842b0c6a02b413f87ed085e11f41bb88bb0b7e) (ReplayFast.packedGroup 0 0x10f44af85f9047a00241da828b0006003c00280310002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a00080a000004004000000000000000010086000000480000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a00080a000004004000000000000000010086000000480000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a00080a000004004000000000000000010086000000480000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [55, 58, 85, 86, 91, 100, 170, 182, 205, 207, 215, 229, 231, 235] 0x8a00080a000004004000000000000000010086000000480000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
