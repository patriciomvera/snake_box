import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe619c31843) (leaf 0x13666527e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xcbd9031e)) (leaf 0x1b62ec4d81b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19222424809)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1025fd260)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe65c5388)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x17e2ec5b8b3)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11862926c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239c718c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12589a)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xde19c27847)) (.fork (leaf 0x1021e43a859) (leaf 0x15687c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10d613424)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023e47a8b9)) (.fork (leaf 0xde19c2782f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf4de2258)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbcd722e2)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13b846)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 29 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x123816)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x7e0dc17827)) (.fork (leaf 0xea1942a835) (leaf 0x1528f4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1328b4)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da1b43584d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x109147) (leaf 0xed5d3254)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11a804)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x139842)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d21e434865) (leaf 0x146685508))) (.fork (.fork (leaf 0x10a13f) (leaf 0xe05b9370)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3345688d)) (.fork (leaf 0x1021fc3d877) (leaf 0x63e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13583a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x73066)) (.fork (leaf 0x1e61dc39853) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfbdf03de)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xc4581300)) (leaf 0x10d197)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12f65727a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 10 1 0 (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1a432825) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x122814)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x13e25c0f817)) (.fork (leaf 0xea1cc32835) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x131832)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xe21b43582d) (leaf 0x14785e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe95cb252)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8d3)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11c63126e)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xe21a433829) (leaf 0x143856))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xdd5b324a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd219c32863)) (.fork (leaf 0xfe1ec3986b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x110619268)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf8dea25a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xc0d7a2f2)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13c8c8)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 27 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x124818)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x720dc1a833)) (.fork (leaf 0xee1cc33837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10ae0e264)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xe21bc3384f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf0dda256)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb7d68236)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a8c4)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023c4778e9)) (.fork (leaf 0xf61b43584b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe3dc024e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x17e2dc578a7)) (leaf 0x20220430841)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11562326a)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e61cc31833) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xff5f725e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc7d8830e)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13365f4bc)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 2 2 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 64 [48, 32, 128] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b634c4d85b)) (.fork (leaf 0xd219431845) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xcdd94242)) (leaf 0x340380600a113c2704c020))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0xfa1d439865) (leaf 0x150870))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1035ff260)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e634c59873)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe7dc8250)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a8d3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11a62d26e)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce38c638a7)) (.fork (leaf 0xd219c32849) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdc5b124a)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15787e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10e615428)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021c436869) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12d8aa)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x11d88a)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12964b276)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(low h 80 [79, 78, 76, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 34 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee1a433847) (leaf 0x141852))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd55a3246)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xda1ac1682b)) (.fork (leaf 0xf21dc39837) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xda1942682d) (leaf 0x149862))) (.fork (.fork (leaf 0xb212423809) (leaf 0xeedd63aa)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb5d64234)) (leaf 0x11318f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12263d272)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23bc738af)) (.fork (leaf 0x107169) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe2dbe24e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c5b897)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xea15422815) (leaf 0x11462126a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x610a212422843084)) (.fork (leaf 0xf61cc29833) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12f82e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc658523e)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13165b27a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 28 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xd1d9c244)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7a0d416825)) (.fork (leaf 0xf21d432835) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x105e04406)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da1b435865) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xeb5cf252)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb1d5c2b6)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11e635270)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21a432829) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c440871)) (.fork (leaf 0x10317b) (leaf 0x2b9))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11161b268)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x5602c)) (.fork (leaf 0x1e61d439853) (leaf 0x14c868))) (.fork (.fork (leaf 0xba14426845) (leaf 0xfadee25c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xc2d7e23c)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12d653278)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 9 5 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 35 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd8daa248)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x20230440841)) (.fork (leaf 0x1021e43b875) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x10c611266)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de1bc35867) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12c828)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb9d6c236)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x125e44274)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xf61bc3582b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x128820)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x17e2ec578ab)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x116e2626c)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x18620c21803)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1005f93f0)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc9d8c240)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1346614c0)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 26 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 29 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6585b)) (.fork (leaf 0xe61ac31843) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x121892)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xba1340e80d)) (.fork (leaf 0xf21d439855) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x102dfe260)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e638c69873)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14685c))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe75c7250)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee39c6b8c7)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13783e)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de39c71867)) (.fork (leaf 0xe21a433865) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdbdb024a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xda1ac2684b)) (.fork (leaf 0x1021e434839) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10de14426)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x110a1f)) (.fork (leaf 0x1021c437869) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf5de4258)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xbdd742e6)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x128649276)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 26 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1a433827) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xd45a1246)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea1d432835) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10960b264)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3545a875)) (.fork (leaf 0xe21b43282d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee5d5254)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb4d62234)) (leaf 0x31c3384f09011e2284300e)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12163b272)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d21a432829) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x12789e)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3545a895)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x113e2026a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x79072)) (.fork (leaf 0xf61cc31853) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfcdf225c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11f80e)) (leaf 0x114197)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13065927a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 1 3 (by decide))⟩,(low h 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xda19422825) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd0d9a244)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13e26c0f81b)) (.fork (leaf 0xea1cc2a835) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x105603262)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xda1ac3284d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xea5cd252)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xb0d5a2b2)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1388c0)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21a433829) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12689c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xea1cc32863)) (.fork (leaf 0xf61cc3585b) (leaf 0x2b5))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x110e1a268)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x7)) (.fork (leaf 0xf61d439853) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12e82c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x11e80c)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12c651278)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 0 2 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 27 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 35 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x116a2b)) (.fork (leaf 0x1ce19c23827) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd7da8248)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xee1cc1b833)) (.fork (leaf 0xfe1dc33837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x133836)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xde1ac3384f) (leaf 0x14a864))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf1ddc256)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb8d6a236)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x125643274)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf61bc35863) (leaf 0x14585a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xe45c124e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1622bc568ab)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13683c)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x12620c09803)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xffdf825e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x120810)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x133e604be)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 4 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xca18c22825) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xced96242)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xba1540e815)) (.fork (leaf 0xfa1d439835) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x103e00260)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xe21b435865) (leaf 0x15069928c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x129822)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a8d3)) (leaf 0x19623445883)) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x11b62f26e)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1d21a433865) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdcdb224a)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf61cc2d853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x109153) (leaf 0x1348b8)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1021c434851) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf7de825a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbfd782ee)) (leaf 0x115195)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a64d276)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1a433827) (leaf 0x13d673282))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xd5da4346)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1622b41882d)) (.fork (leaf 0xfe1dc39867) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10a60d264)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xe21bc35867) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12b8a6)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb6d66234)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12363f272)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de39c5786f)) (.fork (leaf 0xde1b43582b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe35bf24e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c4f89b)) (leaf 0x2022043c841)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x114e2226a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61ec39833) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xfedf625e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc758723e)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xce19431823) (leaf 0x132e5e27c)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 14 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 64 [60, 32, 128] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd259d338)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15a29416825)) (.fork (leaf 0xfa1d432835) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x106e06262)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1b43582d) (leaf 0x148860))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12a8a4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb2d5e2ba)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11f637270)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23a473869)) (.fork (leaf 0xf21a432849) (leaf 0x145e84506))) (.fork (.fork (leaf 0x10413f) (leaf 0xdfdb824c)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023f44087d)) (.fork (leaf 0x1021f43d83d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x111e1c268)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x6a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xfb5ef3dc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xc357f2fc)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13d84a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1428d4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd9dac248)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xda19426845)) (.fork (leaf 0x1021e43b859) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10ce12422)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c5b877)) (.fork (leaf 0xde1ac2782f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf3de0258)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0xbbd702de)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x126e46274)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf61ac2582b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xe5dc4250)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x17a2ec5a8b3)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11762744c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1308b0)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xcad8e240)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x134e624c2)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(prev h 3 3 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 33 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 29 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6589b)) (.fork (leaf 0xe619c31823) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x121812)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7a0b40e80d)) (.fork (leaf 0xf21d439865) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1025fd3f8)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14d693524))) (.fork (.fork (leaf 0xca13422843) (leaf 0xe6dc6250)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba354668c5)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x118e2a26c)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xdb5af24a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xa213c2684b)) (.fork (leaf 0x1021e434859) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10de14266)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x10ea1b)) (.fork (leaf 0x108a0f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf55e3258)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbd5732e4)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x13b8c6)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(conC h 6 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x123896)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xde19c17827)) (.fork (leaf 0x1ea1d432855) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x108e0a264)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xe21b43284d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10c147) (leaf 0xeddd4254)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb4561234)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1398c2)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x1d21a432849) (leaf 0x144858))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe0dba24c)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x17e2bc4f88f)) (leaf 0x1021fc3d85f)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x11361f26a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x7506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xfc5f13e0)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xc4d82302)) (leaf 0x110197)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12fe5827a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 63 [64, 61, 47] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xd219422825) (leaf 0x140850))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x122894)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea1d439865) (leaf 0x151872))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1318b2)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1b435865) (leaf 0x1478de))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe9dcc252)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc738e3)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x138840)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21a433849) (leaf 0x144e82286))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdd5b3364)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda1ac32863)) (.fork (leaf 0xfe1ec3585b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x110619430)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x85)) (.fork (leaf 0xee1d439853) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf95eb25a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xc157b2f4)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12be50278)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 20 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x124898)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10ae0e41a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1bc35867) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf15db256)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb8569236)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x124e42274)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023c4768b1)) (.fork (leaf 0xf61b43582b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xe3dc037e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1de39c578a7)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x115623444)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x1e61cc29833) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xff5f73ec)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xc8589310)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xd619431823) (leaf 0x133e6027c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea19431845) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xce595242)) (leaf 0x1101a1))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x7a0d40e815)) (.fork (leaf 0xfa1d439855) (leaf 0x1508f0))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1035ff3fc)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe7dc838e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a8d3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11ae2e26e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce38c63867)) (.fork (leaf 0xd219c32829) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdc5b1360)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xea1cc2a853)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x134838)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021c436851) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf75e725a)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xbf57723a)) (leaf 0x10e195)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x129e4c276)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 9 1 0 (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ce1a433847) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd5da4246)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xde1ac1782b)) (.fork (leaf 0xf21dc33837) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x109e0c416)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1b42682d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12b826)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xb6565234)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122e3e272)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf61bc3686b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe2dbe37a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x17e2ec4f89b)) (leaf 0x2022043c861)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x114621440)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61ec39853) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xfe5f525e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc6d8623e)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13e8cc)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 64 [60, 48, 128] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd1d9c336)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xda19416825)) (.fork (leaf 0xf21d42a835) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x106605262)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1b43584d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12a824)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xb255d2b8)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11ee36270)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1d21c434865) (leaf 0x145e84286))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xdf5b736c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e440879)) (.fork (leaf 0x104a07) (leaf 0x2bb))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11161b434)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5b036)) (.fork (leaf 0xf61dc39853) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfb5ef25c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xc357f23c)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12de54278)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 24 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 35 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x142854))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd95ab248)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xba15426845)) (.fork (leaf 0x1021e43b869) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10ce12266)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfe1bc3584f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12c8a8)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba56d236)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x126645274)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf61ac3182b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1288a0)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1722dc5a8b3)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11762726c)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x12222408809)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x130830)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xca58d240)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x134e6227c)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 26 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 29 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe61ac31823) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xcd593242)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xf21d439835) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x102dfe3fa)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e638c59873)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1468dc))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xe75c738c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c668cb)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1378be)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21a433865) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xdbdb035e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xde1ac2784b)) (.fork (leaf 0x1021e42c839) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10e615266)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1021c437851) (leaf 0x14b866))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12d82a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11d80a)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x128e4a276)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 26 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd4da2246)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x620bc1682b)) (.fork (leaf 0xf21dc39867) (leaf 0x153876))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10960b414)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfa1b43282d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee5d53a8)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb5563234)) (leaf 0x10d18f)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121e3c272)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xe25bd24e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c4f897)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x113e2043e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2102202402803004)) (.fork (leaf 0x1e61ec39863) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda17426845) (leaf 0xfcdf23e2)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11f88e)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x130e5a27a)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 14 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd159b244)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14227c1081f)) (.fork (leaf 0xf21d432855) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x105e04262)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f23d4798d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xeadce252)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xb155b2b4)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11de34270)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xe21a432849) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdedb624c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf61cc35863)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x2b7))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x110e1a432)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x87)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12e8ac)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x11e88c)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12ce52278)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 27 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 35 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023846f8d9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd85a9248)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15587a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1338b6)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xde1ac3382f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf25dd256)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb956b236)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x125643484)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61bc3584b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe45c1380)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x17a2ec568ab)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1368bc)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x14620c11803)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xffdf83ee)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x120890)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13466127c)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1a432845) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xcf597242)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x7e0dc0f817)) (.fork (leaf 0xea1cc32855) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x103e003fe)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xe21b43584d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1298a2)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6b8d3)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x108159) (leaf 0x11be3026e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21a433849) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xdcdb2362)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x20238440861)) (.fork (leaf 0xfa1ec3585b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb215429845) (leaf 0x10fe18268)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021c434831) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf85e925a)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc05792f0)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13c848)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 27 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x13de74282))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xd65a5348)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1622bc1882f)) (.fork (leaf 0xfe1dc39837) (leaf 0x154878))) (.fork (.fork (leaf 0xe214427811) (leaf 0x10a60d418)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf05d9256)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x11b806)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13a844)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x114a27)) (.fork (leaf 0xda1ac3182b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe35bf37c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x17a2d4568a5)) (leaf 0x20220438841)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114e22442)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e61cc31853) (leaf 0x168eca592))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfedf63ea)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc758730c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13365f27c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 64 [56, 32, 128] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd2d9e33a)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xea1941a825)) (.fork (leaf 0xfa1d42a835) (leaf 0x152874))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x107607262)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xda1ac2682d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xecdd2254)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb355f2bc)) (leaf 0x15e2444788b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11fe38270)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23a473869)) (.fork (leaf 0xf21a432829) (leaf 0x146685286))) (.fork (.fork (leaf 0x10813f) (leaf 0xe05b924c)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023fc4087f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x111e1c436)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x72064)) (.fork (leaf 0x1e61dc39863) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xfbdf025c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xc3d802fe)) (leaf 0x32c2d84f09812e24843016)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13d8ca)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 71 [72, 69, 87] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 21 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 5 5 (by decide))⟩,(low h 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x12581a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xea1942a845)) (.fork (leaf 0x1021e43a869) (leaf 0x185703604))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10d613266)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf45e1258)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0xbc5712e0)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x126e4648a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xca12422843) (leaf 0xe65c5250)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc5a8b3)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x117e2826c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x15222414809)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x101dfc260)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xcb58f240)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13f8ce)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 33 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 23 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc618d83211d493cbe6a88d609d973b2c5d64f2d9d962eaa795cecb17513ca67658ba69e4f3b2c5d24ee59dca2b12792cee515853c8e7728ac09e433b9455f4f1f9dca2af2766cecd156d3c767668ab49e373b345594f199d9a2ac278bcecd155d3b467688a989e2b3b4454b4f139da22a52788ced115253c3e7688a909e1b3b4c51d4f0b9da628e2784ced3146d3c1e7698a349e0b3b7c50c4ed99db22822781ced9140d3b6e76d89fa9d9f3b6c4fc4e4593d6391476789dc9e0339144ec4eff91a61d3a77ec8d30c313bee46b85de9df3234c2e44ef791ae169277ac8d5053d3bce46a80949de30a4446f4eef857a1222776c4b5097e2384775c6230cd53ba633786170cb13b9e75585c10f2a16f2723cbc10eba2f0a765cba11d5e2e8a6c3c0f31b0e03e2762c07d00e93b1e0c3865a9dab0bd46c882fc9da32a347568a8e9d9b2aac5568ec98c5e18c446d814f11c13b5e54d891d15393b9655c8eb515753b760708a649dc73b8c53a8a651dba3b8c7708ed314ea3b945158a3b149a3b8c53b8a5514bd3b7651f891514813b965328a211222288a771cee31dca3b4c51e8ee1145e3b7450f8ed9141e3b5c7648ecd1da23b547638ec51abe35744cf4ec59d8a26b2763cec713753b5676a89c49da33b444e94ecd9d9a278a764cec913e53b5e76b8a009dcb3b4c7708edf1db23b6c5288a53147e290451d8a2b145a288450d8a0913f63b947678ecb13b627744eb89cb1c8e2722772c9eb01d22792771ca5514c5391672289c71d522722722cecb13953b4e5188eb314653b8676f8edd14393b7e76f8ee11da63b3c76589ed13de279c4ed89dd13ae272c72289c89dc33b6c4fe4edf9db2282a76ecedd1db63b5c4ff4edd9db2283276dc9f51d6227da76cca031d56281276bcec91da627c2764cecd1d922782766ced11d9a2742768ced51da2270a76aced51dae35746ad899c9daf3b144d54ed59d8e26e2769cec91d9e277a764cecd1d92273a766ced11d9a2702768ced11da6356c6ac899a9da73b144d44ed19d8e26da767cec91d962732764cecd1d9226fa766cecd1d9e35646ab89989d9f3b144d34ecd9d8e26d2765cec9137a3b2c7668d551aa62652766cec513453b2e76389b09d933b247658d571aaa265a765cec513493b264d98ec791aa26ba762c8d113413b0e004895f00153b06004895d00153afe004895b00153af6004895900153aee004894f00153ae6004893900153ade0028901000d3ad600288ff000d3ace00288fd000d3ac600288fb000d3abe00088f900053ab600088f700053aae00088f500053aa600088f300053a9e46b88d311d93a9646a88d111d53a8e46988d711d13a8646888d511cd3a7e466800a9d3b232c0054e9b918e002a74cc8c100153a5e45f800a9d2b21cc0054e9390e2002a748c83700153a3e3b380069d1b1d940034e8b8ec6001a744c761000d3a1e3af80069d0b1d140014e838e86000a740c741000539fe39f80029cfb1cf40014e7b8e72002a73cc737001539de31c80069ceb18dc0034e738c6a001a738c633000d39be30780029cdb18340014e6b8be2001a734c5ef000d399e2f680069ccb17ac0034e638bd2001a730c5e7000d397e2dd80029cbb16e40014e5b8b6e000a72cc5b3000d395e2d880069cab16bc0034e538b5a001a728c5ab000d393e2c980029c9b16440014e4b8b1e000a724c58d0005391e2c580029c8b16240014e43800e161c0024e41800e16140024e3f800e160c0024e3d800e16040024e3b800e15fc0024e39800615f40004e37800615ec0004e35800615e40004e33800615dc0004e31800615d40004e2f800615cc0004e2d801215c40054e2b801215bc0054e29801215b40054e27801215ac0054e258ace0022711c565001138862b180089c3f15840044e1d8aba002270dc547001138662a280089c2f150c0044e158a820022709c53f0011384629e80089c1f14ec0044e0d8a720022705c4cf0011382626680089c0f132c0044e0589920022701c4c70011380626280089bff0f8c0044dfd87c200226fdc3df001137e61ee80089bef0f6c0044df587b200226f9c3d7001137c615b80049bdf0ad40024ded856600126f5c2b1000937a615780049bcf0ab40024de5855600126f1c2a90009378615380049bbf0a940024ddd84ee00026edc2750001376613980009baf09c40004dd584de00026e9c26d0001374613480089b9f099c0044dcd84ca00226e5c15f000937260ae80049b8f056c0024dc582b200126e1c157000937060aa80049b7f054c0024dbd82a200126ddc121000136e608f80009b6f04740004db5815600126d9c0a9000936c605380049b5f02940024dad814600126d5c0a1000936a604f80049b4f02740024da5813600126d1c0990009368603980009b3f01c40004d9d80de00026cdc06d0001366603580009b2f01a40004d9580ca00126c9c0630009364603080049b1f017c0024d8d80ba00126c5c05b0009362602c80049b0f015c0024d85805e00026c1c02d0001360601580009aff00a40004d7d804e00026bdc025000135e60028023000d35de0028021000d35d6002801f000d35ce002801d000d35c6002801b000d35be0028019000d35b60008017000535ae0008015000535a600080130005359e000801100053596000800f0005358e000800d0005) (ReplayFast.packedGroup 6 0x171c855c0db120a035a854c8df051e143c20c4e45911e1e2c46e4edd91b608641094ed3897a05942454fc59f8a2392770c62d0cc93b7e7c4902c9dc70e143f488dc9e17237c1f7849508313c3621d88e09da33aa42ca4ecd8f2a1e447514ee598260ccc60a4ed79022262c40650a5a14a3b5c7728ecd1e2a2aa47688f0d1e163b8c76f8ee11da62a2453c8a8b147e295476e8a3f14f202fc5084edd943228b476e8a3f14f2037c5104edd947628a451c8a4f14be3b745384f0b9e16292452a8a5c9e1b29547868a5f14e63b8c5454ed7a12e2b4a852cae715ca429456a8ed715ad429678a8aa51e3a3c9476dd09715a13c5678a8edb1db229cc8528f0d14c13b6e5438ed914da29945428a7b122e29e276cd0a514aa2972853cf09148942967848f0b14953c2678490a5214e3b6476d90a31c89429e84c8a16a14b422c51350a393ca01544f350a197263ae45ca509f979e3adc5e8509d97ba41145ef5075992620bc648502b91be33d48158cf69f63237c7d88d2120ea347a7d8cfb111c93c166a08ec11a85426e6a48ec31a953c367858a4f1e1a422c7708a2a9e173c2c84d90991e09426e8458a28a13328440448a12a12f2b1c84b8ac70c8a2b2284bc8d9159205ac4714e4797862f04723829d11c1425610e808103d5424e10688daa123237c1f38f7ca11f236c31687250db942365a5823b1699422e5108f8714453e4e46d862d0e4a3e4a844ceb31d49421e3118668a10b209441188f0a107336422d8cdaa1033b247c386d3041941fe46e907f131a1f1a83fc7bf11b939c63328e710ccd41f6472888b131a224283dc21511b541e66d18da703d141de6da8daf03d13bbe47184b51ddd41d628988dea0e713ec47250719e623a940248f8ea0df195446c506d809e0c32835c2190436087c752833520ae23ba834c1c103863a82832c2fd1daa237c21084191bde4192833cf4700760352832cdc71d49418e38a824311b14186247849b11dd417e471849f02ce120282ec21b026207ba82dc03f11b141667a38ea50076037282bc48f066e0bf282ac1c300e9414e10d81c1024e07ba828c8df092e0fc420c504f8892112c752504d880e1014750504b8922127447750498626242418b50478f061e14753504585a6238a821cf3105ed41063e088dca07f143c1f785009d1f1f7c74787d4a07b086c109503b841a08446df9039843a3a9281bc715077640d604380d2a067091c37e50318fee1fec753502f91ba3a9c2df8f530f8d40b60f4890b03d940ae24c88e2a05304cc7ce502785a61212812c8df089604cc20e502391c6121c4a38480a043237c2258133083d407e46e8f3d0f823bc477f501d8882248c21d4f3f9e7e120280dc8db09e61384106501998761ecc61e50178d1e1a344784f918f5a3e4280ac6410d5a1bf2809c6a50d4640463b58ea2a01f1eac3b5880e9f63347c6908fb1113a2372806c7270d4e1c02805c7f30fde3a9a804cfa311153fae4188feaa00f2c0458b5005969608845a650038e961f1a800c8af0f4a3ffe3ac8ffd8fbe259c3ec4ffb8c7a1c127fcc8e307f612d47f34ff78f9223727fac3ef1f2d3fce3ae88529fe31f7c4b487dc9fdf14640f64fed88c223ba7f5c735119d3fa6471847f12a6120a776c4bd1dd93f9e23f88e29fcb342475e8d0a9d1f39947474fe38eb2213a7f0ccd919b621844318ea69fbf094c07e4fdd9d4e1d343e44fdb905a3da27ecc90f01ed3f5e61b8c4c9fab327475d8c9e9f9334ac7e44fd3929613f27e8c6df11b53f3e1f784f69f9b3d8c4704fcb897a0c4275fcebf1a693f2675f8d329f6f3edc46e4f778c7618a47bb4fc787d23ee27e2c4ff126613d27e1c85511c13f064708851132621527dfc4b506253ef625e83129f7714540e284fa9f7323942988f969f5322e47d44fb786ea24fc1bb4fb58ce219d44784fb399b2113466d4fb19a3e148c6904ebf9a5e3afc6984faf896a23827d6c6af0d5a3a8a7d5cf6311153ea631686d49f471e9c7d14fa79cd63a9a7d2cec9040a3e127d1c7a51d453bd677a8fa18eba23827cfc8d90ca625d43284f859f0a236a7cec41d127e107a7cbc8e5038a3e5a7cdc7dd13221f5a747ce8f1d4d3e660a684b703393d567aa88dc9f2f144427e4f958e561bfa7c9c8db0d4e22c436a4f918f563a8a7c7c31512820c427c6c6a711c93e2e75f85489f1304e446f4f878126177446d4f858d4e3de27c1c4f911c93bce46d85dd1de53e061f384849eff0afc15c8ea09efb237c20c84211b8e11247524f4f858e3d3a7bdc8d90b3a19cc32d4e898faa3a243ed4f7991b622cc36a4f779d5a1a8430a86109eeb053421b4f73913622327b8c8db028208527b7c6870d1a3d4a7b6c6290cc93dae3ac87d49ed31f744c287da9ecf22bc3c587d49ecb18ec7a54f63907620f47514f61915e23927afc53109e93d76413882b11e13d6e29988bd11b53d4e3f18f529eb3207c40c88f09eaf0d1c1a48ea09eab3cf43e28f538fce3a9a7a8c6671e9223841fd84b909113d3e1618ea09e9b236c298809104193d2e314883d0c213d2633689730ccd3d1e08081031d493d16452889b09f93d0e3c4878d1d453d0646d8215124a084279fc3f511bd3cf646e87c11d1a1f1279dcf3707763a8414082f49e730d0419e8ea09e6f0eec03e80d29e6b0d141a18ea09e670f341e987871025)) (q (ReplayFast.packedGroup 6 0x47ce6088c24a3e3304461351ef9e222fea723ce4717f93b2e5b88ecaa3db2dcc76551eb96922d728f4cb4716b9479e5a48b5ea3cb2c7c59850a5a14a2c3a784d0a516193c5678a8f09148d3c565218a5a9e5f34e47974f139a6e3cba78ecd391a793c9669b8d3ca3c7478c57b4edba3c62bd2852d1e3214a2be2790cf2115bd478e8f18edb1e4a3c747898f15154d478e7908ae2a3c33c845704f2f9a763cba75fcd2d1d7d3ec668e8fb0a3bf346c7d850ed9a3243b28eecd1721d93f966798fe4a3b733c47f250a399de428a83acced21453c066758f009d9f323c7674f03991a3c0a7eacc8b1faa41d464b4fd59faa328a8eccc3f23af30b48eacc1723a7300486bd09d17d93c465de8f109c8f2efc7884f1997763c6278dcbb91e35427e5da8f22a13b3c9c84e909f1766391c5e2509fa13e2f4a84ed09d17c13b2e5c18eca9e5b2e047964f2b96fe3caa850cb7b1e513c9e8e88f2721422de486b8b88a14342845cb51d196c6473e5a791cd9672472e59191c9962a471e57f8f0f95d63c5e84b8ad89e3f29fc8455097a056425c78f8f17153e29f47875097a12e2b2a815ca671e0b290c52b4f0793ae3c1a84dc9d51e0d3cbe797909b1e0a351a84dd09b1a9d3cbe797902b1e0a3512815d09b1a993f967f28d07205633f27f2cfe51a21428e8518d05205633ea851cfe51a1d3c067808d03205633e2780cfe51a193b3e767907519353b3e7ea8ca69e073c0c83a8c989e073f546525099a13241d464a50999faa3282788cf112132391c5e65099a13e2f6a788d09d17d13c6678c8f111c8e2f2a788d09f17b13c6684e8be69e373c6c78c8e4717913c6684f8bd69e3742745f24f239e463c6c7238bc69e37427c5ea4f23a13a2f8a765cecb1e46435c5c84f23a1422e7a796cf2d1e46435c5c74f23a1422e72795cf2b1e46435c5c64f23a1422e6a794cf291e46435c5c54f23a1422e62790cf211e463c4c5518f1a9e43425c567508ba1163c8478c8f111541422e84b8acc9e0f3c1c84590991e063b3c78090a2a38b0fd446f51c399fe12fc68051c1990e32148e08c85077a321a8e0c82111b941ae10e906a9c8b144429285211c8940ee81d88daa0ab3aac0489054a37f3ab40b68147024546f61dd88dd07861e1c3e251bb9d5616fc2de51b99d56170c2de50878cde421a8dbceab00f601d28dac72b219546ce75580af012201d2814c8df089640a281ec8db028240f28d8ceaf05060fac13c4feb9d863faa8d7c8af11c222cc45a8f7511b53ba677488d8a35b1cbc12d4f4b9d5a3d2a7b2cead1ec942de85b88e2a35712c475e844f064e1342773c5fd0d3a3b9a8d4c4bb1d860f2c2a98568a34f203c4b68814a34b237c6f38def0839468e75a844b0286067c0998160a34323640c68919031d467e47284fd129a13e27eccfd901f53e767ce88de9eef20f47bb519d9d6602b28cdc4fd11c9466627a88e4a32f13fc4725195886e23828c9c6dd11b5464636c88daa31f1b6c46d518d8dae236a75cceb90e75462e32d88d8a3130dc446e51879d5e1d1a8c2c85111c1460e42c88e0a303214c470517f9d6e1da28bec84f11c145ee42b88e0a2f33b042af51778f8e23728bac7c311b93bee7c38efaa2e73abc13c51718f8a23728b7ceb10b6945b675d8838a2d7106446f51699d5a048a8b3c36f11b945961b988dca2c70dd446e516186f223728afcebb07c945767558074a2b73aa401851598842237a8abc41711bd455620e88dea2a7106c46f5151883e237a8a7c43911c1453622088e0a29710fc4705149887a23828a3ceb502c1451675e84d0a287063446c51419d62019a89fc18911b144f60c788d8a277064446c51398902238a89bc48511c544d624188e2a2673ab43085131841e236a897c21111b544b675c826aa257084c46d51298912238a893c65711b1449632888d8a247196446c51218ca6236288fcec11191447644888e4a2373b0c46751199116239288bc89311c9445644788e4a2272234472511189ee2392887ceab0b7944367618568a14f113c22988ee9db3236433a88650cad3c4e7898ed9150629ec0848a789db33b6452a8a59214e28fc05a8a40a2172ddc8318b74a213318c8058c64a20f1bf44bc8700a20b062c46c510385960b44750510191ca22c4353907ca1ff0a6c14c8f6711c143f605e80bb1d4143ee4068987102543e657d867715f943de1f98ea09f3336546c58f98a1eb02cc08380d49dd719bc7754e719e9239c43398ea6a1e71fd43fc88f0a1e3364c75250ef91c6121c4a48484a147428c4f44fb19f623492876cfb11a453b6676c8a6ea133426450a508ba1162892875c21d04363a94145906b05f943a60f5891f03dd439e6098323182943965a586e71699438e63187e918c94386397882f21bf181c07a50dd85ea379c17b50db8e56168433650d98d0606ec7538eb71d49435e5c3872f170943565ac8b5b16962d3459f8937166d434e36a88daa1a3034c48980d0a19f208440e82bd05e9433639586faa19717ec37d50c98e1a1bf2863d045101943160a6843ea1870bf4860c90505f142fe7ab8500a17b236c1099093087e369c82750bb82961c9446d50b991be226c44f88dd051e106285bc487128a11fa85acf59102542ce46f828f0a421062858c7e50fc223c27afc78b0f1e3d7c47250af91be0a2c224841ca15b) (q (ReplayFast.packedGroup 6 0x148497b5377807e12a40c953758dfe1c0c2fb8faca6e7439c6105371a6c6470465b88df17fe2fd46038c23186a312462d8c6d18fa3c0c6588cbf26da32ec6578fd518f231a462b8c4518664dbe8738c1ca6db470c6699323241e477c83a936b9d7e4da68ee90a59f924d829b3d18d12f6434a784d09b1e124d9c574936526be42929b3cedb21494d969868ad4a6c7238c65491c51955426e54d8f891539470e8e188e29e0f3c1c020909aa6c334fc797535f9e42478a9aec5f50baa443a9adc4b509154d662fc85a325214d5e87c8ad6a6ab12d48ca5353826e44129a8c35b06a6034a9a7c0450066456a9a6cbff180d4d2e1db83bf11dd4d2653d810914f13a2e745917aa68f0ebc1d34e87809e4d12746ce8d1d0e1f7a9a2c03522b54d0e30a9120a6830a1499fc29922e54cf66f8838b1d493a2e745917ca677140c2805339892e44e299bc66f0c4219b299acdc91d494c2e457930aa6670ca475253318a621402997c8d90cde185c774896123154cb604692d4a657123447753298cde3a9a993c8b30bb61f52992ccd3241e4b0c991cce119c63ecc6638ccca6431d248c352f7810e4bda98fcccd19b94c765a586e916994c6e87c8b04a633145c7c54f1594aa3c5298bc1a9022a44b298ad09b00823c1a989cc1d26232fcc603530f95f61a2c57e4d8d81ae3634069530d95f6068c57e52e7a5ce236a985cf531ffa3da43ab85d11d4d39de311917b1cee19aa984c8e11e1a25048a5530799763332982c6ed1d4d4c0e040904ea6033e1c8db52ff810208bc87452fd9e4a3c4a96ecee10c5a4b7297dcafb0d062bf297ccb2116514bde09b81e6a5eb14442804e6796961bb45a6503198c640c46324e6b9cd6399c8b852f3826e4542739d18f1ce6434a734cff71cd24102978d2cf0fa94bbe16782c91d414bb6047919ca5d72bec33e8afca5d322bc29b88e0a5cf174c3ed8e6b231d4b0622392c0a5cb1f7c73287d4a5c73d1c06a52e18082035296fc61322654b76729866aa547236c37192a2a5b729ec53c811302323a9296cd1331d4545160d69144a5af316c63652d580ee4572969cbaf1de22ec2968c4b5225149e60289278a59f0a6c8b952cd9c0223ba72ad1211caa448a965c96f20dd4b2665f92c799a23382962cee31d494b0e90890751d7e47747928fc91e254b0622288eea57f2ca459f527fa4fe238a95ec5991d454aee7578ea2a573165c76852b791b6188437191929fbb23747aa8f530b8a3f7295ac8e3092e408a959c51522213b4e24b8ed2a563175c88752af9c1623ba956c52511bd4aae05b80b91d414aa624f803f05e94a9e8988921225d4a9675192991da14a8e3129192a5431c3431e8706a507143c941529f8c961bea94ec6fb12ee1c0294dc8d9093e04dc94d816922094a6e46c849f026e0a0c94a9104a53319243238ea2a52f192c89c529582ce3a82949c6430c823a8a948c5991da14a3e1f683eb1d414a3617b893d05f54a2e24a927ea4cb49942879114a5133a8483491bea50f0f9c46f528591b2068401e91a0a50749948895281858a02e4930527fa27224ac89450f787e243da81ac241206949f6126825511dd49ee391870b0dfd49e601a80b902c6456a7ddcfbb11c949de39388daa4eb073c0e68ea0a4e70a148b952718e5e1bea937c40308023a82936c8d9095204dc89f8927220949ae0cf81a11d4949a60439188a4cf0a3c25482f4a03b407447052658a46237a931c8d9048204ac8824f3f9e7e125446f5261806e05bc8ad525f8be6443a92ec2d505ae3a8292dc08711b9496641083bd11b9495e410881d093e00fc17b52559d023a148be5253850a0a1c928c8dd103a4102927c63d0e1a1c0a926c6490bfe1bea925c23903c9492624a88e307ce3bba923c0db121a0352922c49524870af489b52418296465291fc08301ad48f665c8ccea47732e46655099995a322484c523998ce31da8ead1d518b148de6208c58a46b31046295233983230ba918d09d180548be5f78c02a13f2fbc6044f299e52427a850d0a1213d48b65a88b64a4572d445b55229a38e2cea8e4cb25167547465928b409e1f3c3c58b5097a12e2bca793cadb15e53c8e84b8aeca3af2b6c57651d9a3aa476462a51d5a3aa475c62151d5a3a6475461851d3a1ae474c60d50d7a13a435c602509da13a3ca47918f27176d427684e8bf09e53473c79491d116f9473e8e691cf16cd47368e591cd16a5472e8e391cb1679471e8e391c9164d471e78791c716313c3e78b8f0f1605489e6b88d731d623d1c02480fb0602019a78bd0971e2e2bba762ceab1ad23cd476250979e3e425c56e50c982ca05c486488d8a0cf35cc6b880b320cd48966b28d631d52013c7bf8030a1b319f40da90d8a447192439585f70df53e967c3872f1f493b0638c8ec1104a219c45188c8a44320d42e6521f90de16a290ec8c50c15486e46285e2a433230c38e52179186172a90ac263012d484e1ea834c9f630f541504f05898611a2815c4c302e9422e2ad825c9e2b3c54534908b20562a0278fcf151e3e3c145354fe59fca3ec28edd1db1f61477e7f291dea423476c8ef520f99ae339a906ccd519cd482e66b8ce4a4133354672520799663312902ccb31985480e6408ecea403318463951ff98be31ca8fecc6118e147ee62f8c70a3f330dc62751f79872313a8facc0f1849) (ReplayFast.packedGroup 6 0x373c95752419d5a1a7c44d93e0a887012407d542ba832501c2a5855109ae139c26e84ed2856125446f542b91c2180446e879311be50ac04494430d3e226c9208db71b7604fc85d91511be2385c8278445249e3d1c46c8d8f275608fca2352418c02510c46f812f0bfe3ab42fe8ea311ba45ac8b48ef102ce236492793ef0e5e236c3f4909324825112a15c8df11c2180446e812f22a245ac6f8904f1de2112c7a387e9285641faa13d411284e1c0c31e88d8a88f37e447754459fee3e1c3fe87dca887237c470812f22a2079c6f88e17209e112c222823d1e8e23bc6fc803b26f950de820942ba4b2400e01d937ca59b49648205419a80e152c2a884d709ce13b423c847708d6506446f92cd011217fc75685fd1d4623743c98f6320061fa446e5003a00650a492c87ff20ca3bc43ac9186a59b23840979440a8335064966542991be45dc778812f22d5400e46e881d200550d609781e6a88345a42129150a8733ac47534f0d91c204fc8b48dc71e1950ee7c38f92a59b3ab430088dd0fd24b3446f8129287645a2966cea51e8e00ec85580d91bf24b3492c85ff0bfa3a8c46e87930d3e226c7fb8e7f1cfa4f849af907111c14b3611e88df025e07a48a88e1b259950866f48ded2185501e26b84e709ba13b40439407284211e423b9439288217fc75685fd1d464f8ca1a8db70ed645ac8a88ef1084a23847b1943ca86b45a4a18812b11b250d4a148dc50d3e50aaa1acea51bd237c48ac5441877650faa1cd40709ae139ca1c942108ee501c043855509ae13b401d83bb288212bc1dd8d731ae23d1c3cf8d6d2826509ca1a8049097a12d419082f7228243ec33b83d3037a0c54a1b81bea8832364a13869f21a2092c8835439a8723a946f48df122b150fe46f828f20c950f63ac9186a87737048a8543991be04a485454379f623bd2a1ac115047a0342a10d40709ce5082a19c70d025e5042a18c60102065072a10c2bd2841506e3ac941aa85f480c38186a7285b236c895890f2261438602490e0a857480c9275429824e45a46df81e8a84f04aca12c24103cd508e1dd92a8a84344dc6dc90a8a83f04bc8b552418eb21d6c92088e0a83b00ec1dd80d8a8371d6c8ca54199bd237c48ac541787764f4aa0ac645226d504e34f870d220d504612381e6a81f4f447a3540d8e2a00ec0684e079bfa381c477540b8e5e094ca04d3952539501e24a88dea80b22247c886430df9500e31e8f94a7ef01249fb540180920c429ffc7590eb645329fec03b1d494fee7518f630eb21dac8c353f9827a4fbc46d53f79bc63a929fac31312120c5a9f9c72524994fb645988af27d94fc64578894a7df1c9492753ed91c24eec46d53eb8e1a1c4446c803901a94fa6093813b22d14f9e09f816722d14f9607b8da501e54f8e2ff8f90a7c322bc7d18894a7bf03e47ec808f0092413a9eec8e525d21e7c88a53db9e8e114c9e753d981a636ac06a53d795f62bf40da81bb1d494f568f091e316162c249ab8f26a7a70a3c24a82f4a28744146e19142a7a3079c6e281eaa79f041408388eea79b37c475252a18e564a827e7c8e50a1e3f3a9e5c8df092a42ca84ec8df08920a2c8ab4fab91ca22c47d550998a223c2a78fd3491e3d480e397872522553c3e28a91889e473f649be935fa4b20f4c1c888149e533c845788b0516362ca459f8b5516d23cac78d8f2924622fd49198c07183a30cc6258c4723fa31748e08c6d240a31f49048f0324224f0475f8cbf26c233447e4932599c241d48ee4f958bf63e528e1c8df23864c9284dd09b26bd4c5684d8ae9262a2954791900726ae3c3a961d1c32585476e8e191daa38347049015363a6c6470484c4f01a3863c027ead1c11fa9478684d91e0a1434b4c8504f07a1364b4c783909d18113c6e9698f1aa39b426c78391cd16d53c669698f18a3df4b4c8f74edba1363b6a790d09b1e41425e783909b212d478e84d91e2a1af426c9698f0721ad3ca678392d321363ca2918cf0721364b4c9185229a1363c1c91451cba1363c1c8e551d99e0e4b4c84d91d8a3a73c1c84d92d323a630ba9e4cf0721363c8a8e7d09b1e0e473a9e3cf07213647345b253c5a1363c1c7874f17a1363c1c78b4f1fa1363c1c78f4f15a1363c1c78a51c7a1363c1c8e38b40a3cb3c248f251d5a1364b4c78391d4a423470c9084fe5a3863f928efd1c323bd428e8e190a2a0eb470c83a5207a6c6481a902d36324093c0e8e08f029d9f47046418ecea7874d8c65753c1a6c632c29dfc8df11de4b042469150a77b14d425983cf04ae154c88653bb829645a26c7d1051b1e44ea9dcc3b31b194ede47093b5829a44aa9d9c8dd1d464e9c3a59040a76340145ac53af809e3a829d6d38922be23ba9d5c0d91206035a9d4d175130645c29d3c7990f363a8a9d2c0b301f14e8e6f48ea4a4db236401f824124d94e8647184bd02de3f9a9cfc3b3006e034a9cecb4b04722d329cdc29d0fbd4e66190803b05f54e5e46e80870a42459a9cac6a711b54e4e2e987d8a723236c458862d23254036353900d0e4e25dc37d538f9e0e426c78b90f9200d4e369c482f6a71709040695389863a0c7c4775387843a086c83893859e620a5c18b5383810e022482053818eda4dfe40e880ea6fb035448580d8a6f7238c24f8165226d4de6040821d03dd4dde09b9376a06b00fc1dd9034a5ef)))) (q (q (ReplayFast.packedGroup 6 0x30a426b84e71642442c84d94070aaa152c2a884d709ce13b42758883111251940439448a8cb1a9c46d944711ba4e0415e8f3128ca40b4a2f93bb096a11cc9c3881324b2517446f509b9fe6236456a929321361bf452a8f1f28b21e4c9c0889517d643840439448a1c330ec8708e1b253a1cbc6db81dd0e4a44aa70dce1b02da2ba467493f3115e475c46d8b37199240146288bff21ce4292870d06328ca079aa28ce331c5e5142a2cc8dd010e51227f9c16702561e7c70d4df58e4e434aa10d0bb2499386e9f68894a8cf014c7e5544da4b2203aa24c3bb06f60a3c46f538787a64e1aa2fc8e128321d74a2f50a59e423c9c8f291e91d9647bc8fa8fd723f6470487c8b09163a2cb45a18b5916da3cb478c8bf71816308461a8c4918b631b463e8f032782481c904931b200e2c6c8e48b2b245a2cfc8508b55245e2da49198f2b246a3c6c91c8bf326c6427c60e8c33188a48dc6348c791faa4f0c6608cbd19a233346708cdd20ea3c047f290ed1d7e4292a2fc2bd28be11e4824541991c2460c4b99180a80f15542a884d709ce13b4a03941928925134a3388870d3e1a9c441887f1f5a236ca2388dd0f264e0415e8f3128ca40b470d8219284211cc235906122d24eec6fa8ec911c23fcc18b542191ba0af4a238f310f265084752803b05f2410c77892590fd23fdaa32c12f11bd517e8b493bb1d9204f4470917b23023cc4436875d2091519ea33944928321554a0388dd0f263ab426b84e709ba13b4a2f90fb27023a8ca32929d0e5e51648708dbb0c8a1bf4392941321264e8ca085459a8ca4a74a2c88dd103a1e4c703889b2826170482088d928c6237a703d4471d4a37a46f89152a8b31c9446d545fa8ce50642aa940711ba1e4c26b84ed28be4a74a2c8e0724b2204c1e993f7253a1c9446d910728261caca0880c50196516a9fbcea50e4a504c6fc4e07a8b213b427384d728ce381ca2c941928be4a742398725282637e4752803b2085381ea2f916927f23a9401d88df092a410a9d1cf87237143868b487252826236c81681f902064382a32c8d902ce45a4a32902d1b7e09049d1546591ba20743c9889b28c9516e0248fd8a0af511c46d545989ae519c6f48f0aa8bf23640b3803f093e498aa33c12f11bd5136a249419280e135c27384ed289a21ec4439467025e237aa33c8dd0f26519ca2f847308fa191437e94130e2a079c04487e922e245d49d492591de24192a2fd46711ba1e4c8b4940911c2237c24a88dd22d645446f48ef11b82218c4308ea51d623a9c3fd91750b8a02242df81e7252640caa33c8d902ce50ac1219106a89b518415e9419280e23742a5855109ae13b4a268db728ce496440e945f1b6e152c2a884d709da1a7c353902d11b6386c6df82191e62516401d8ea51bd2378c82b942111de11aca2d5459a51a237aa2fd29d27f2504c816945f1c3637b46fe8ea5067623bc10c872511b5517e39288db28be237aa33c4ed09ce1554a0c944d1b6e36eca048ec9280e23743c984d710260f4ca3386a71106236c09e8f3128b2514aa33c55528324a74a0388dd0f26204c1e984ed09ce51346db8dbb281223842a5855109ae504c88387250e2a236c0f381ed027a386c10c946708d6381c9fb9048a8cf022446e9467220e1c4c43b945511be515c8a854678fd245c29d1c8d911be125c6c793a322d551962e088df2082518e24b8ef122d550ae46c849f2855518646c8167007e127c931545f892a5176946803b21d54fe66db8dbf27f240b2a2dcdf5062d51660248ea51bd23c2aa29c8e106220c5425f875d22f94fde9fb8310a89b5064a0388dd0f26152c2a884d709ce1374276944d28a645a423988af28b2506427384ed28a645a4a09944d115e11cca0388dd0f26152c2a884d724b2207440f8819205a508470d94550d4e236c6fc82191d4a00ec17b8dfd067623baa2cd4590aaa501c46e87932832204c1e984e709da45a4a0984790d4e37e479890490622378c0248ea4a8b3225494e88990e5e1c9490188df22a2515476e8e1b28af116c75d88eea8ab225494e88970e5a1c848a8885d11e1514e09788dea8a31c3494986fca89f1a7c44d8894a89b135c27384dd09da238446f844d229611e4235812f2881512e01d82f89bf3236c26b84ed288d3f0e35388b111294906a0988d8a81345a49dd90bb281150ae01f9104a89350642aa940711ba1e4c26b84e711be5124a15883b1d0a23844079259103a12540979151209e112c01d9042a857237ca0388dd0f26135c273942b208a1dac7408495025e3c2c8a88de9248237047648dbb1d4a491475884bf084a3f0c470917d10c2218c43b8ea70ff637e47fb542b91be50642aa940711ba1e4c26b84e709ba13b4407918724b2207424a942b11be12546db8f0b22a237a46e08ea50076410aa15c2bd28424194a15841322d211e4a0d542ba2a204a4a15544991be04bca224df9a4b200ec8215241a8321554a0388dd0f26135c27384ed22d2059c23c88d928261254a10902d1b963cc4752803b2086496440983d300920c42a15d3fd20870af4821541989ce5064a158dbb248a237aa15c4d7280e23742ff85fd28563d8c27684e70c0249042a5855111be04bc816916908e645446f88dcb1d4a3d1c0248dcb1be23a9470d803b1e624df48a08df9255d51167788f0aa88f049c10d902ca55f) (q (ReplayFast.packedGroup 6 0x504aa04d4510e1a3ab47518f631d062384a0493ef249e4f6c39790bb0ffa429484954098dfa1914a04509da05a18f48da909d0bfa43ec8839433010e022446e93a90f96443a84ed09d0c0217fc8608f631d462384742938703ce509ca30823d0e5e1c9485d881511b645a41e9821f08e611e49df9151217a04349ef509d9d5a441ca1980870112237440e938127654e1e0438fc181124942a10c0f3122603d2852cf870fa9518692c881d22c551462ff9450a7b71c34a018ead220e4fbc92786010bfe236c3978ea31ec63a14470881527760f4c2399151089611149ed93de9e1b3c3409788de9e1b155478685ff28c2221c4428cdb280e318c2758c2909ae139c26e84ed27e6236c15e90a51d9236eca10813d11c23cc446f8f0b0516125414792451d4a237425f803b00924e047e090430eba49647d750a5a7e6236c8df8ae91db6439c15e8bff0bfe29049118a651e2a2cdc926872f220e31d45b08d27162245a4901909302ce11e46288f8711b22b5467494510e2a475c590941116ea401404388dd18764e045f590a5198e33249c3909c9f5f3ccc18a509d90963d9a786d461110e221475685550a96154426b84e709ba13b47868dbb02ce11cc23e847911b2192c84e85fd220e504c94e94110e5e1c94044944921254276443888510f63a8c7b18e7f1d0a23848a588df1e1642a484e844b1e8e3ebc46f904f286e4abc90154378c02493c3819411011250da7d7c80d07a641c2786d46109ae139c2768f0d22d23b24443888510f617f47d782bd11be3c2c24a828f1de244dc46e84bf1f82441c8dc8e5b0f9a45d2786cf6311c2237c24a8f0d08f25102786d1c5248a237aa24cf87221d46e62fe8ee7237250427d7d1692176502438088d9048650aaa30c4dd28c217fc2fe84e71f5e51842ff8ead0bfa3a8c27584dd09ce135ca0390c127c613b42fd94491e1a461c40190452306180484d84eb09da137427384d7280e3ab47518f0d0a96154473288b328ca513c81688df051612548a88dcb1c32413c2228f311e8e41c4024803b22820f246e74e6591b6052c8df93bb285a059c32588d9255e4c2422188af1bbe1f7c3ea8e651f0e3bec84985e50e5e487c9138ea520ae493c6fc509b91c222bca0c52279d62012401d92271dee19dc7a452af9bd6372c70c8f311e8e3a94838804900760f2495791409b9f373c4774f0da8361d643a9875b1d9236dc6dd88e11e1a4fb49dd84b52176236c9ff8f850d4e37ac2e991931d4a3ac475386e30dd240b2a24c4dd09ae51842ff85fd09ce3ebc7854edd91662252a25c8db02964eeca169309232a11cc6e58de51e62512c7524faf9d5a3a8c6dc8db72836460c92288dea30712fc25a88e1115e460aa0dd41b0eb23eba860c5ff1d5a17f47518ef11d761d2c46f94450252237c24a82bd1e6243048325461a8c204bc46f5461a8c23b74a24909b280e4fe47568f910a96154426b84e709ba13b427591811b7611f423c8645282640b474e86a711063eb49f388da9d3b225494e86fd1d3a1c9439094592822236c77880870112237c9c191751d2e43aa8c0cead22d25024764918111c14fe646c8167048250aa9f3d41b270e5062a30d4491d5a155484d8f91280e152c2a884d709ce137427684eb28c204bc46f5461a8c2504c81693e727f241ac8b494091d9223848c0d3ed27c246043ac8faca0d736ec239847d20d6241479882f8a7cf3ab47c88ebb103a403c7d6889527da11cc8b54ebb91ba45844869164a0d745a4239847905fa3b548358ea511b637847e19194a7f3135c27384dd09da415c9fc88951d761c3409386fd0c8a45a276ecead21363e44a2484d709ce13742768edd20ae225475d93e71f86236c09e8ff322d2059c9204edd8aaa3ab484d8f9121f6204c92c88df092a0a2c752803b20853fce09488dea7cf238409393e72826236275dd447024e236c81688b11b7e372c8a5847922d1415e34f86a720ad5126756855521363e44a03854b0aa2135c27384dd09da13ac43f887728ca226c46f812f205a512475d83d321f62034409904524b2518424a828b253a45443978e191b963a9401d82f71fe6382419c8dbb11de1c9476e4ebba8ca226c46f812f205a3aeca328ef11d5a3e44748889b11be04bc0439411220d3a4644d88df025e40b444b8899253a441c392872d0e4250cc46d8089288e087c10c8e91208a11f4407916928123d64764926311c13a46875881320fe3a444788ebd279e23bc74f83b922bd3aee46c8167092e09048b491511b1e36fc75d544989ae237c0978f0a9d7737ac7524e9f9bce0cac75250eb8432087c92c881d1eb23af424a88ef21d60ce4a2e526390d245eaa2fc8df11b2059c24b812d1f3a45a46e08ea51b1e090c883509ba80e135c2759465213621dc43e887f0aaa152c2a884d709ce1374276889b1132225c46f812f1e160a2c9c088df025e12548a8902d1c32372c752803b28be372c752803b1c321254097816704824ddc8b492631c16373c7649421253a23bc470917b1d3e1c844348ebaa8bf236494e872f1fe636ec9f988db1dba3cc4821945f07724efaa32c8dd0776021c8b14ff3a2d2502476488e1230245ec3ae84bf057a3cc48244ebb9d7623c284dc4e709da426c34f94511fe6236284dce331c5e290466d940718c6155463a8b6109ba349c2768b1109d6) (ReplayFast.packedGroup 6 0x362a2acfb31fc22382710cae921f23c549ea8b1d165a2d0c790909726362c6c59490d516da3cb478c8b3f16aa2da47958f1b17f24e3c8e4922d21422fd46068f07184647948f48ecb1c8e47c43d18c2b186a47dc6318d2717fe3ca2711ce231c4203e2703cc15065a304aa2bc94d0f4630ac8858b61043a2cd459084e9162228fc5328f1527aa2c745968b431d7a2b5446c8db114f23c8484b931b16362ca486a8b6d1e5a3c649ce8b3f16aa2da47958f1b17f24e3c8e4922d21422fd460684d520ee36b440a9457213e308c61a91e523d23b2c72391f103ce418c70e88db045e08dc631907909b6349c63a84eb1a2a13944718ce90aa2381ca2a8c5126c636b46d887a3187a4064a3288df045e08dc3ac88e1103a0d5c1a988e3057a1254924921f05f94d8e7eb91fb1892470462d8c6d18fa3c0c9e0920726c551563d1881516c22cd45888a3f14ca29e46158d2718ea237461d881d17d6515446c87a3102a00dc75788e324b218f415e805312124e2407c93ad237246b4257825f04c244dc815921302e635a41a5545581f6515407e536397fe48bc60f8c33188a315c6348c791faa4f0c660936926c648e491a923318263054196833111dd515e92c8beb103a0bbc8b3545598c63c549ea8b1d165a2d0c56a88d91e42425c98d8b1b165243545b68f2d1e322cfc5aa8b691e563c6c5fc91e523d23b2c723938f239248b48508bf5181a47c47eb909f184630d462491fd238233a447182bd21ce4e241e48c1d237223bc6288c33095e316c622913718da315c63e8c691e0631e49e08fd5240e4f0c660936926c648e491a923315aa236487c819b15d2435a9fbd23926c5381e46c8ea30d464e8aa31c5fb0c0217fc2fe88d911c61544a318c3b187a0d5c1a980d91c0e41143b5938923720bf2703cea325263ab43518f350e0635ec703546398c62d842748b11129a180451f85fb14ca3c549ea8b1d165a2d0c56a88d914aa29e4790909726362c6c59490d516da3cb478c8b3f16aa2da47958f1b17f247948f48ecb1c8e4e3c8e4922d21422fd460691f10f4630ac7eb84db1a4e31d42758d1519d24e8c5fa86a327b61dac5ff937317d6439c9178c07186a307c9198c49186647f462291c118ba48dc6368c6918fa31e47818fd527824f0c9038cc126d24d8c91c8c512469381e39780fca74718f43928702a6d332f4669936d241e32d4908923d1d7e338c9b44e1b8f462032870c8b911c13af604084e909aa09040f34e9191c6127c7485369a0ea4da2931c6ff0dfa1cbc4c0912ea0231db48084e918c9644da920ccb719753fce470884108cd463e8c78971232141ae470844b028a4c22875d2c10222045c8274e979bda3a92a2cc1e71b5a07b29f3cc63267a319274ec8db166a43948c0cb3f16a93c7e52a8f1ea6c347bc5b691f51e5a3f5c78c91fb17ee470460592051842482461a921118923afc62d936118da3f24964cc7d23ba3c0c83a93c125914c966689324a5db3d1c9765039843640e26fcd3892371489e01f824101a1487e2a8854b271151963ef87dd1f0e25a485dd19d27f3087446d509da32a37948a54fa99f52236aa0dc79d0f423a8a860c7a10bb2443aa19c343255f0a0415c933ea813125414582c7285300dc17a4f599d463eb42fe86faa123237c290828d2121429e0828107214e3d1a6e7c5fb1b9d431e6dd8d8102e54cae249932aa2bf033406790dd1e8d43565ad90d5166a2cfa807c81d0f264e048078ea29b9f1e7c41690faa7c30f4c3cf90faa6ff1e4c9bf531da63a399c7535057848e3e527f6ccd919b6420c7f64fa1853a3e827d3c2f912760bda739ce73231e3e9c3ec53f19ec64fc292dc81d24b5426e24a9042a8bb1254a2e54059b22364c06853e3836e06e44774f0d815e02c4750540791be04bc27584ed09ba139c26b85510a961554a038f0d27c6501484d85fd0bfe415c46f84951e164544854828b089a119422d846111ba3a947a388e100763d8c9f08f310092410c44d91410772373c8165439889a118c4708ea510c250e282bc8df092a1a7c353905711b604bc15e8f3122a240b4a2e845b08c20864732c3b911dd50169f188df092a501434f86a720ae399446d812f1e164544816828b08b6118410c8ea511de00ec1dc8339022e457c17b83d3218d50169f188df092a501409788dea80b3c2c8a890a90516113423288dd1d4a2384758886110ba218c42f8ea7220e5014a0880891216517c94e87130e161cb48798f5928514f8e756888927c65022a25d25910254fb69e08cbea7c30af4756889527c2238425a93ed116636eca25942d255e4c22a02c70d0e22517e46c81672855502646f8ead0f262374a04945f280a021ca1954498112512284dc4eb09ae501c84d85550bfa3ab42ff8ea30ed613ac26e84e709ae501c86093e31cca3c342768815283620ec46f88e1089a42746db9308a13b237c84e93f8a837461ca0d87591d9236dc6dd87d10fa623849dd90bb21a5399644386a71112236c84d94410bfe43047d6876b230e506c3ac814b11c1426e40e925b28c15106807880f0eda3eb28dcc48f20c24f3c1dc83c922bd50de49d9162a7bf12f492250bd91c212dc8ca542791c212dc8a553db8bfe17f4751540991ba0a3475d509d910e2204442887b280e3ab42aa854b0aa2135c27384dd09da13ac84e94090bfa))) (q (ReplayFast.packedGroup 6 0x4472a67c3cd009e456c06680f6a3c72ddc1238b74a40f481c8f194cd15e1478e8f18b08a99b2bec57e892f15d1532e66c943919b5426646f813721314eee0e083ff27755326043824103ce531e49881e4a98b12fc25a917aa9870ebca2654c1874e0ed41d588eea97f1c9432586faa8c3207492c94611bd24622a5ec29522e552ee24a828305e93dd647085311ee94ae63b692b8a567239479a92b2a5a30fec96854b982d23a1aa5bc3bb007e4342762cf0d1d893fd67fa88e4a96b17cc2fb8ea2a967014c1e6830ca9631f544c487d6a95f36ac70d8da3233952b656b8f2711b22c14583930d15d2475aa55c8dd104245c2a54c74b1d9a461aa53c7a51ed552966be94a3a1c631a2a50cfa10619527e04381e6a93b3d4c75387570fbd526e1d888eea9331ccc7704f118f3e20b44064f1b969608d45a651e7a7a23a928f5d1eb23ce2d2c5a68b43166e24dc59a53c1903a1e4c40b5343816a1bf29a2d34511b23aa48ad8ea300824d0a9c6d061271947068e093c09d9f3b3c9e052059d9e4812795cf2b1e353b6e76d8b08a40f478c58553c1a782481a969d3c119813f567ea8c6718f53c6678c92d31e222ff2a4bcf1917f14f0e78c8bf69fab3f549e14f0398fe3c0a763c0411d8d525625f88e2a92722f429b88daa8a73e3ca29526f9ad649ba976cd7725d952460818f0d01b139de73b88e0a6830b2419e9340a91f1e4ca274edd8f163b729efd3df11c549a646e852124d1431e0cc90c6a7bb14c49ee53b79166236c45792e9276d4d6631f9358a6ef09049bb4e8781623a1a9c5c5990b364e2c46c548d87d64d0292fc69d0b82497a922d24511c549861639260a517238c162928aa18b238429890c49d8b358c7625471859651c2a19c401286550e62329438a7534ea446e5249a492238a77cc0891df13bfe7788efe9e4f4784793548b811e03e2a2ac69728a94d9e9b388daa91322bc88b548791364452a42c8b32229380e70188eea9070ff4a40c3ff1d4151fe34f9112a8fb23948269110a8f741348b95479826e2362a3bc8af11c151d64718f4f28e7125489c547187fa4cfaa37cc7d1e053a067a18ea31d021f7aa36c4ab22f151ae01b80d8a4df49bc99f5469a4e63a8291cc78b11661f6a909c78b11c946e67458ea6a43f4e2417e54659cae394433653638c3a4b7a76ec89b0d323b72710c3f707f23a82a2ac5c121813ca61e683a6a66f03e448380faa8c7470490253d5a7aa518c46c813711bd381e78b93c5200e4c3457453bf893e4e247d34ebd9d7a438c46e51f78f463a846ea882d28960bd2845c82d102546b607c890901f9368e6d18da703d5515e04090aaa8c7518c46f4e239b723a826bdcc691afb4f0c63c8fd49c8f35dc6b786ff0dfa1cbc4c0903b1b4b023c46d50639b5e418a6d8d2630df54a9e6bb8d6f11b640e404792a6a8c74f5426d84d509d2518c0ef8db10c7a36948858e4711b536c69ea946303be136c26a84e90c7a418a9d6d2a711b5518e26a84e91c3613a426a894d0f46518c9ea812f09ca238c2a8854b0102238c6d5881307a607ac11b822f271242ac9d68d9f101e411423c90491b0636c29d6d3ad2489386e6d78db503d54eb62578e65275936c66ec8ea09b5736ac6d881eaa65319cc994546391c618f4040925909d2136c26a90631b4a518c27484d509b602046d290630a9615449ea812f1c36391c46d910b03d6369c11b822f1af9386e27484d509b602046d2906327aa386c0ed910b233a023c46d4e1b929a1e8c87d84951c36411426a84e909b602046d2854b0aa249649ea812f03d608dc11790ab006e367c750828327120bf2a31c0d12216391c46d4d7d87a620b46be9259103a035c0578f0d092a3d3c9c494629afb237479a8d7d1af603eaa31c28305f9391e6bb8d6f2072023c8ce52638d4a1a8c75150639b6a36a48314da59b623694831c1eb20c6498a98dcd771aea35bc81c92eca1773e1c2ed90ba9d7b318c1c58c649b5b35dc6ba92daa7ab13a426a93d51b5a3af446c88db28b218f488553d589aa13a46bb8d6f207240b2885d0631c3b1bfc4c086fc9b5b1354274902d09d213546d681e71c3a2c4459091e5273a087459a91e91b6229e446d822f046e3af456a8f2111b241dc63190791d6625343d18c2b09b6349c63a84eb1a2a2d8488585fb0c02418c7658a6514aa28fc78a9097271e4f5498d91c9163a2c6c9168b2d165242845a190d5167e2db45aa8f2d16d23c647958e471e362fe45fa8c0d23e2518c711945707a603e407d872f00aa241c57491ad0c7a43e49d1908b1e0e1a8c2ac8c2327b6155c61a91f7277e381c65b88df266e19cc7a488e119923ecc5ff8ce91e514cde46f93370f461354753875328aa38846638cc91dc221148c38ef11e15388626d894d18ea13a458884eb1a2a33a471053bf96c22cd42748b1115aa23644a687a30c7a318c26d8d2718ea13ac68a84d509ca23bc67493bf1e2a4f5458e8b2d16863c8484b931b16362ca486a8b6d1e5a3c6459f8b5516d23cac78d8bf9271e472491690a117ea303457490f91e0e308c8f291e91d96391c8f88c2b186a47dc4708cc71e922ffc3398fe111be32dc9958f2922a23824609545789aa13a483c8db1129a17ec3008b21273a41dc75e8dad046e08bc10e88db166a079c70e910b20c6518c52a85ff0bfa1e8c40a925928ae) (q (ReplayFast.packedGroup 6 0x4aa28e9d5992b4a55945ff91d2a6d7569c8ef936aab73401459a55b79de2430aadacb5716424722ad9c23111dd48ae9158f2aab63236401f88d9025a44162549104aa2b04bca8a55af9be2372c7524db39b66364c74b55ad824a45a2ad5c4a905e556a64728793290d569ead388e11a4e22ec69455a79a4e524c69455a598521e8c61555a3968a4352ad0d04f27ca0f1c1e792c0a507143c47292ad2506264c88a559f8dce08ac46d559d8472566e11a8ea4ab332c44aca8b12a763236c59b8b432761565e472850f067e4442acac6a9038e236a7e7c8e50aaa0cfc7e75593a2b2247c8aa5591a07243a2a9fcc692a7d563e3959374ab1b4fb46685429877650a2ac5c3bb2af9562646f828f1e154a560b49294ab0f48b48505585a12a560e752803b2135560646f828f0a1e4562abfc28f05f955f601d82feaaf74d3c81c5579964240145949180aaeb04dcaba557787de1444979557584824de2ab9d56514ca4d2478b55718fb2263c3eb556f91c60fbc2aa928aa8373a8ca0d9186aadb12f415e830caad704bc8df5569a74e2372ab3d03920f53c7e78f9565947e02d4520556396562cfca874ecd903a3b348d35561a786302aaafc50f07de3f3c49a9196aabb4f3c7ec52f391be125c979555b826e5322aaccefb2aaf3be490b85e0aaab1a6c34e8ea2aaa73cc41179388aaa304d40f4554f91ba20747fb53598eda4d62aa6c49f2269552e0b6816f1ead55269959128aa8f05a40b38f56a15f237c14590af123e4562a4dc3a92935551646f8ea5051a3df2a95c1032a55550e34f9106aa833cac5aa8b68aa7f35f465d5533aa664462a9ed37d01b649649c1553b8892237aa9cc8df07d242a2a9bc12d22d536be8c48daf22c13cae8f18f2aa143478c8504f2da3c63cb28f6d1e323d93b2e8f18ecaa1af478c86b5231a3c648c28e9d1e323a554d646f8521026e455c4a8916aa5c7450c971553392fe445aa98c8df1d4204b446f928f209e3e72a97d0f7092a122a8e1d2d3238632dc65d552d8a1645e2a95c039248d54a632391b4aa4f238c1fd9136a0271db48095361a3c62cbc8f58b431d964be49b0552591c60f9ca91c497226d54860ff81f921d1547e16684bd1fd1547660693729ee723943c98f72aa372394a8cc79f2231545e46f81350896454297ccb5921aa439497c4e0d9c1e38348a855158a42079a8e2d1c511c5544e92c83b30776203c3c988dcaa232bec3488afcaa1f40145aa550d91c618f4a789296aa1714348bc55098d264fbaa83ccc7084e3322a82c7e71cc21f6a97ed1e3198e47445aa8b691e562fcc6038c1d1866311462b8c691afa4b4c668920f239248b4850922f246648d49fb8cbd199a338c83a8fe51d7e4bf47e490ed1e02540e66f8cb72475540666c8cdb10c6532a999cc13182a3b9499952d191c64b444948ff8a9ff510435693daa9f319b43358055097e0c32a7dd18b2933258489150998c5a19aaa4acdef29bd53f6385871311e153de92c881d2551377675b8ea6a037406c27588e12492237a950c69f2541376e6d59456a9db020406e501ba0360154a7688e309d637546ed8ddd29ee53f44719129252e5254843909911b153de4718dd52132406c47184d909d635b46b38f570f460d0c46e8dd51bb6377475788d90c7a53dc44b889910fe237c78584951f1244a47a5830921865264415882727b64dfc3b88773224e3b6433888f0a9ef0d0c6b68d671eae1e8c46c863d1bb63754a7b901b09d6377489483092186237440e88e309b23c2c7c494fb1d5e53e49ed937ea9fb125446f54fb91b223743b8876f0ee63fdc89386731ea553e67188fad1e9553de471849511bd406e26c8dd51bba406ca7788e2a3ef23849aa84b51b82453282dc0cd019e0bd2a7acf53293a174c7b454ef91be3c2c24a8fbf9b8e456280dc8e31bb2376c80d8f311f7e0c4c18a94ef07a6238c26c84eb1ada359c7ab87a31baa376c6ee8eaf29ea11b494b88e111c6430c7d690fb0bfa4fc4785949990fe43ec7c48f4b27b553d62758d6d1bba35aca3a88dea9df13ac6b68ddd1ad653bc1e988e31ada359c7ab87a3068637546ed846d29e953bea3a88dea9eb2374861881d0eda205280dc8e309b213ac1a188dd1baa376c6ee8eaf11be3c2c24a9249252e238480d889b10fe3e247a594f527e64f6ca7754f589d649244708ddd1bb6238c24a92971f123d2c7578f5927b61c94a77501b89d649244708ddd11c612546b58d6d28ea13ac6ee8ddb2252525494b84e109b213cc6b68d671eae1e8c1a188dd1baa3abc80d85ff2702430c18394f311b653d46b68d671eae1e8c1a188dd270253b46ed8d6b2932416c8fb54f58202023c07a872f0df61a7c83154f38d4e52fa831d0632637020498d501b9aee35bc7d693f11c6a17f47ac94bf0e5e236c047903aa93322bc75984e109e61e8c41685a32932421ca4e8e3d0ce639c4334872f1d9244ac6d3901aa6ab4d5447054f1893e2362a77c8db09c21364279808120c64c6aa76cddb1bba13ac471927f092a237aa75c08101a153a67988fbca17b23840a690bca9cf087c10c88eea9cb023c8d651bb8b9e46eaa71c2470e05538646d821b028a50b2a6fc31712120c4aa6ec7090e421c0aa6dcc13208e3052a6cc4c100a60c32a6bc10128ad39961e08e64a9ab189c89954d38c5644caa68d2ad0a1e) (ReplayFast.packedGroup 6 0x4b4c46f8cd11f6633849079616a3f30d1c99f4f19a1623fc2a67c0b9059e533a762cd691ad63b12a54c76b1c7252a28f6d1ed1e313b2e7658f18a3df47b48f74f1d9d9647ba75fcebf1e393c9675f8f24a43f487c8fc56ada43e312aae3d21f18913b6e76d95c6a40f481cae34f2d96de3cb2ae2cb072b89569678495a49bf3126c6fc4f5189423d42b42d68511c95aae12380d6ac07580c472555faabe2392b54c3d300a60c42950c5fb2541547ea8f88e2a4df359c93753e1879a4f82976cd7525d942466bb8d7321215a9eaca81d0a143091c38d535d8f2a4d728bcc54d22f15926b248cc6a44b02c49125577aaee237a9b1c63b26c53b1e7c48ec6a6830fac9a04ef780aa3bda77ecf891df959ceb3995b4ab5f36d4ad75563aac656d2916d22d21415a9622e845f1e8d597eb2f88deac234f3cb0888eead474f3c9d256a191b61a942ec8fa98e4a3ea2a2dc10328b55a7e0488ea0ad3b072c03d81e6ad3701ec8d94e039c06336a6fac8db0bb637d2b4cc51122215a5e6368c5118b55a561499172ad273d1c07b5691848e1bf2b47c09101e5415603f9054ac3f022cb0f53c7a78e4282b0ad61519b15a3642e8cdaad1742c47b4561ba8c631b4b0d567791b622e43929676a257424c6d3912aa23722dc88d56898e4a1a4c37d568796aa48aab39d6732ac558feb1f90389e57314462b51cda39a3caab42c50f1e6a465ab41c5111c424442b40cf311d4a0a4c18a52c7a4124b1ab3fc7352bad59f680391d0abf738fcafd522da4524014916567b8b461992876d07521d959e646d88b90bb61cccb3bc62d26cd44f689d8903227952b6a5695c4ab93307cae456758e5e1c0ab39d66d16a9385670a88ee9f933cc417f50ed9fca3c0475f90ed1e3a3f2479756719e62430ab37c8df22b2246c8a95179894e14241da824922f1497e2ea925eacdb439459b5661acc24282844ccd919b63f842328463211159ae12980f2aa1f543c46d5669a8de4fb49b656678d7e1b048b856658e4e432ab31d2d319a15986b1a922cacbf45544aa9156abff2fac5ff90e72bfd59766688f0327d950e64319438acb7301cb21565994f6046c53c5657ab6a40145aa5655816a1bea882c8d9007e4412b29c11521d559460d888eeac9f112c8539302ac9b4f3c9be564b96da3cb2b24ccc92a0e10bcac95647960a5712b22d0d915f94d762e0935cac873074ae4564181023cc2a26d5f9289a0bd2b1fc33529cd58f68eb9006ac7707240e58ea0ac730f4c1cc8814a64b316c75f8c6d1e3a51bc79793ed264a3f229aec69726b95856b0a8cdaac6f401c5955635a00e4722b19d0ed1f9158c65fa8c06ac5f4724ac3562d98ae58ae60e95c918894dbe9b795c89cef4b7473b52c9a43e3afc6248f1d18b63cbc63692c91f9158a6ae68eb72639589e57d8afd27ae3accae955b596562cd474e8b3f2b69589662b8d7aac472da47955621a00e2cac59f561f80f24572b0ed03903e1586ea37920927da58666688ce12c2f41d49b5549b8576526a989d3132b9146e646f8511026e12a4710916aa39f473c8504e779cee46e2961c8df09525702963d2c72585585623184651d494c0e9be803926064eaab09c04d01624982b08c25101ed583e9e791acac1b534c9ed5225806e4892712cfd9284238949e7550b848a0f04a8552b98b3e4ae2a0fc8df0a22507ab05cea30bae497ab04c72b219a25f437f5607a462439c91955c1ab82237ab02c3b522f1580e29496018a0e466aaffd22f246557f63a5943cabf738ec7a985d11fb557e61d982f49cd739ac46f547f91ca226ca3f55f79e8e3f62afac8e5067e557aacfcb4b2b3e2d32af0c8e10eae578288dc72d223557ce35393a2abe3476487193f6abdf023c75255ed914e445a8b4c12f22d157ae3aa9320abd31aacaf3c6272265564eac988deabcb3d047c394b0abc73bac75385a11ce157864309184abbf1d5c7fe53938fce4e4aaeec35306ce465aaeccae92bb14c4e5ff8beb21ce4c4aaecd3c92bb1576e851936aabb3401c9ab9598a6df2ffc5fa8c0726dd575e419911aabab086483d55ad827a56b2ae9c67d0d063a9a9ddc12b277557469748531222d573e2d18ea2ab9b2d2cace8b4cab9720b440b4f07825645a28a3c145228d39ae09b95a69e7b3cf47358ea6a67714a499d4e0390ba217c4785503998e3334a8151dda3ba3f226fdc2f505f237ec7014e0789764e22ab2c8e50a0614a48cd53618a06142447755a7a55a45aaad2d5a52b4e4d828e1d5a723854bf6ad395a525f95666acc95651c0d4da6ad39368a6db569c9b65371ab4e56949b85315aaca566498a538fab3255949c752c3ab4e4b0a919d5a52465478eacc956523c63c1a8e6d5652b3247328fcd5a523f13f5ead28fd6a12f559484b50d7aaca566486b5231aaca56649185229aaca566491451cbaaca56648e551d9ab4a5664ab291e323b14f26ab293c8a39f5594acc91cea78f5594acc93c6a78b5594acc93c49e2f559478b4f15aaca3c52803d599200d471eacc9565238d4796acc91e49e1356647848b1f16654756ad295992aca478c8ea4ebfab4e3afa7e4d5a71f915726ad28c32ab8f566458e55c5ab322c6a90fd5a51869465e4729197126a4442a4dd49b243d570e0969168ab8304dc288916aab7f093c085948aab7b04f48b44e13a2d6384c8aa55bb8766))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8cab857259bbe379c18c54e582025392ac2c0531e8e3a9407b803b1e6649649be568fad1e13ac2769585016a5c946f995852e4a1a9c2fe80b509da135c26e84eb2d1e1e4c40e971d0e5e094c38182470e1a22cc46f8e9f04a61cbc25e80810202368ca2c90e9266e105420982392c72409c8c99011032e18ac9844e9fa80e3a7c88191b72d3a3e1c7d284131f0a18b49844e9f897a5a3c84a972511be5c7412982510e5e02d427684dd09d6152c2a88053280e3a7ca0387931166207435385fd0bfe13b426b8f632b360f4cb1c90112e5e18ac8c992df2b3a3ac4a7a559b8bfe17f47b186a7097a0c34acd8fa12d3a52a47c4960c9d3f2384b968ea51d3e0f2407792c1236e45349848dd3032e5cc274fd72d097a4254128805328ce23847a38e9f01f64b047d293089be7584c6f9828311bd37ce46f893d051637ccb0f8ea102da4f7a6f9c0b52c261a9c27684d709ba13ac2a58551280e3a8403d91b71be61cbc071972a9be702d4b098ea1236e3e1c03d88df11660af40298793097a37cc05a96131d4246dc7c385ff0bfa22cc15e86a700a61e4c25e8f631dba365c80e80f707a6529c3ea93db1f425cbca6f94e90466554a6f9c8e12e5a3d1c798958301ee42acb548df3047a5afc3ea572b8e06091c85556bfa5825afa80ec23d11be0af40838f47019e033409a938d08be4542b98d34f1d415cb6b9688e0ab371a9c2fe85ff097a3d8c458830d1bbe17fc05a8fa11ba652a475093db02de18aca69934f2326566c76f571dae3a2074b9285fd0bfe02d427684d709ba152c2a8968f00a61e4c25e9731203a4114238963901ee5cccb959734a03b5c74b4785510a96137426b84ed016a17fc2fe9725097a5cc477890950bfa237c25e8053016a13b426b84dd0a961544b9588e12e5a2384459881d0d4e137402987931e8e3a9407b80fd1d620f4c1e496391f0e1f6c80887d51ea63e8430994df203a237ca6a8d91258221ecb9357359e8e545c47057339bbe379c187573191be22cc40e86a700a61e4c040810127ca03f41e983c92c723e1c6d390110faa3e84b9788e1203a4b04209823d03e15cbe7b18edd1dbe534ab96c14308964c22b93c23d2a795cae45986a70bfa17fc7b18edd11be5cacb94881d0bfa02d43c98f471d4a03dcb938fdeae575cac6b88135205a5674847572b903a17f405a87931e8e3a9407b972701f95ca610d971aae4f3ac41e996391f0e5c8c808572589da137427588db254e5a6ca0396131d420a0c46f5723903a17f42ff87931ec622bc7b58f6929fe3d4cb90c61f25bd42566ef8de729bd561646f84ed09ae13acac286a722161bf438682830516584c6cb9095280d561627684dd09d6236c95394072d36561284ac12f28b1365e7868ea1236e365c9e88f472155561614196131d414e8625e93a12e3e3f9ab47c8df2d1e19149ef568fae3a17ecb47900d09da135c26e87932b095a36b468cd8ab0b236c2fd84bd1b9e20b4409924505060a2c92c816f02da3a8403d95850d3e425412386ff0e5e40f4ac18d6f011a40ea84ad259212a4f44ac15585a4b2236c938903321925612b47c2bd097a44a449e88deab0b40f4ac250fd82de05b475090fd2d1d54be141952f2e3f05b4750571d8aaa0b341d9971d09de5b8ab8ec3b30aaa0b3425e8fe72a965b8ab8dc13520595c6611e81eea5030144940508587de44a272cc1a503523a9272bc68f202e395c72c90b121095c5e34f870d2e255c5688a89932225522e080948aae271bf44b58702ae232d54796570fa392558cb11949718163084ae38c5b18da51bc9f6936d19a232ec9078d7d242231a475f8c5723ba311483a964319c2301cb0a8bf5273a561ab86c03f07660352b85ce1b1d495c2625f88e2ae0f2954ab957059842487ab81d58721ca5aeab80d6bb24524394ac356ff87de4ad2b7ec8d9048250aab7dce67273a5912b7cc725048e1c0aa6dd3331d66536ab7bc5db0fb5596e5ff90e72cb55bd67a98681216147e616491f8a6a709049a94f2fa79e035a98ed31d1d625732b02c51d2c093afe75f8f2eade73d8c7e156f191b2237c1f784972b815bbe91a93f724755bb6aca869f23315bae956889b232d4ade46d87250d264adab74d1970a22237ab36d22b2cda4732b73d29522715b966348f02adc702cc794567b8e5659eab70d49718155b7e0e28407209a3d5cb4d56dd839e46caa96c2492a594ade46d86210dc64ada96cd29925b13f464b48fd09e0f059c78356db8c5a4b7433596d31d4d4eee0b393baadb32ffc5fa8c0721ce590a70acdfd1c295b5e16295ba9e2702d4a6b4e8b8c5a3a2a792cf251e2546163119184adab02d484552b79fa225a495b4e9d9d3a588ab69c6790cf623c2b68c2bb1e5137fe6ff88eead9f3c548eb56cd9842571ab65cc5124695b2628a808703d558062939600ad8f2cdc8e456c591b2238c23a846b2b8148ee65e8ccd19c641d47f28ebf1e5e58cc7808cdd19be3ecc65a923aa94b48dca5256c380924502b2bcb2116524744b2b56c198ba31b2b5fcfa120394216842916ca69b4d34b2156bd9d5a4f6ab5dcb212396561cadc93c6ad732074aa796b792ca45dab5ac08f28415ace0d8912cac7f539c19c963eaaa7554c1169388ad6335dc047903aab67236c1298f4ca11b2d2c5a6908d2b655916b228afaad5f2becae98afcac2f) (ReplayFast.packedGroup 6 0x1a9c9f080b50bfe17f4b9c8fab2e6956969ef816d1e1a2fac1e68c7507a64d2487388e511661a9cad48b2114ca3c548f09207165a2d0c8f291eb0f16445465b88df255a546c8e290e318a2344c5b08f1d2b4a49643d88a552472425c7c385d31f962ca497c8b3f2c964f0c8f98d9b1d6a35d478d951729962d54663962317e633a460692c89b373d1cac191ad29c6535aad2cb61079a31d49a490e714ca3c548f0920711ca1a9c3c58cb711be438c6288d131e6617fc2fe8a551f5633a484b88e119923f2c7d98bff2b495ceeb0088e511b622cc353878b222a4d3495695a92a364714b9d88df050624f402991c5097a20ec41e93df27b65c7ca0597252842366ca2c573b91c2237c49e828b00a6236c25e87252a2e1c0c7a382472e76515c18c8fa11ce55b4639791aca9c71cbca7152c99fae47eca31920924224dcc964534d91ca236c35396649be7374c186568f9f66337276bc22327113d0e2fd8f431d0a3b5aa2ac5fd28a9548e0b29522a7d320b42fd90faa63f23846648fb3263d547e322951eac17128489456b79fba3d4cb5b4f439e86582ab8fc16f2e3d53562509136ac030af446f83ef05065804786816d27bd5806b0094d527d2237c14196132c7612f41f7893d282a0a2c2a585510a22014cb478df327d2237c14196012c2658ec25e83ef127a53542a5855100a6136c7ad934d1ad2587cb688f312c9a04d470656d186325aa4b684df39f0637cc03d8d9d1b2e03cc07d872f02063d1c09a946705b20b74b26972b2e6e1c0c349902c9be70a0cb09963b07de3a849a6956b1be6438446d564d85b259329a6c2832c2658ec14583ef00a612f4750816d2ad645a4097934d1ba614441f78053097a37cc8b48ef51d9204ec15197251e8e485439793371f0e3bcc9b39078a69b04ec18c8f472e754fa646f828307de4fa4786816d27bd4fa646f83ef27d24f7a80ed1331f124542b9ec445088e529a9f4d4d52c02237c1f785110aa2152c14196132c7612f449e941527d25cf4b478f83051e30ec1458d1502da3a8403d8d9d203a014c6cb8ce902ca2b541e9855518ea144425e83131f424d340298d9719d2059456a83c90aaa31d42a5855107de5d0c21a95b504a6367aba1d72d1e8e42ac8d6823d032e5d0a9a6c8e1117256d4a588fdf0d9a1b447a38703026a1c34a0855b5a1c631448738beb16c2299478a91e1240e29549a490971f962cbc9c78b2b168a4354b2593c317fe302c61095c718b631b478491eb1e3a47cc7eb91fb28de3b3c59a95b52c462fcc9a68c4518ae31a46be92d326d24fdc91a95ff2e8a040cae69587239254245905745833646b2ba1d2c1284d4076145893d0a96154428883ef05b20b74b9d901d21a15d0666c8cdb21061184a53573fa5a64db465b8cbaae7b0f24145893d2e7203947a3813522a2116422f94a6a7d30a0c1f784db1eb64fa4786816d27bd4fa61f793e902da4f7a9f4c3ef05060a2cb0993e92e760f4c02996d11f795cee16c82dd26f95ce617482ef26f95cde11b82331d495c9e34490b0a9ab237c1f784bd127a44a2b5fc2df28cd529e9e788ef04a246b26cfcfdf1b3e085a6cbc8db275a3f7c6cfc10320713f2eb9793652c8d5ad618096b51e61561612994e52b094fa60728f471f0a3a840b681c927d13b7638f8702a16f33a483a51918286509a80bd01720dd46368c691911302236ab68cfa11ba652c47508f871f0b072c8db564d85ba0c7cb26534d8602304c9a654af810252baacdc23d2b355806b0084071f0a375c955855507664a047ab96d0ac0312f47c282cd0aaa0ecc7f3954b2dc53e163c38f852c020fec470882d216e22e42ed805329623e84078956ca16f236c1298f84ac0358047c284bd033642dab00c82d1f0a580415e84bd00a63b74a0a82db01e23f2ab00c8db04a63e127e2d71b1d493e163c38f8507de237aaa6c1652a993e1615e863d00a620b47c28edd097a44a417582db05ce176cb478fcb1f7a3e846e987d5274222e47ad81cb00f623847e296011b3e039c1e483d101ba08f4830572b848e034a76ec72718ea17ecb4784bd0dfe204c87d910b24ee1c3492c8f1f23c24dec9038ad52e5e3b74b3284bd0d9e1b343ea8fa12ada0c4c16e972a9dbb2cd462890e311be33a45ff90e717d62d842a585511a2a1444141828f05164f7c61d816f02da3a8403d969d21d24f442099583196e33649ea92ff046e56947c19389198e33242198fbcae57039c076937c9f0b3e1446f84bd127a44a2b98c23d01b958367d08312a1771f547fe87e921753e1641685fb21f6204c92c8f851ade35c46b9958311bd3e160298f851af235dc6ef94e89f0b20b42fd90fb1026014cb478f84a5bf236c298814d21253e1692c88df11b640e42a58551038a1444ab5828327be05bc750807b1f0a14a426d8f5b25be3ef49468fa11ffa1f543f48f871ee246dc75280c123394b7e16e9389047a03440f8810f25bd4ed646d85312769567638695550df94b7e09a8ea4a4ef56540e292772539460659491812c45542e24d950aae5f3c9c87c9646ab3706948964f859f06367481d568fad1e0fbc46f4fa59ec650f2b49c81d202258e2b92d7252d255a3e31e84bd2d1e0af446f893d2251516646f8135205a372c8a84e9f812246b2b8ed7252bed37ce0b681c9029245a2739cf471d4a4cdc7588f871ce6)) (q (ReplayFast.packedGroup 6 0x5c8444b949d1d62395ca578f892676454c1e283251bca0c5abb3c5552a963fa2b3ac0532cea03dabb2c3112ec73784186576183fa07aa99dc51107de3e2476f916b04324ceabafcf690fbe3e1c9678f852e3d5d767d0830caeb73cc4b9b971aab67539c46d5641a1865cdc81690e9026a59026d3c16d00a612f494e8f330e5e0c3496f8dd91e194b7e079830d1b3a3764b8f515b8162456a925c08124953dd6b94849521860c8418d94aea18b236c1298053097a23848628f75276a053496f8299052e369c6e595b32e3e3a940d7819ca227239488991172b2a4edabaccfd723f55d5e663843319915d562479753863e430aa85c54b2a15566e46d8253038a566aba8c8db038a14a4ba8559b863e0c8418d8f31207240f4294852f27124f3cacd5751843e44baba7c86929f95d361d98f572dc55d2e1d9954b2dc55cde18d83212e6d5d26b1d92b2ae8f145404383bb1e6a0dea992cb612e5e438c6288ffd10965d14663962324122fcc908965b26495d1659b88db2c1255e29b4d0390656539a7ccc8db04a6071402984bd11c23dd414c8297029a56cc9da971f207206747cc81ad1f1e0f24a734d9f82ca49ac0ce55b5a9723a82ba1c78727d1447e389911eabab236c0e2808d275a14bc29488ef24fa08f4aea810f032a44b2aa9d2ad20595cdeb9b9552a0f35734ac354818a5e0f4488652f19d56175c97893a0aa5f3c7cb9750e1848e43829cdc673224d3ef644d8fdca2ff3e848bf4e0da9fa462a80bc7e5202d375e45c9392a36f3e84a5953b98f6e1f6299dd33b2655577e7a995df1d4d5c9646d92631be93dc69c4906105f95cee15e973a9ee7239434f8f72ac374ec4abc964b2c464f0cb0d571d91ca1a7cb6ac89b2e2952be81c94af1d494516457907caad70704ab54ef381024672980d12d11dd58064729101107a20eca5a900cae7718f4b9d548591ca1a9ca42514f9bd6453ab9dd73b2c0223943c584bd260222bca4388df051624f41418ef3238a0fcc2058409081a445c83e95952e5240b410e90391e62012c8a296d52c263c347a3971d1d413bceb0093012e76237c141893d051623943c588af290e12f4779956b1ee212f4b0088e50f165cec98088af290e237c49e82831de60a2cb92960126025cec46f8283127a0a2c472878b115e521c25e83b3250241a4ab592ab1d423aac03d85fb105a40349dc86ad1be65afc8748247047a091437f872f2516154c1d08399236e3e1c6eb8f67026a40f47d083171c1a4e22b92cdcf0bf620b440992592d7e44dcb8f807b20ae43a27b8c05304a6584c7868ea101223f7c0818f4720725ca47b886a71c895c760488fdeadab12f4aca902d2072012cb94821d1e625834457878b1ffa1ec4b6a807b03ce091484595952e520874798821f06220f141e58d9aadab5c7c75092812daa4d3a845c5fb21153bce0e18ef2ad7f086cb5f4dd79f0e02347b38f311d4a012cb0653b9a06643a49dc9038a997012c188530191c24c041f388dea6035cec980960111ca23843c584bd2996375c34f889b290e4f748d78dd311be5cb47a3971d00a612f405a8fdf01225c7c922571da1924f7a6ebc4bd2e76532c980961304a6014cb0088e511c205343c588df050641a4ab58f0d1d4202447ef8f4704365ca49db907b255a1a9c88a5301ac024c0446f828f187624f414588e107ce375cb0088e50f1617ec416881324b23c7c63a971d17d65cec0a690e318a212f465b972511c20f9c0a684bd255a1ec4a8b9583010208747de95a5284e524c9cd5725ae4a23844728d1327ba1a9c59b8b6124295c96b9693092b06103c040821d1f794c06b8b88e49f7b104c7de81e52b2a40ca6ebd73b1bae238498083e711bd375e46f88e12502094c02983cd284202446eb84bd2e4a54ba6ebcdd729014c06b0088e52e2e237c141893d097a5ceca65928107665c74470814d20d255ac75092ab1f7a5694a138fa1292644a441683a1260252c27dec4130896103c81696bf843a560aaeac24d2ba95c76470973b2c0223943c584bd05da0b7cb8e88e12d7e0f9c46f56bfac0223946e7928105de0ba4b9d88df050641a4ab58ea125563aac03d972b2e261ab46f9571d80a6584cb8e96bf103a5aa49f090951f7a205405a85fd1ba6404475686ad1d4202447ef8f4720f20f9c46f507991c2237cb9693dd255a545ab8ec25300a623840a684bd01660f34a10971d063202446e9971f1d4206741ff8dc91b86509c10091bea23f209488f52c98222045c7524df38bf620b46f950178fc23d4c2ce9016a29f377c8a74df3a0224f02a43c8e50d3e521ab92c8e1029a094c02984bd0a9e154c05983cd1fb25c946f9810725925cb2779d71f226d58b66be962d18d14c96b569324a42b401459091e1240e2cb45a18b592c964f0c4708fb3199247948f48f1d19d2593456a972f2af2588cb0dcbf32a3a3034ae391f118b6487c900961aa62f4c5c75250e1a98e50426cbc0912e3d59360b29524a59314ac87e9611034e0672a65cdeb1bbe569288fc899223d366e47794e7047a07aa91cc53504aa46a2b9acdc703c9395e2ce8e57224d5696470814d22915ceeb0088e511b622cc35388df0506546c8e284bd2e7602bcb8f9244ae775cecb0088e511b622cc353878b222a237c1478c3b050624f4145934d255a546c8e28b352b4a237c49e828b11ca) (q (ReplayFast.packedGroup 6 0x203ca338f832222404c2a8854b11b65ca42948253295e50841958d95065e07f4980539591be1c34288927b0dea091c40e959507de12f49ca88df24f6547cba1539580a61e1c7999761101e5d8c80988db2e52516ca57576180a605b40b795950aaa5b8c88897612729547e288959507de155488886ad0d5e37ca93dc8df07de49eca8f80b521924f7aa8fd51f11be0fbc25e9244aa3f237c288951f24f65d2c25e97670c8a1c34381872f00a64b7c1e888df07de5cec6e18495225245642a5845708ba4f3aa8fd27b2e9612f4bb386450e1a1c0c397805325be0f4446f83ef2e76547c93d88df2e76370e1f7849522d6078c0f090aaae9749ec38688df07de12f424a941526865d2cb9d88df092a430c190831b097a0fbca0a975524f61c34bb38dc32e965cec46f849521860c7418d84bd07de5054baa927b0e1a5d9c02987030e5e3b0c18e832106360fbc1e8830122e65c7cb3a94ef0a061424a5380912a12236a761c0f7020a3d1ca7793610aa244a26e1c48b0aa21c0c3978dc3063a014c9b08ec31e624bc40d28da72cbd3b0ea72950911b5370e02984bd1b863a94a72950911b559d67a38ea5011646b26e1d2f122a6370c6d3cdbd03393efe7df916aae9749ec386974b016a441aba5c8df07de5d9c288974b1b4e3e1cb3a93deaa3f0414083951f1e8d59d646f851124f63b04386976700a60fbcb9d84bd02ca191438196750e5e04140838787061a5d8c7d08f471d6a04d4a8f916b1d86154488684a11eb6405c3ec4da780a6237cb9d84bd28420964bb19336ae975d9c46f851124f63b0440e870d2e96014c1f7973b097a0f4c1e483d10f0e3ccc40a80b50bfa548c3b5901125263ab430a87030e5e369c7c390ff1caa5cec46f83ef0a2243fc0b7971f2c765a6c46d93c10e521c7c3ed90b110ca448c34490169cab53548918e551dd24d147a9963b1ed21f6c9e090c49b4f144402983ef097a3e1407e81052a3e3d1cb4a971f1d4253549a2551f826a45ac8a9845f265549ee93d88df07de12f4922561fac3e3a8299bd421266e094408381031e8e04d48b591531c324caabb1d76328cd4bc66e48dc1033943fe6b39173259e43fca588f5b27823e0c0e288da9de70e0c1bd4e1988be386470b845d1e8e3bcc752527b91be1444bb383ef2e7612f4322927b25e2547c978927b11be5d9c0b786450a22014c25e881d1b4e519c18680b51bb2378496f971f2c761cbc03d8d9d0e064cdc123940eaa3f1254a779593218637bc7988f472a3e02d49ea9128a5e305b40b7927b1e6a30ecbb38a651e2a47849038b21165a059456a972f16522d1486a934914aa4e3cb2b8f2d16c2588ca4b8f0923d647b446f90e318a25d2c63a8cb725e25d9c1e883c907a605b40b7927b1e6a30ec5328f1523c2481c5908b2d02ca2b54b978b29168a43549a48a55271e595c7968b612c46525c78491eb23da5cec46f83ef0f0e438c62885112e9631d465b84bd21f62ffc67480b5181647c49b9921f2b8e47ec62d946318da51bc9f6926f0a9611cc27584e92b263454a2c93712e8203bc6ce971f1bb2537c704908d2b0e472459a94e51e615d061e883c92e825cf49059618a4df237c1f784bd092a44a2978cbeb21ce2fcc8f9951d243e571c8fd965b18b6518c6228c6d18ae51bc63493ed1afa32ec97884eb19d234549b652f191be0fbc24a84bd225158666639618a9a73d8ca69527baece299478a91e1240e2c84596816515aa5cbc5948b4521aa4d2452a938f2cae3cb45b09623292e3c248f591ed2e76237c1f7816f02da438c62886450a225d2c63a8053196e49ec2a8854b08e633a4ac9916b1b8e4bc493792f111be0fbcb9d851124f611cc8b595931b8e5d9c32294671bde3d1c7d480b520660b9479882e329d53ea6a338def1e8e014c25e830d1f420fbc0b787870a223ea47ec872f11b64f04a8f8e72a4df2fac86190e71e620c845f991f302024bd4a8f951d243e49bc8b980b52caa47ec66390330e5e518c5ff964128425ad42768da9166a3454ba38c3b2e1d4bc646f83ef2e76144493d847322d6564c6e392f12ece0f241e988df07de5cec288927b08e645acac98dc70a9615443c3974b103a43ec40a80b50bfa404499883d32e76237c1f7816f0a223e1c7cc80e51f0e02d41e483d32e76237c1f7816f0c8a144425e8fa1259e537c6c8963b25ea37bc704823d1d4a4b044778eb111c2383cb918f829b23537c8b98def2e3e4bd403d8ea51b22036a7ccd4b11eb64f0446d8f99038a3d9c7c15331833646b49989276a5e3430c798830122e64bd29e0cf5b116622e47c188e124de58ea998c4571e8d49ee46f83ef097a1254894551fa9ae091cb3a52f582da05bcb8f961fac763c34b0f4fa98a220fbca1080f727ca3e1c0818f47026a454c8278dcb11c240b40e28fa911b549de28883ef1f0a46b4a53971f22e60a4c7a3813508be454aba5c8df0aaa12f47f485552e955d8605982531fb20714a1080cb019e5d8485f576791be0fbc2fd976721924f7abb3c5fb253a1c9c46d976711be0fbcb9d84bd0a2249dcba18f75092a505481957678bf6237c25e85552ece4bd48648fe8a5eb155446f851107de17ec93b91110f164bd47ad951f20663b4cb9d84bd2e264a74b32927b0e261cc446d8f7526625ca4297960b11c220b4afd93c125e21db48088f6327e2) (ReplayFast.packedGroup 6 0x1ec3c588af21d2445c11e905b255a5ca4752932d011a3ce49d6919d1c221fa4a4d838d24fa40047fe855307960e3c83d92931f4240acab690c722694ac693d88e52c02471483e86af0d5a37cab00d27b269e580446d90051642479459b91e916c24ac45f58f1d21ce5cecadd8ad51e42481c5968b4316b2592c9e191f30766237c24a90c3063a3b5425e975525024c5c663956b2c0a344c628952f21c655e465b962317e6547490f91fb1fb6565467491290aa64bfc1d98521010e50fc79c837b070e366a97fcc3b25fe571c62d8c6d240a48249088ebf23ba41d46708cd127da3c0c6348c572cb631127edc4bd11be1254a0a94b321994bfeb0a8fed047a4bfa958d27b269e2394457927b11ca4ac435686af1be54ac693d94b3269e239483e883d0f165c549588df311c94ac695885d70f6e3f6a98bd27b269e580446d88df2c0a5cec25e9239262e49ec9a788e5115e49ec47293e50d5e1ab46f95317892a0ecc940941521860c74ac984472b364b0498b8081021e5654834971328e25aac1cf9128aec75ca4a5753e5a4f623949a7907d109620f4a59878b2e2a3ff43db92b11be54d3e93d88e5269e1abc356959511be58149f288e107ce48e4b9d97632b26111422393171c5a37cca4d5763892a237a9a7d4b30e564a7298bc4450892112c96094e724fa08f497f9316ac0b124c2a782452c094f96a59927b11ca403446d54b3a4f6239446f973b097a02d4a5991c507e20f9c4a988e12202236c2fd8053079a094c9f280f321fa1e2c4578091222e43dc956934f2ec63a9409a92f122ad509609b9424a96702d493d88e5097a17ec02983cd2966094c0798f87266e46dc4038f66aa974ab4b945337879a014c12993e51fb2237c25e88e1266e0a6487e849521dd4cde47095a50632364c82754b3a4f6239446d94b3220220f441d93daa96717ec46f927b11ca236c05a92a7290a4ab445984bd11c20f34029973b29663e8414b88070faa3e1ca108259266d4a9e93d878b11c9566e2258f312afa413a8a2c8e51ec64512aeac6ad201d49ee46f83ef097a49ec922539581ee5d8c7a3551f825e40b28d3c81d2022469a93dd27b2b2a237c1f7973b2a3e125486193952baa1a4c25e950b2b364a9c26d9128abab5754b9d951f11be1254861927b2b2a1444aa582531eea5ca479894e5018e032417a554b82da05bc9ca90e318a23cd461d951f17d62d840b28ad51e42481c78495d514ca3c54b978b2f23d63c748738b2116522d1486a964b278647cc7eb91fb2e76237c24a90c306360c84ae693492a9631d493d88db166a1a9c59f8d1516aa588c5f9951d2b8e316c636946f1d9e29549c791c92b0e427cb218c4518ae31a46be8ce92e7d57569ca954b0f2e547cb9d88df092a430c18d832102ca191493d83ef097a17ec4168813103e433c02095d50e1a1a4c37f872f0e461cc489484db11b656543599039207644848c593b51f0e3a54b4588e0abab17ec24a90c32b2a0fbc28895d52a1614442fd84952b2a0fbc88596410aa244a2aeac8db2e523cc49ea9128a72b547cb9d88df092a430c322816d02de49ec1f793952a3e5cec46f8495218649ec32295d50d2617ec7ad956f11bd3d6e38686ff0e621c8c397971707de12f43c3882d102644a440f90cf0aa2152c02088db06360c840b2959507de144435990391f0644848c593b51eb614a474a88e1271242c411e81ab21fe5d7a9cad3950d2642eab76c69311b6154429796eca177236c12980532a16566c6ba90baa72b014c24a90c302da05bcaca83ef272a1444a85824725be542c288831b064256541f786a70d46387488893db0aa23abcb9b92f51f894b7e46d959b04a65ca485dd61f2d6a45ca87fc0c1225957562fd849521860c6c190831d2eaa56541f785112a164e54123890b2216416c37f88db0e5e40e4b948f312baa1e1c416971f259e43fc85d8f871eb640ea9cad50b0a221254aca83ef2c823dd42a888db0d4e4442a8fd27b097a2074a8f87972a965d0c02993950d261a6c34e88db2022094c4078815016a0f4c96f5395aa3e552c0b6816f2e86014c79a8c3b18a21e5c5b0816524f6237c1f7973b097a14449ca9763061a3764786971f25be367412c9336a72b2b5479092072e86299478a972f165e2c845948b4521aa3c248f5964b23da4d245ff90e318ea2074aca83d31e66205405a8ce90ed6404c52a94ff11b62cdc9c78d1504a64014b94957923925394b1195872666525c5fa96d923ea302ca8e96ad1fae47f462d8c6d28de3b3c9b8551f903a49ec46f951f00a64e54349869b0d3a236c80882530f0e5d8446f927b272a1a7caca83ef0aaa14448885761901e205405a93db07a603cc7578d96a72b237c93d93952a3e014c40e959507de5cec25e85110f0e5d846ca83ef0a225d843c3881d2b2a0f4c7998815016a404c46d82532d365ca4b8f96952e9643fa6cad76328ce36541f7816d02de191428895950d4e1a8c70e911127b615442a58eaf2c3e5d6a6cac8db04a65a6cb9494212e3e3d1c0478eaf1d4a53fc1958d95065e3e0c888852f0a5207f42a58d9b11de242c896574b9e8e4c067c391acaec30f34bb0551faa3e5d0aae5c7872b954e5640e816d24f6565446f83ef2e76091c38686f50a224e5498088df24f6547cba1530180a602cc4898f0d1d5e5a543c38f3329fe)))) (q (q (ReplayFast.packedGroup 6 0x5972a4cc30f128e0c52706c8d91f6a18f470694fd2931383646c863d1f6a3832b7bc82d2ded4f5e9eb90f911b1509e7c3860301e542761d693d2ae5b1a9c88c51af91ca22bca8d5353a6a62362918cb2111b62cdc8029230ab73021c12094b6ad77295453293492d7558be59088db166e4014b1756179992585c47055b79e6256da8e6c1c511b656549d156579e3e4784578964723ae401cb2b8b2123964734adc922aa32b565494e5013a02652fa6c5c8e1096a47dc8a68317061a362c6f794ae9ef3236c4598f790fb23b247d09194a4f70af493d52a7857a49eab9dc5311f0549ee93d88e52e764a9c8e2878b28fd4a9e93d88e52e764a9c3c5971ca54f49ec472973b0d3e237c25e92a721924912974d04f052e4532953c0b511c25cec386927b11ca237c25e92a711b605343c5948725d246bcb96909d284e3e8414c85fb00a6094c7a394e51fb23f7c8278d9f07a63e1c0488eb11f365c7c7a994d50c7a3ba2953d27b11ca5cec44d92a729095cee93d88e511be5cec25e934f219e014c7e5940b2d3e47141f883e707e6254c470910111b623943c98f0d2772539445790c31e6241f488b813504365654aa9569f897a49ec9a790cf00a63f2c472940b2d3e444c9dc973b11be125486183210636564c5f58cb721c6314459091e514ca3c548f09207165a47ac63a8d13266e2ffc46f84bd24f64d3c86780531f962394a05969f22264ee48738beb196e438c6289349200a2c848f28a651e2a47849038b2d23d61e4c63a8d132e763ccca7b8a5519d22b549c78b612e5e595c78e8b292c4647d45a290d517e6592cb2d93c32a3a487cb5691fb18b6518c636946f27da4db465d8d7d18d2315c6228c47187657fc3dd9587290a5b1a99bc30d28425ad4215808f026a05046638d9f2c2a4cdc8598ad5166e30ec5b0972f19d23c74b0d53b991ca22bc3c99381103a4f84a20830d28425c548a28fa11f0e4ee4887569f91c2237c889956b24f623948678fcb2816014c3c9973b097a5a7c88988e111be49ec47290cf1f96502c029934f097a4dfc9f0830d28420a64048971f092a409ab4fcbeb092a584ca0a90c32d3e125486188e100a62394353948520664ab47ba951704065ad485e569f966e5a7c889831b0642237c8718c5111c255ac7e590cf14ca3c5493d934f18ea344cb9d84bd06025694225904f2b0a4c6c7868b6128e20d4461d8cb724295a7e186942105325a7a889d27b11ca236c3538fcb0e4a4a72b38c1350896454a7e5d0cf24f623943c988df2e7602d42fe85ff1f9647141f3895311c2440446d825329ca451445795951f5a445c3ac92ad29525ca4b384fcb8bfe17f405a90cf24f623943c988df2e7612547e5825329ca444c2ff85fd11ca47bc05a825329ca014c24a88e50f2612f447095930892112cacd8f47272a53a49af8fdf0532365c8135113a1860c8418d8f31207204d4ad391131ec64d344704fcb91be49ec9a785ff11ca1e4c46d85fd0d4e3eac4708fb3092a5cecac98449166a439c8678a651e2a47849a48a55212e3f2c63a8bff0bfe23943c985fd0d4e3eac6648cb716423c548f09207165a2ca45a290d514aa47948f58d1318a2438ca428e6b15aa33a49c78b612cae4724b25962323da525c8fa8c0b1842487c8fd94632412484475f91dd20ea338466893ed28de31b462d95c72d5a30ecb6c8087286241e28f7cf63228a3eb43ac94a8a69b413cac950cfa69e17ec93d88e50f26237cb9d84bd1e2220b44098495219e00dc9a686430c8250548e283e721ee238475588af222e1ec4740534da69e5d0cb9d85fb24f623943c9882d1026237c24a90c306420c6c8678037269a40e48f783f121ee41a403d905721d147be9a7974317d62c848f28f1f23c2481c59691eb2e7617ec93d88e50f2620b440994f715aa5cbc5948b4521aa47bc46f90e721c6314463a8d13264e22bc6748cb716c24034b2597452786588c8f98bf32a3a487c8fd94632cb65ab462d8c6d28de4062993d32724f64d3c9a6974317d62c848f28f1f23c2481c59691eb2e7617ec4728793105a204ca7b8ad52e5e2ca45a290d523de237c24a90c321ce438c6288c751a2612f41808bff235e47d46748b61201a592c59b93c32af2302cb118c2117e6487cb2d91fb2d5a316c636946f1d9e52cc65b9018a64f49ec9a7973b11be23840299743092a430c18d8321269a40e42fd88e50f2620b440990cf006e12f4993849521860c6c19090390e5e49c437f9595048e3dd4874956d123e01ec14c9288a64f0c347d08299264e41a49db95e4a0334fb49b68cbb1afa31a462b8c45187640643dd8ffd222e210466d9324a96749ec67488df1a2623846648fb32412484475f91dd20ea33846688cb727d94d3e9a7927b11ca52cca0583cd00a65084ad088af0f1612f405980f7020e237cb9d93951c26125446f4e13826a4cdc46d80910436384c8e283f121ee41f488b90fd299e565495681ec9c2704d405996052b26384c89484590aa6584299bc8e50f164404a4291c52b4d568646f805324f62394a0583cd016603dc08181052c0a5cec25e88e107ce568499b88db0d4e22cc7229153026a4e529a7d34f24f6239446f973b097a5814b0091c507e20fcc4a991012556236cadd934f24f6239445792b0ab7756ec86183b325025d5418e8321063643dc83496bf1d56) (q (ReplayFast.packedGroup 6 0x362c6f4872f1e8e51acb55863d2bce1c0a7f1d437010e44cc9ca88d909d6135c4ab86a71fc60af41dd91891bd23d1c392929d016a0364b5582eb282a1c0a7f1c8b30d4e5c2425a88e10c7a18b47f18d88a86f021c89984eb09ae50da889cf47272a2364a038ea51d4200cc02180db1fb2091c8894dc58c7a36f46e2942f048e1c340f55257a8ee4e5446c863d1f2a46d4123808724ae579a6c5d437231237a481d8ea4a34f15543cf93e8a07735bc6d4903a9de720b47b55133a8ee44cc779869f010e38cc35388db0d5a1abc3cf84eb09ae1374276855512ae579c6b280b105a2013c6d191a72d261d2ca548fd91f425d746c58479019a456a6d1c0b1010e0eec92b8037244a51ac0ed8473020250b46de90429de751dc8998fad1d52579e35388db09d61374276969b1d42501c6db821d285944cea3b9133272a236427584d709ba13b42a585510c7a579c123870d010e4f44779824709da4e5446c870d09ae021c4ab85551c6638dc71c879f09d6137440e900f20225a4c3a594a90de620546d18fa1103a404440a87b911be04bc6c593fb0fa6238425a8f789b471f4444a4ef39de63c34b2a94071b6e1cbc3928da321253bce15e83bb29ae42ac82c8107020a0a247798f70abcf4e5446c89570c7a46d47198e371c721e7c26e8703268657cc39788db29ca579cb49874b2952516c7d093fb11c247dc25a8ea52a764ffaaf3c957272a236431e91b526861c0c39795f311b6539426b83bb057a579a899d133220e091c9ca88d922664a742758e932b6201f4b6e872511b556c6a3b8ea1010e495a889d5f311b5362eb6e910327f6362aaf3c8df092a50fa749d39511b244cc2769407010618f437e870d2a2a237a899d39511b217f49ed929322663b24756947709d613742768e932d36189c46d4e939d423a4c12381db24061c0a749c08724af0eec01b90d0a8ef237ca3b939511b2495c1408eaf09ae13b42a585510aaa3a4ca3b939511b23abc26b84dd09da152c2a889570bfe02d42fe93db1f5a4a4c38182470e1a021c0f593d11d5e3eb4949828122663b24af390ed11b6238410c9113214e56c2749c2c3253a1a7c35786a72baa4a4c46d86ff092a091c04381eb2c7e430a889d15908d6452aa3bd39511b2495c1408d6d1d5e35ac3cf84eb09ba13b42aa895722064cfc967947711c2237c09a91130bfe17f49ed86f721d9444e39288db0e5a18f4a0c872f2226209c74988df0d5e1bc4aea8e47092a3cc48614e93912a441c44b87b929fa1f64749908122f93626af393f30e4a3d62a3bcd6d1ad6440c99f9476a4af0a0427584d72d8f021c1dd9188ab6356c406b5395a72a237c26b84ed284a4e54abb895711be125cae08deb2d8e135c276945901023a9403d92952d8e35bca03925711be0b440198137092e09040c98d8922b5495e03d8ea0ac7f086c10e963f066e0cec7525367a9c24b567528f31052e537a921d34d2369453e84a8ebb1bda378ca6f5689864a539aa4fc241293d3d0e04193aaa72b4e547a188dd051e237a9fdc79f27f556c61db92c09e87255c2aa93951e865b1c27584d709ba13b42a585512b62238425a9689229e1554b4484ed09ba5b1c9ca89571e8656c447084b51de213ac26b92431d9202d444d879f25aa4d9c0a296dd011201f482082bd24ad4d9e46d88b30e4a237c9b384971f0e4084762915d011241049289259007e426a921d295248a237a8a7d14f229602d43cf84b524864b546b4889b007e4f8c46f82e91de2413c1478fc129214f8e01f849f25aa237c810904f2b06111c7a38f3100920ee49f19140a4874a5424f9242a4af3cc492b56898aaa13b426e96c7272a255c7a195b111c212d434f84eb220e504c15e82472d120af47a195b111c212d49f0937f212a237c47084b52a4a4a5480980af25aa236ca2d906b1d495a2624f803f1d221becb44872f11b652fc05792d52dba3d340488145235a032c82154bf91b65b1c26e84ed252a56d4a1594071b6e023c84955b18f3e22bca4788df107a20ec9ed84971de21a7c01f828f051656c494a929f297e02bc39788db012246b4849912f1b7e3d1aad8c69f220e091ca09889b2b62450c7868f47215a4b349714f438d3e17ec4169529236a488c78890451d2212d447088af11be0a3c46e8f43291d56d688195b4a6f712f415e937aa69b192c89b52d581164b526cbc8df092e54da9cac95711be125cae05537aa6e237aacdc8df025a3c2a8f7d50911b548566d79064aa4712f4a915585a5da089411488eeab4b4f8418650bda53246d2ad9c03921a15b1eb63828311bd41261dc8f47215659548248725095e56ca813c7210e5a42c28a1c69f220e504c1239142a0fb12f483e561bae1212d4314917cad8f255c9615337896e4dea876c62925b1540e6638cbd199a540c67190ecae775cec472511390261ecc3ef5553848e1c34a5b88d8a2cb1a54af3543791ba50dc8b252f996524ec45a292f8a22f091caca86fca0fb49eca9188d8ace70a3c1bd5147a09e3a9481c9146a38f3c7c8f08af12c8e2cac8e396732cad4ee61ff83fd25555a7e670936ba0ea4daaa05c8d90c7a4cba7e5c3af2dc5433e3258fe6a69f022403e93a8acdb472cb3653c7966e4f1a701ce0319b159ae048966aa27b44f446c4ee980f65092a6aca6526924f227cdc8df07ce413c979565d98d2) (ReplayFast.packedGroup 6 0x530e9ca88d90c7a13ac26b84dd09da255ca6195b71c6a3aac71b85fd1eb2504c39294e3280e440c9fc8049272a236431e81031ae635c4a6195b71d5613b426e84d70bfa504c71a8e371eb21c94a7194072206236c3979033220e46d43cf854b0aa2255c798803b2282512478690490092040c46d8089018a443c7c3912f01ea5d4410c93e107924e32824c1eb281a086410f83b92092539c8308dd31c16564aa24d0ab289246b29fcce931af24fe4750804f1b4a11e49124da5a12a36946bc93e12b4a37847f14da59e62489423990c2a7f35a5413f88de9eeb12d414c830ca9874e5446c863d0aaa1e7c27584d709ba13b44ab8ea90bfe51449f9903311b6538cb4d94071d42440cb2a8e932986237c1418f74a98701249c0876d27c22374a618087280a46246e99498acab09ecb4a55b7a72a236431e84d709ba13b4adb810101025954a8493f91b495956a7195f30e4a091cb2a90aaab6f1e7cadb8f6327e2362c6288b61272a2b546d18ae911b243e431e855514aa46d45329349271e4a9c5ff8f21240e2bc4b238b2f16562d1486a964b292e302c9b98f0923d647b48f8921f0f3e135c26e84ed18ea255c46e8c3b21c6226cae391fd11be32dcb5d8c5b28c64dbc6368c4528de315c9f68c691afa32ec6699323241e4c7c8718c5115d243e49a4938f254e4dbc6228c5718d235f44578bff19b2336c7d995012c2a218c2328e3b1dca0124674950327ee48d491992310c5a53d415e8f311b6d4c7e98f8cc719d241d47f28ebf2c663c0466e923d27ee48d488994e12e521c949c85113abfe12d446f934914aa2ffc999923324621c9415e84951e6254ecb2a94df02065ce4889531f999a33748518fe51d7e58cc6748f00ab6f31445b0939515aa368c57488d921f218f42aa8a55236a29949a4938f254e2ffc790920715e2591c5978b2b168a4354b25949718164dcc78491eb23da47c490f8c7511c23324adb88db166a5c049b796ad18b6480498f939511b256dc46d95090e4a4a74af9824711c212d426b84dd09da255c04393d111be50c4974531f91ba30ec8718c4518da237c65b8c5728de48147d98c6927da48246be8cd11976338498f90a31fca3afcb198ce91e01538e6bb8d751ade236c98d94af29c640ea889c42b22b136de1e99452a65f438c61e55b791be501c27684eb272a23646d1863d0aaa5a6c47084b5199231445b08ad515d243e452a91b514ca4d249c792a717fe3c849038af12c8e2cbc5958b4521aa592ca4b8c0b26e63c248f591ed23e2487c3cf84dd18ea255c8358fb325d235ccadb895709ba238425a906b25d201249ca88d90c7a040c6b9940709da13acb4d9103236a1e7c26b854b0aa24cbc043948d1b6e3c3475091131d4600cc8ad83d3079239b49238247047a1c0c960872f229a40747d0888121494cbe26e895711c23ecc6648c5116c24e5456a8da315d2236487c863d0aaa29548da8a6526924e3c9538bff1e42481c5789647165e2cac5a290d52c96525c60593731e1247ac8f691f1243e1e7c63a88dd1876438cae391fd18b631b4a378ecf24124cbc38696bb26de311462b8c691afa4b4c6688ce911c23ecc67090751fca3afcb198f0124824c7a997ccc911c23ecc46e90e316c22b5446c90f90c7a29548da8a65271e4a9c5ff8f21240e2bc4b238b2f16562d1486a964b292e302c9b98c3b2b8e316c6368f0923d647b48f8921f23fa31d4a378ecf241241ac99995f3166e48b49b78c4519d2315c6348d7d25a6334491d93f7246a48cc918932f2e3556de5f595832b6e2fcc1dd887710f6596c46e8c3b291e5ab48718c452d76316c8fe8cb72bfe518c9048ce9196e237c91b8c6f294651bc6be93ed19763344666932319ba41d47808fe52c663afaadbc1031ae623847d9910319922d8487c8a5526924e3c9538bff1e42481c5789647165e2cac5a290d52c96525c60593731e1247ac8f691f1243e31d45f59583092a00ec8388bf324b20eec1e9965b11ba30ec40996ad21c63114adb8c5b23fa31b462b824728de31a4af98ecf1afa33a459b920925a648b466895ff2ddd56de05a8f132b6e54f2974d2e911c15c6e46e889b103a4fc47ee88e120d63ac425a92e9a5d23a929c8d391046a5c6c46f4e9391b640e4752902d1b7a50b29ffc21b1b6e40e27a5c6ad1e9554ee46f8ea505163df27bcc69f249d50be01d810301a94a9e8e396229b474e5446c8da3254e23726dad39d27ad5a3eb199503247a5a3c7804d8991be0a0c7854da3a72a236427584d70776021c46f828f254e4622736ce6f1cda37128c8c8e11d4a413c8c850a5a14a03f26c5cdc509ae3e24ac45133848e021c0f34db79ae6501c3cf8eaf0ed63c34750911300664d7ca48515b8066010c239847122b537166e284d72b113f8ea6f83110092013c75282931d4151de1809140a4af094ca724da58e1a57cc6d2870d0d3e57cc927872f225d50de46f828f29dd37169ca88d909ae13742768dc5286e495ca3b84eb09ba13b47f188db2d3636dc7f19437226651dc6c54db79b6e3a840278da31b124f846f68de3293136266db8f0d272a2364a0984ed09d6236cb4d8087272a236426b84dd0c7a3624a0391131d424f846d14dc5810e37126dbc4dd09da501c6db8db52859362672382471c35362e05a8087272a236427584d709ba13b41dd94312312))) (q (ReplayFast.packedGroup 6 0x143ca425265a9264992736c4071ead570e75090f72b85456e46f828520a14e461468ee322cd444e47182cd25a148f6472850f07d25cea6dbd1750112034a918c8e10a620fa48355385a70a3a92772c0b326f94c7e87b943eab4b5654ad250d5915e52244bf91189bc335f4b65d6cb18d5569627891189b4b15549c6c2cd20654bdeaca869f25ed4a463219290a5274a4c46c514f91be3a94827914e9ff71c947fd5049a92622e47fa88daa8933bc4ae05141a4f62362819c33f1f95512e46f849720513d0e7a38f431d493e2e10f845d1f154bde12092f6ab3307340e79102abb33c7caec53998a424e629c7d38f2b322362b38c8df2a2e24f4b385699ad322392a49d49311762382a55d4ab1de20bd2adbd0051cce236a722c5111c8a2392852cea30b464a9281fd4c3207d3b6e76d8afb240e3c8456b8ad5125a2bf28ccc1090c11471e46c867703793dc615e8f70a02f405c46c501d8c824072b74d6e911c959b6b369656a1db38c4876574d85765d32b5ac3052d695adeb5b88dca78b4f148e354d39c62534a953d3c5254d41f683e88e2ad075a0c47253a1a742238a7d2ce371f494cde99b88e2a07735dc81d5523aa46238a899c70d2265593625b964cace359c446f5755857a5d52aa6d54d11c554b61df952ca23721ac88d55fd8f1257f27e9c8e51fa646628c7d18f11b54d9e44988e4a0c70d1483151b1857246c27a5c6471e954dee9bd88e29fa3236c7e89192a84f1cbca13511f90ce447aab5c3f32ad55d761e9975ca4f30b3c93c569b83865a6aa5cc2d1297147e620091f8a95338cca5452c5a58a318ab97d72f29595226a4488e4a01338cc71c88e5115e40229fccd731ade4f5a89dcd791aea4f5a8b6c81b22d95ae6b5c88dc9b1f45446c7913aac5f3ad481490211d4e4ab473454e391be04dc25490b2a00f238c7f389292251555e24a8ed4a4773c0c6348c6b21c630f491a5503a6523d228d3d1a711b957c67789382a7ff21a4858572dae5a23926e2ce8d1d4d58f6a518f02abb35764b1e509585164192b8ad71511c9452645787deab3b4a4cace55db99ba344caed514d91c245344929148ad27539c28d8edea29f0a34b3752c598ca3af4962533582ca23626c7cd8f2669475646e828f24d1469e1409188aca7104c09984111d7636bc9e650eba1d6594c087904ea8c3237c1f392c11f3948fe080923ea73302140f44faf893e3e9a6e9c1c529ce07b26c5cf47044e4f3ab2ac6ff12fa1bea9cfd2ab273e3a82ab3d56711b551eea3d8ea0a0c701f4b6e557f892a55fa920cd1325a649049b651b1853246c2b63cc5d2402518c90492111d7e477483a8ce119a24fb4a3795d59e5631ba9cad2ad0a2a4472af3d64721f252b2b1ecae911b22b5487c963ca80f12b425993ce9b471fb43f888f0a987135c27694c30d3e1a9c46d8da31aca35b4a0395e72941368ea6186af09d6135c2aa8da3016a3c349ca95d511ba5b1c14288dea72b13b426e84d729861a7c353939511b218f446d8da3016a418c4ab84eb1e1a5a6c88196551d2601246b888871b160c8401d88dd1ba611ac8618faf05ed374e7f194df1e66374c92c9398a94341dc98d4da389da530c34f84eb0d4e236cb4d9103110e4e5446c863d09ae13744ab8da308f211aca50847909da530c27586a711b65a6c35693db1d5e489475054a1a0c6528427684dd09ae4e5446c863d29861a7c35388db20c61e7c275855527c2510492d9461234e516c74954a19b16489446e8ea12caa3a4c02483210076430c7d782f69b4713b4a61869f09d61a9c46d969b22064d245b08b37272a23646d190f915aa3c845748af12c8e55e4b118bff240e2cbc9d8964b292e302c9b98f0923d647b48f8921f200a2c8435686af1106221c43f879f09ae13742aa8c7512ae52842ff85fb27b6295453296bb1d5e581c9b78ea1188e5ab40278c5d240247547578ea1009e440c8a79693212947568ea84ed29861a7c27586a711b65a6c35686af110e1e7c26b969311ba021c6e28edf043a4ffa8eacbeb21ce362c01b91d511ba30ec63794a32be233a4a378d7d197a3b3c9698cd3241e540ca70923b1e8e33247ec937d0eb20f4c92c935f25ca1f5473e9556a94313b4a61869f09d61a9c46d969b22061ab4357939511b218f426b84dd0aaa255c83194a129861a9c46d8049200e4f848d3945aa00f255c27584ed29861a7c35388db2d3642544438d8b11ba440c9ca88d90c7a135c26e900720ae376ca718d71064250bc7f192591e65401e5b094c30d4e2cdc34f939511b2368c87c8ad51e422ba4578964711b655e4b118bff240e2cbc9d8964b292e302c9b988871b1630ecae38f0923d647b48f8921f17d62fccb2d8c4518ba480446e84ed09d65a6c88188830c7a1e7c26e855518ea299478a91d7200e58bcaff923718de528ca378d7d1d9e4b4c9fc82471c8e1bfc3978c5121c648d49fb8cbd19a6483c9b3810328b60c841e9960d21494d9e9b38ce92a054fe6a6184ed0d3e13ac35388db2d36440c3cf84d709ba15544ab93f911b6489401b84732b6e538c6b78d7128b6410c1e9944aa7f33a84b2a94e328b60f4c9fc8812a9433a4c8a7900f21293ebe6e992591f5d555e77d955720815a4eb4994a12951425688190952b6e5a5423992251d414fe692c942ea9c7236c7498d75295d56de84a831b2185) (q (ReplayFast.packedGroup 6 0x45ac0fa824511c638148d6910d2d494d8e6b58d630f16513cb1d807b23661364a0788d909c213bc04886ad26c63d2ca4e8f891dbe3ac4b4e821d03ea3a4c12291ad203a041c471848d221a539aa08d24924ab41149ed92552db75c24842510d87a212ec88657419ad6358c46e963b00f646cc27788df208a41f2937cd6b1ac63e1446e878b115e17fcb1d807b1f8646cc27790c511be49bc82288032e8241f4b6d526f9f0a23743c588af1d5617fc7b1944f1ad6358cb1d807b1f8646cc26c88df281e2364862926f11be503c46c86a71d563d8c3c587250c5a5044af58f891bae1d6496c55eb91be503c46c86a71d563d8c3c588e30c7a50447c492d92bd64ca415e866b2e124212ba0ce3f1c7653d2937d27b11c53f0e7c288dd0f1622bc75585ff1ec6513c86288db0d4e3f0c95688df281e236493797411d5617fc7b18f8511ba1e2c46d8fc3255a22bca2788df281e236493d88e2ae831c944718f930c7a18b4a0885d31f124b64af593290cd65c2415e9084a4df200c7c288dd0f1622bc75585ff1ec6513c46d8fc3255a237ca0788d9218a3e4c2e996db24f6238ab6dd0451d563d8c3c58fc3255a513c46f940f11b2226444b87250c7a446ca088f891e963a043f087e3210a5c24b6d54119ad6358cb1d807b282257ca7c2d0631ac635a479a80b51f0a3e1c7c9540f9ad6358cb1d8ee8a18b530c47153459b9640b2b47c8df196e32ec99190751fca5a3c75f5193846a464a9e0d65f1b1d528e91b94a2ab874a540a595c29cab4a54ae1501da03a597e6f5916a9b4f3a947a380431fb1529ea61971c9d871cbc94e4dc3a4f62372bb3c7171d7149fe93f9129252e5c2496e4fff8f123ffa7d2ce391f463e92badc82d10295d2e020803f22413f4e7e988e49b2b3c347a3808328d55b2e61e92372d9552f61f382d504fe52f289ac64522695d863d488e4ae77239428883e9038a5cea917c51520e6530c1fd8500a077236c789931b2076091c397863d0e055726ae48bff245d3f161d996e2a8db0f04124946ca7433abc9d051a7a34e2372893d3f92a2258a28eac8dd077647527b3c5c11ecd46e646f8d6b050646e2805d00b1d624cf2892d125224d4176120905ca5eb43dc95a573791ca3dcc4c995a8a5bf3d8c4724f7d91be0a3c24a83e71f7e3df4798958aa17702d437d4e4f9c9e39347a4575f8dd2088446d50ff91ca1e2ca4356e991c6239446f83ef2dd155be47182bd25a13f4e1fd8fd2a7cb125c9f24f5b97fe439c8fa569fa7da5a7aaebc72b116e21acaeb4f679ece5bc28d3c3bb234d5906081804901fd5a2eb84866a9d2b0c9cb4453b59f223eaab9fc103007203727b3cef1208145c683f91711de239aaa76c10129d9437601f849f07660b1486e51b79f5a42f2978cae921f24cb29bdd2f92c9553c6a7892429f0715544095073a0e6255c7c1554d91c655344ab937a9c5b12b425988eea04b237c1f39024a7cb0fbca2455d9abb2472297fd1c52926137c9b34fdb80aa0c4298bc75928354c5653293492629431e470829708924532815c51107d2466a8f8d1f117fe302a977d2ef206541ee3139724a003014c25e830ca4fb238c25e915ca3af3c7c8eb4e1191c6127c89b550faa1e588a9d6cda901f94cb65789646a2e70b0c8b9505b8a425ca2940c2c7285136de46e8ff7104236da958cdb31e8e379c8b353d981aa43749ec4ed99f12061c76c55bb915e1e2c44a56018c7a192ca9288d8ac2305a4a9256d7a2ea4ea4b6b54cf849e5a8a87ed0af2071384e46e87871fed56865a18b58a64b2bec57e867f0d0a23c28e7cb21200a473aaf2c3bb11ba49643c98812aa9b238c25e82bd2a9947ce02581a10339435686a88e4a6e72ffca4b8c0b23e24dcc7eb95c718b64804a31920918da51bc9f68cd119c241d47f28f252c663c0466e8ccd197635f463491f318ad536614c94d8a76f238c25a93b69ff3238c1668ff89d13176c4168e88a76f0b347f34fd391ca14c47e9569584fa5a52ab6c4bb2ad94a26631838118c9532e79884c129964e12ab6c52f2219469e46e80870a2a469a938c8e50d5a46ba8f9cbf323e552ce408898f101d4c7e8e291af263d40669149005245547ceb2d8c44a20b236409b9104ae8b4ab42889714a4cf0eec01f9266a01b125425e848aa64f237428b838722cd41e67b190d49c8709fcb4a4e419c8238f472188b92bbd5b663c5878f2d315c9e7b79726a8e751cc47155bd825256f2971d709200d543615e950ca59b31448718c5718da31a4a378d7d2c2f3b3cb0b50a7a14e114422a93cea1b34ab4979559f95fa2bec5a58b4d2b3e1bbc86c4e8b9d162382856c1452295450e8d788e0a63f4a1c47053d391be4f4c24a803701064c7ab4fccd124165a7a7c0c4951f0144964bb91249e9b17ec94e551991ca452ca499518a97f35dc7a14db18e4a36c2869cd771af20af47988297096a537a731d1931cc6434ab6bcef12dad421647184952109404e95685210a2223743c99714a6ff38bc80892909f831d5c3f587dea7c716843398f48a30b218c8c2515d91c6440c7f35111a2221e8c7794ec5838a40b2779c5db11723bca878c49511c555a604480872ad2443a9ecd3d921e24a32b52d6a5279d37fe7048dfea2fb442475892c4a10323640b296fcab63237c14684492b255bbe7b191aea29f40a48a7571ba55a) (ReplayFast.packedGroup 6 0x238c1f794c31f0a22bc353862d0e4a3b4c6cb88e3298649226cbc8e32986365cb8490849da7236424b8ed325c64a5c77092dd0cd6392c77b85a7243217f43cf93f10e063d8c73c8e9b1cee42849ad86c1252a3abc96c4d978c7a1c9431693af115e365c47183ef29863e1445785fd0bfe3d8c74593171d1a3ab474c927c9b2f39dc41d883d27b55bce9d788e307de530c7c288af11b65a847c986a70c5a1c942e9908f0bfe1e7cb798f632d7a365c73d863d2836238ca619248a837506c73b84bd1d323f9aa0dcf8511c65af41f794c32e1212548944e99a2825c7c14288dc9cf71c9431688d9092e3b4c97192971dc24b743358ef71cf6169c38192190d723a6c8504d979f0a238c9d796bd0f3e236c2ff96a12de64ab47b18f930ba61c9431683ef298622bc6cb8f8511c64ebcb5e88af11b61a9c847879f0bfe5a84b798e99255a3d8c7c985d30c5a0fbca618e8d0eae506c3ab862d0d4e0fbc71c8ead2c3643b47c4915310c2216ca0c886910d610ac7db83d31f8253f4af9541ba836495424a8eee9b2f236424b8ed325c64a5c73b8d97203651c2746cf8511c65af43cf85ff2de64ab47b186a707de530c74693171c7243b47c48f0aa62f17fc9ed9317208a4e849ed56bd8bfe41148818fa52d793a36316863d26521c94335970911c6530c84253af915e1e7c9d78e8d1dfe17f42ff8f631de2238c1f794c31f0a02d488d941f22063814a0f88af0f3e3a342fe85ff1ec6238ca618f85016a5c848058eaf0eb21daca5495b525ca237446c932925de18f440a877723cd402e4718f85220617f42ff8f630f3e3bc41f788af016a4f6c7d6961b21da18a49f894d10f9a3e24a6287b51f26454c8b5846310c6119446e849708da402c46c8ebb1eee3cd4abd8ec4ae4317f42ff8f6311c622bcb908e390d5a43b4a688f8928895c8647183ef29863e14a0f9103219e22bc3cf8e8d0bfa17fc7b180b527b640447578759295256d497288dd11b24ca4977960b23ce2052702d1491ed23e843ac8f8727b63eb494c90ed0c524fc4a688f8922a645ac7028493092e2364b908f772266537c7db915d1bee0f44b5291ad0e5e066c38182470c9a374c33592e7211e21a475390471d3253f4a32916ca267125c46c84931c0a5c2425e84bb2d4a46b4397866b0c9a1c0a8f3c8d91de249643bc91e720dd507e457879f1d1a17f42ff8f631de2238c1f794c31f0a3ab46b693db20221d64a5492e511ba143c6cb88d90c7a4ca40e4941f025e1284899906f0ef24e3440a5183838a5ca27dbc30d009e3eda6cbcd972b694ebe413882b1dfe17f42ff8f6311c60fbca618f85092a1df415e877b275e3abc3ac94a911ba143cac095891f124214a399183252a217c42e88d929fa3e7a9d7c8e30bfa17fc7b18ef1115e4f6c7d694d11e163e247a54eff8bfa17fc7b1879f1de2238c1f794c31f0a22bc05a8495057a430c190831b1dfe0f4c9d794d1278e3c2ca778f891e8e39f475787590fb23e1c07d804f06123a846dc848a9cfb3d2c9ed4eff9dfe3bc447182bd092a430c190879f1f0a49643fe82f5006e39f4778849507de1ebc46e850f27a539f68a48fa10eb24f6c7568fb69dff3bc447182bd092a430c18d832107de530ca86879f0bfe17f47c288af016a3bfc9e395950d3e1a9c7d688db1cfa144481c97632e52205476281df22be3f141d9812f09c251ac85f4eff915e1e7c74685fd0bfe3d8c77883ef22923da43ac93db1f5a534477f8f0b29de1d447c48ea52436534c7598efaa75f565434f86a71f5a236c757851120725d8cb948ec522be04bc9d78fd8a78f12547b18ef107de4fc4a6887b511ba0eec9e94fb79d42406ca3d53d391ba53bcac093d3267a459a8f3c8dd0a1e091c3868087247e4e448c48d8d09e6479a6d1c7130e1642c46d188dd075e0cfc0438fb6a2833b4c8a055bb87f2507aa68d2ad29a256ec46e5703ae064f1aa14c28f28513e1646f8f8511ba17ec3c588af1d5617fc7b1944f1f8635ac6b1963b00f646cc26c940f11b255e427780b524de0f4ca2d88e3218a3aac7b188e328b635ac6b1963b00f646cc26c972909de02447d295fd1de243c4832950b057a5d548ac83b92186386418d8d9b04ae59d2832d45b11c643c4a8582bd22b241948618e19291656fc12b9388a18b3eb49ed86291e963e2476f9039092a4072937cd6b1ac63e1446e878b115e3aac2ff8f63289e58ec03d8fc323661364a0788d92e5255e4937834909c213bc40a8821103a43142ff8f630d5a40ec47190f10c523d2cac18f89203943169ed87591f4a1ebc8a4566b80a659aaabcc8df1f0a23748718c5118763c7c8f092070bf64d245328a55212e579c597878b115e3aac2ff8f63289e2c8497c8f0923d63f0c9378b372af23cb48f69005218a5d0498a91c92456525c8f88fd723f62ba46b58d632c7601ec8d9834918ea136427080911652503cb9488d915aa43e48e78bf52a3a571c62d8c6d28de3b3ca088b37200a3b243149131202208745f58ce924922d849998bff25f9504605a88af218a3e142fd85ff1f8649bc40187ff282235ac6b188dd0f163aac7b1944f2c7601ec8d984d9281e236431e84e101221ab47a58f8921c21c0c397909326c635ac6b188dd0f163aac7b1944f2c7601ec8d984d909c213bc04887e72a0a3a0483f8f4b1de23e2476f91532d3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c17c4efb8e5618f4af14e8f998e4b1a73ad11703c9517677896b8aa9758dc9ab8f26aa3323841f396f3209e3a940a2923120d65464ae895950d3e552ab1fd63f28b943f610e904f21f9495639786fea99b237c1f39592a2af237c24b81372b26455c8e283e7255a522447055c5ab2a1cbc37d4f1f9e3e591cae294cd23ad4b3661d88dd188a317490092cca8334084a9d53ef8d264fbaaa1cf852a854c5e294852f2711451e33b9146a51b00ec9464f77acfa5504b1193b3a00a3fba7d1cfa3291154a6b2393651e29497e40d8816a39358d49b291c8a06b1484a64535587fa0a649aa510591c212d48a656f580a61992b69c7e52da65bd28bdc8e52b3248f2b3dc6492cf54da69568e12ad135a241979038ad135a249b450f3a1e64ca2a56cf532ae13b3680c93b0a0db440c8368ea0a6bb093c112808f225d48be29881c5245d3fbe59a9634adcf238c24f96e6a9cf23bca738feea85712dc6cf4e61a2a224f48a94e819f0a1a9c37d53cdab023efc9e64ecb91b62cdc8028b3f2e2142565b088d915aa542487c8f21265a48ca78acf152c8e5714a6696cea3e344cc57895c525e22b5cb67537b9e4e58dc87c8ad6a3cb47949bd4fb7a3a240648f58d971f6d48ce8e8901923d64ec47db5097a266425aae3cc232b8d5ab661196aca43f308c90f50d7a1ae48caa4bd49723e1579ea4b8c0ca7874f0c8f85563a7863032796cb571e59588e5ab96229db73b6c59653159db62cba784cedb1e11481e9038b2ca033481c59751d1a40e3c229c7d38f23a147269c791c89e4f4e3c5954f1f9e3e3c9a8f0cf1f23c13c5678a8f269efb0af47be53c5a78a4062ab4ce2f2ad142960b88702ad7b0b64b5e5079a0f2239297ad2f511c55bbeb7788e4a01b0af48065391a7222372a5ad4b5214959b69e2966ca1db38e48764fa58c7a1c8438587069f8b0aec7e256ffadfe238ab08d61111c540ae81588e4abcb0eccaf24f8b8a323e2a8c2d18511c14dfe718937ea3771e348dd505581764152719ce331f4954cea9988e4a0e741cc47251b99ace46e2ad2d1c52b495936b2688e2a2431e043bf9120ae5f295478f91e1240e2d84ac4972f262a5254aa688e4ae5f236456a972f2ac61a4c39385fb253956265b08f1f23c2481c53295892692579c84a95631d961a4cb258e81271e4fbc56b53159e3e47849038f1d17d62ba457895e7212a2d84ab18ecb0d26592c9f78e8111b24c5401f8241244656e446e88e31cc2192c323942b03c643441d9935d1d9939863499664a6bb4d748084f459e8a3f72ab1d0952ac5525634f94950c7a3c7c8f0920716c22954b8b93ef2b123984af39562a92b525478f94aca92b2b5c790920716c23c745f590951d96592ca4a8e8122f602d439288d904821a7c94f910511bd45ee8bd872511b240d446e878b24be1a7c91188dd113617eca94881d0e021b0c9d9517b95ae29949a48a55271d4dee8f5937aaac73b2ca4a964a9f6f592c765537ba6f63b2aa4acb2f27613d3646d8b37200a47a2899cf1523c1407646e8f3923a93a065978b2b2b453c765b08f1d1d023c2484a8e6123d62cb4590901d22661c9c3498f4ca2673c7ca56501d94ca3c54a8494ac9d03481c78f91e09d5b236c59b90052b41365e46d8b3521ca5682aadc10101060372a62c28b2185398659b88db1e1240148f450959e122cbc8f5558994ca4d2484b548f9e8e0372892d12511b15bce47083e7218d4d9e956851126cd3b4eafd95dea66b49ec99a57038c8e43328e5d1cb2e0541561a09054a9f753ec46c56bd9e620b847df4f8591be17ec7c253af8c7a192c95a88d89f0b3e1447193af2d7a22bc76985fd0bfe1e7c7b196f311ba143ca478ea31f5a43b47c49588a91f1d64a1e880325c95bce45788e3275e3e14b5e8ed3016a5bcc2fe85ff1ec63acc1f7948f0a220714b9490951cc2531405a88af1f0a238c9d796bd2de63b4c2fe85ff1ec6523c28883ef1d660714b9490951cc2556c46c863d0fce530c3cf8d97051a3ab440192e51d023da47d087590d5a43b43148f871f1240748a99133292953160438f47283a3a92756cf6307de50f440a8ea31f5a0f4c75690ed0c523e248a984631bca53147db5095a4b22074ac184952129398605a88af1f0a238c9d796bd2de63b4c2fe85ff1ec6523c28881c52e521f9c1f7879f1d6639a48bb887f01123984a8294250fb20f4c46c875928b63a8c75290ed0c523e2424a901c9b2f201c400903311ba1f9ca8291769da7238ca61924911c612546638ed314ca3c548f092072692295484b95e7165e4ec478491eb166e365c56a938f2ac63cb48f688d90c7a43e42ff85fd1ec61e7cb7993af11c60fbca618f8518a222bc8bd8f771c723abc3ac943d27f64c5ca0c880b10061ffc92a8ae919d239d463a91490faa3a3c80c8efb1d6219cc2f0921727e21a7c37a887f1df24104a0b8ec721514fc65f58f6327e2534465b90b91b723a84a1488dd1876438c3f49373263658527bbcf6307de530c7518fad21da18a47bb94d11f123b148a8821d28725314894517b91c60fbca619022a17342e48a88ec5043a50e26cbc5ff0bfa1e7cb7988e307de530c7c288af092e4b8c6cb917b252a408a8bdc4971ec60fbc7578ea31f5a43b431493f129a23e248bd915b20a2454446e827f2872226c6b790391d89365ea6192d09da7) (ReplayFast.packedGroup 6 0x301c62896ad21c65a7a966c55518ea295446f88d921f22b545f59417278630ec7eb88df282e30ec5f591d716c22ffc90b90e72ac25b3496693131d163a74b04923114ca40dab63c8df24922382b4fcc5b23fa31b4a31946f2d3d40de96d92a69d172c847bb4f23a94635f28f7c7871fb93bde46c90f916c22b5477b91ef2d7539ee6b18e7b11bd50269be94091e8d39eea61924911c1358e0b48ad51e4223640b792f1203243e45b08ae91b0636046c28d671aca3aa46b1864b11ca39ec7ca95f314ca236c9d892332c963c8c38186fd14aa3bdc3979349254e525c5fa95e729a22ffc9b794e5180e5ab4745879f11c212d481b8807079a4fc483694272eca3a947d087d52926237c8a1906aa06f314456a88d921f231d44708c5b240233245328a5526924a9c9b78d1311be32dc7d99463241240dc61e8c4519d25b1a81bc8e11f6631d466490e318da51bc9f68cd119c233a49b5509d851e0bfa791cb6102d223640b78ad51e424bc480c88e51cf657cc9d8964b24661a7c574864b1f2a2994b6790f92c6e2c847bb949711b6401459b96352b0e2fd4af394d11d52360c6c08d7f1b0a3c8c5f5909f2b925ab447295f311b61a7c8028b61166e3e5453296cf21f22c84b1a9587213a2fac65b88df1a26439c81b83cd18a231d48718c5b23f6518c52a9349282e435c61d8c4719d259a281bc8df242e23947d695f311b61a7c8028b61166e3e5453296cf21f22c84b1a9587213a32dc35695951a2640dc47295f311b63e547ec88df10763d1cb9492ad1f4540de62890e318b647ec4708fb31992439c5f5869f200a2c845328a552692505c86b8c3b188e33a481b509d996e237c68988dd187a42746228c7518ba575490092052bfe5972791c8df02d223644728e7b2be61a7c3258f9511b63aa47d687ab2b2a360c6c08d7f0ed63c8c081810124b654649c8914710761dacafe5147877623729c8c16911b223943258e7b1f2a57cc46d95951d523eb434f88df1afe36046c187ab0ed63c8c92d8d85107657f49c8551991be1a7c7548fad0f561ab4357959511b22384b7984b51b4e546475a813520b621e473f914711ba4944aa794fb0fce3bf477c92210c354e4646e80870a42416c9588f47051a4e5c6f18314a4b71dac3d583d3079a4d7c40a881d24b62374290905b1e8e5bcc9c888af0eb21f7a81bd237294631bc78192052d3d5bce47084b52de539ee0b48ad511b205bc5b08d831afe3aa43868e7b206e30ec46e8f2125e2406459092f92c96479459490f915d2475c7bb949711ca1a9c46d9005166e58d4ac38bf52bce53447d686ad0d5e438c65b88df200a2c848eb96352b0e2fd45ff936f24fa301c62296ad18ba47f4636924121c6401452a88e51a2637cc3a593fb14ca4d24b038c51246e48d46749616a48357fca518f0319d249047ea8c51246939ee6bf8d8302d2236481b8e7aacbb33a4b34561798de31a47ea8f032c2d59a665b88df294648dc6be8c6f197659a273dc8df1cf63614b2e8e99092a44a274cd14311bd59765b0816911b21c34590816f15aa3c849788b2921f22ba452a91d71eee192c8da96bb17ea2ffc603901925f2592caf3936f2d5a30ec6228c5d23ca525ca6888dd196e49f446f8e7b1a26360c6c08d851d5211cc23d8ce92cba344c47291b511ba30ec65b927d1d3250ec08088e511ba1e4c46f974517ea2ffc603936f2d5a30ec65b927d236a344cbb2943b1e8e040ca8b9615198e48249b58ce119a23a349f6565d91c233247d9920918a24dac8718c5719c231b4b2e4e99987623741cc8e989d1f33a49248e8ea28747141f391429cf72d840b48ad51e4223640b792f120321c3459092f92c96479459490f915d2475c7bb94970c9646d4b5d8bf52bce53446c18d811afe3aa423c8ce9206e237461d8cb724fa12d44708b610e1a2c8479092f1165243e457491d71eee406497c964b11ca46d4b5d8bf52bce344c73d84b5198e32dc46f8b611e424bc480c870d16424be4b258b2921f22ba452a91d71eee46d4b5d8bf52bce344c08181012c2a4b1c9f690e72d9a3a3273dd43b079a3a6293ecbf517fe4dbc6038c452d5a3174900920521c631b274ccc5118ea438c9b84e8d91c246d49a48a6516c22ffc9b78c4518ba5bbc8718e370bfa5a846368db1200a3c0c59b9607294550ee7ec943b01f55516a8b95449d175bbc2fe86fca5b33bac9add3e32bbd58262fd96089e1f021c78752f591c635a46b2816725e93ef67de88dca25f1cbc392912ea1431c348704e758a42021c82d8135043639d273bcd771aea35bc123870d295d3a6e6d693d69cf3365c59092f8aac72fccab156f580aa5bd290cc209041603ca77bd34914aa29945b088d921f22b54b5d922d2a122cda753c8d926523a9c2ce9124a8172364386940aae6b2fd484f56cb892e5702a51d4a32d95541671d95051ea944d6471941512ae44d26e5cdcb2e69392e06780cd05fd57be46d95ef2acd4a1646c8165093e4a12a68d4d1243d3b861239590a0a33a94798928ca2b73c7c9788ad6a51b0ecc94650b391be3a84947812f216550e687c96cf2c69554610d9550a937095ca4d5373a6ce3ba28f8cae923e15b1e66496c6a173571ca68cbff180d4fc61e6945a9fbf02440298f47015e3f7a788c5fb1e21485e24a9216a98b0c6ca625319844e117c98c52178636)) (q (ReplayFast.packedGroup 6 0x46560b488d902de2b5479092f120325b1c5748f0923d62d84b2591ed2bae2fac9e188df092a39ec6b183ef196e35fc6c2864b0e4a475c7408e9d1a2a2fcca0b95e729a230ec8ca85fb1dee427cae3965b188a31749009459239a091caff9237294631bc781920527da33a4b348c750aaa0ecc8338e8f24fe4222a2cc16911b205bc56a8f2125e2192c5748d851afe360c6b18e7b2bae475c74e8b6120325b1cb258beb17e6579c46f8725282e30ec8ca85fb1dee427cae38f0923d647b49e194d12cb6311462e92011d023454a848511092a0fbc65b945928120ecc63a946319d257fcb34519582d2236432587251b0a35fc6c18d631cf6575c8a98e810c5a542446f8511092a0fbc6c08ea9221636c48ca8ddb0f2251649ec92590766204c40783d31d0a5af4188945308f2524c8cd515391be575c6bf8d85282e2372b30c8db166e4014b3055d7abae358c8a98d831afe361404383bb26fa434446f850f07de1254a1b828f2562392aaebcb6102d223640b78ad51e424bc480c96c72c962ba48eb8e9d1ac6575ca48855517fe5b84ba18a6519d231d468a90e322a6314478491eb23da525c65b88df21f235fc6c28a551dee4d245fa936f29a2301c8fd96ad28c6316c636946f27da4db465d8d7d18d2315c62390151ac6454c6c18d7f1b0a021c7e4931b02020d7406c501591b62cd4a848b212c0e4e747e4c8df07760a3c7e455d7a2a639ec46f8d6302d223646c18d811afe3aa43258f852bae504ca7990151f5a236c12391b5253a07149a896c90e5e40fc0fe93e101e552466b1915318a22d840b488d902de2b5479092f120325b1cb258ae91e1247ac8f6864b23ae3a74a4b8e7b1b0635fc6c28d671aca237c1f78ad511b25244afa8ef6a9232fd446f83ef2bea4d245328a551a2a438c65b90f916c22ffcb70903326de31d4a688c0723f65ab4a318c5b18da51bc9f68ce926da32ec6be8c6918ae311ca4895091642399c68a83ef2abe57747dc8f9726a24df4663852f1b9a09140838fed258d399e59a96071cce4e74a808e8ea923345446f83ef11b6557caee835b292203640809615258e3ee466355f58bf657d4ba1515398a205a446c816f15aa3c84978864b15d2475c74e8e7b196e4064b638f0923d62d84b2591ed1ac63aa446e8c3b0f0e438c5ff8f5b1fae47ecb70972b18b631b49029153196e23748718c5118762d840b488d902de2b5479092f120325b1cb258ae91e1247ac8f68d631eb63f5c8fd8bff23ae3a74b70972b18b631b4902911111ba05a446c864b1d52358c46f8e7b07de360c6c08d851f0a22bca098511038a5ca480a82471cee575c7d6929d236e46d471a93e12876509c6d395692eca43a425784bb043e542c9e751b79d523d8c8db8ea31e9618a49f08f8928a6369c6f78de6a2233454888855518ea5d0c6748ef726e144460b791110e5632dc46e90e318a230ec5b0816911b22b5479092f120325b1cb258ae91e1247ac8f68d6311be3d6c7eb91fb17fe475c74e96e12e56316c636920507de360c6c08ef719d24b628a9c8db166a1c9431688b91d0233a468a91530aaa48647799724a43333a452a88d92a122c845ff8cb711be43e45b08ad514ca3bdc9a4936f188a315c6348f0327da4db465d8fd5246a581c733939d2a0248628a9d0e318a231d4ba18ef726e1379e6f39152abaf1dacaeb50158dfa40547d686af2022575e3a58e32a223192c754816902de358c46f8e7b11ba1e1c61d8cb71b0636046bf91110bf6575cafd8ce9238544460b488d9196e23748718c5118762d840b78ad51e424bc480c96c72c962ba478491eb23da358c46f8f5b1fae47ec5ff91d71d3a5b84b958c5b18da48141f78d831b023bdc67492d89fc31444bb152d9996e5cac62d8c6d26de311462b8c691e064fb468a88df26e231d41e693f11fb20404b0a92c71f72331a90cd36f188a48628e1d0e316c2236456a8f2125e24064b63964b15d23c248f591ed1eb63f5c62891fb07de3e5ca498fb9198e14bc0e290050a22465c3c38bff1a2a43e48eb8e9d2dc25cac62d8c6d240a470c6348c57188a4dbc77b958727c6577c96c8fe1281621a49638b2127da58d4888946f166e1c1463a8da32ded470e6638f0327da470c9638d7d19b2420ca808c75010258141c996a501b1486665b88df18ae31a478193ed1d1d4446628919b2d3234548028fb9198e4b1c9f6946f1e0631d4634839718ae31149b795872c6a2cdc931911124313f2646f850f07de1254a1b8fc8ad8f4ec497c950916415cae87396cca30340148c04e9da1f258dc74e559790d219aaafad5f52b2e0ebc46d95950e4a1c14043972a9cf7358c46f83ef02d223646c18d7f1cf65b1c46e936b0aaa565c1d780872e5647329b5cc7519d25b1c61e8b6102d22b5479088d902de4bc480c90f915d2475cb1b95a32c963c248f591ed1d3a525c7eb88df11ba358c2878e7b1a2a33244708bff2dc2314487388df1f6632dcb668c5b2402518c904936b19c233449f6946f18da3af47be4e9da1f22d8474595091d3a2cdc989cb3f2d3f4014aa052cd9f1253eab63c16915aa3c8446c816f25e2406487c8ae914aa475cb1b95a31e1247ac5b0964b23da39ec68a88df11c23ecc6648d63196e35fc6c2864b2d8e155463a8ce9259a5d0c5328ef726924a9ca4b8bf52bce53445fa8bff26de) (q (ReplayFast.packedGroup 6 0x3a5c96b4f0186fa0e0c477532791ba0a3c1dd9326ae3748d47ea532391be4c8c47182bd2e36237c471932324f6236415e8f00ae373dcc8e2907ca8b332dca2c88dea02f236480b8865216143fe47288a921fd5c4e2879672a833237c2549418a2c31cbc38153f181664fc2991c8df2646238c8a183ef1b094c8e99188d911be238c0b284bd248952fe6ba94bea647237c991869f22c2450c4715161a2c24c8c34f870d11be238cb8984bd24894586991869f0f3e1c3446e88df22c25c6c94188e311be450c46f82bd092a531425e88dd051e0eec7df943f282a3d1c0418dc11e055c6e47088df11ba458414783bb26461a7c3cf870d11c6450c25b971b04a60af486391072aae5a3c7be926523215c6e47088e3096e237c991869f22861c34b8d872f214a4912b8dc8df11c2237414793230d3e238c8a184950f3e236cb8d915908923efc7a384b707761c3415e8f7d282a020c6e091671b5246b28b0d32322c2237c34f88e3097a450ca2890792192491283cc79f0bfa41e28b0c8e311be4c8c34f9143097a458446e924511be1c3434f9143097a014c470863d04a63704a7290c7029a367ca288703220e17f4aa4971f1fbe59ac22584730cc24b347ce55499d5e3a8c30a866129f559ae34f870d11c212f431e8dc111be450c86382532cd63f7c04883d1079241ac22591ad0a564534082830b2a91458699188df11c612f434f914322c24034922932311b622cc34f879f11c6530c88a951b02025144386864b21924294b3a8dc10bfa1cbc75791ad1d463e1c73786bd2319403699188df11c61a7c8a1900d22c24c8c47184bd11be1a7c8a1870d2cea0b2c24a9128a2c34c8c46d879f11ba237cb8d88e11efa238ab3ad0a50e5e59d283ccf8520f14c8e47288df11c60fbc46e850f097a4c8c1dd9437057a45841a283432e3e4912991c8df11ca238c99183ef27bd4c8e471864b0e1a059446e88df11ca4c8c831971f050a0fbc287816f02da5a14239916b1f1253ec75790750d361a749ed86632b3941d633090a4aceb05b46bb8d751ade59d4b8f5323aa12236aa2cd459264641d4b448fe51d7d49fe9b2932c9d1f5a2475f4f039e06459a84bcf1526ca425a781cda9235a5c9e3978702a02f236480b86172e4e53ea7f2cfe5294748349f68fb3198d482e65d9458ae271914b894fd598d23f52969d2d324154fb69f6920aa8b34fb46694da798ba31ba8ffcc5b23fd47a662d8c6ea3a347448f451eba3a247aa784cf0923d548466899210a3bf344c8ef51dd9a26477290bcd15242159a668a91dead1334548ee50df87a61cbc86f55058112443a6cacd671b2943f687e88de9c7f38fca825157aaee455aba4d74911c9440688088e4ada71f84b694edd8d263b72900d20111b95b2eb6588dea2870fbc8a14f0f9e1e237274ace952d1143b671a90ecaa5b152ca9655bbab76237a9aed35d11b5398673088dea6ab4d54470538f9e4e4e3a9bfc5ff26fd3c9e78f8f26a813299456a8f1514aa502296cc241026e5876040961cac8f19dc837561d838a1444b0e5097a12e591a92fc82724bd36067eb91fca13b12a484e4e7b819603e29fbc8e5116643faaced37f2b395a3e2fd80b529c94c9e798938901064c9abadc81d2eb5377692b8ea4aa6f54dc46f5281851e4a02a15c04728553d367848f4caa232954a6a552d893a54b276bced71e614c3e98795111bb957e616095f8a41f237c288920f2a7557e601f84a9050657e2907c8df0a22545a76ec7091db935f65a6975f16954cce6bc8d77266537766ee93d6a297524c8a555aba83a30ea933c03f07760a3c93389432b55480640e8e12aeb71e1cbad565bacfa5a7aae3d5c9188954a65789528a547236c45c92a2a13f21948374d858d3e2392989cb372626236a8a9c2bb06424a32765d6371d95534661e96ccad5b590cb564fbd91ba1e2c7de56759e1a59d26e0c0b50df95026b4f8f27167d3a5eb70972a9b5f318c1c48c64a1732fcc85c516191ba0a3c8b0957f2aae36bc74b5313ac6e4c4a99bd6372cf942e6af390b8a74f23949d3971ca907238ca419336a2033d8c880533991c60fbc99c4f0191c60fbca91553787f254dab19d63319d23c028b0c8dd051e143c8b0518991ba0a3c2879188ad63236c6b796b0a7b31484b39519591be413ca66554b95d247c49e4954aa1b719cc86d55d7abae46546b18d831afe4f6446d81c511be144424a83ef28124df4a85821b026a454422c96a51b8214bca1653d982d223640b78ad51e424bc480c96c715d23c248f58b612c9647b4aeb8beb27864f643958a652d9e3a745f995e729a2237c8a98cb71afe36146748ef7282e0ecc84f8c3b18ea571cb2d8c4518ba4804a318c75196e31448718c5718da31a4a378d7d27da32ec669920f2d1e4fdcaff9234a7b3358c46f9153232a236c0e285112bae05a446c8d831afe361432593d91ac6237c8a9919511b605a446c816f15aa3c8497890192d8e2ba478491eb16c2592c8f695d717d64f0c73d8cb71b0636046bf8d850bf63e14b838ef71a2a505c74e8bf5213e30ecaf394d12b8e596c6228c5d240233a496c855518ea518caff9668a5b33c8497897071d3a2d8480c96c72c962fd4af388df07de32dc62890e318da481496c53d98f0e236c46f84952caa1bfcb9482471cee4f6492c83b310260f4c90b882d1b4d) (ReplayFast.packedGroup 6 0x1014203904d1e1a00dc912846f1f760bda932d557242a236438696d511ca418c31e82bd24ca5654b769655245e237ca1f8495282e143c7599581215241cc76394930cbe1974af09328a45f2364aab92150e1a5b5491788e4addb555c90a88d90e1a5b549329595260a2394b769063057a0eec46f943f051e55fcaaf968f063a152c1278f70a4cb2364aab92150e1a5b544729063057a493c883872f2d1e50fe1dd88df092a50fa90ad21511ca48bc4705215a42a499c46f5215a68623628c4c0b527555b5634f95432da9555eaab88e2a507315ca2c555791ba0eec15e95572506239446f808723115cc624f90431dae5aca7ddc31f11ca0eec7dd950b010e14bc2949317279e5cc2941c8dd0d3e1e7c46f828f092a450c9419214aaaf2374aab88e5245e2382aabc8dd2686236493388dea6871a7c470879f250e12d415e83bb0c7a1c347bc92a126861cbca7288df1efa0a3caab9264aa63238492488dea51f58c473dd0e72c55403646f88dd201a4752b6ed6dd012239eaba9c4a32ea542b6470844b21593d4646c86731ea24b2aa39c8e3058a51ca769c72b27c64e9c769535b8c7a1cac9ad5305a60a2392958d2b111c5491e87395a29e6f00dc17f4fcb9e723f2aaadc3bb007e556c2548f37248e52dca95928f2a62453c1ac92aea4cb4994974501b892a0af4141901b0606430a80dd01b050645caa1cc8d915aa50e29afd35f285d388635c94aaa8531e1cafd543f91be143ca1f94291c415a7e59b88db202a5a7a8f7d1ef11b95b0e081803b06425b0a74dce9b11b948a6574922925f64f94b5b4fdd91ba4bec99288a11fb94b2e46c859d0ce64b2c9cd53c191be125c09b93c125e54ba683592e8a29f040c080914ea7374e6c46c4de1a2b62ba49e48de0a6af29948f88ae929aa37866f093572c413f267479688a73716749cd51ef903a47bab20c1fd2c8140568f88ae911b22b5487c96cf2c414db687196c09f033e0447156d591ca1e4cb6a536f9b5a5a92a48c2992b694ac61f79472a8a743dc94a95bc9e07543c78156bd9af63b3c6edd663241a48446ed8ebe9d0b47fc8ee4feb91563faa6edd1dd1d1f42dc65b93069b4f315c6d3946f1d9e35ec96996631d1d449eaa091271fdd3f9690591fea6cb56348ff4f099db63c22a34d3151e1149fe93f9314ac4754a498a4fefa66e5a7c7f79622ab474b5c79590e32b45446e415911a9b8b2cdc46d900523a1509e1e680bd284d4b969728dc49eff38847bf8f3528d140668f09097203258dc9b28f26ab3b5cd4ae3507597fe58c290fd0e3243d46168c28e60ad0b3ecc6639306a74f421c4b18eea9c230af47084e8fa3fe59a474755a3987a58aab32c64b2cc947f698390b6a14733748514d95a66e4eca8f1d1ff2d114dee590937b1e2d472eb3691cb17ea478a6b2cd751aca36527d5c8e51c623eaa93fd1e124fe456aa94d1f1226654a285bcce3216d428e67190a2a3bf33848ef566999c259a28ffcce1216d579e5fa95e6a42f33a490b521199d248428edcce923b55c16b8291fe9faf3f5c8ff51fbae0a47ea90fd21f23f93c9e79395a2ac6f58dcad155c9ab92311ab21d643188d5afe8e29138adf7091c37e53df8c924f7a84fd09f11b14dee9bd96faa61f4c3c472571fae3e5afa745d37b1d1552ae9d494aa9c7f38fc46e5583ae3e560a7a2cf4511c54e3e9c788e4acd759ac4725049915e4122af6d5ed11c952fe6b794bea3934724aec537ba12e4deab3ad2951c2147ce0a684c123e545d6472889b0d324292a55d4ab22e9552eaa59674a61b012ca7450f38ce219d48795097a12e456ab28c1b32ca13a2e745930d1e2d509e0279426a85735cca1553df8c8e4f7c9d388e0a7bf12d4b004f45896a0f9c80353b5a76a23926f0cf27167d4cbe6bd932f1bc1567eac3959f24593d7e46e83e90a623d7c7a2518f91b6174c372918e9cdf1cbc07c51138aaa444ab3acb3f2a1d4c16282852920e5378691b8de09e573cac6d3575faebe4c12adbd39d2b6d50ae6b7942aa01b0cf48594f6f9ede42c28c3c7b5230d5cce46f83e7279558d659088db166e4014b1a9586a71f15541f791969b5b237c252916b22a237ac22c8ea4a61f3eb48a2567da3c22c849038ad51e3e4be459488d92cfa5c449878dad271d413e46f904f2e663a92b37c8db1d46498c3138fd0ae675cccb374f9d85320ae418952cd810a08dc1c3919c9eef237c24a91949e2f2c8456a8f1f165223649c78f172a824e745908f772a8256deadb930eaccb1a9cb32567d964259f49d953d99e724f62b06d60d0fa954fe47194c32dfd51664728cb711c633a42aa945918ea54fab35c78b29115526aa488e2ae3f125415e828b06360bf26d5cdab1d4939c602a8e70a13b0c8484e5549896a54927d5ce350d563eaa7dac6eb1f6937d6aca81c51be947665ff91d89b3f3bc48ab509f9f6a427c47855ed912e57b27e3cfc711c9596e17482f122d5427601e909ca19310b42189150a7675c449d98f2caa6b0d94a9a5399843a4e62aedcce12bb55beeb7d90c92cb64d5c9c750c9ad3e5bee59a8b3f11b65504b7d8f76a2b747848ad50a591ca22cc85253bf807e4efa83cd315276142963c59114abb74fb4aed51918642562a9feca6526924e3aa2bd37d28ae4ff274dc7872d6d49fe93f8f1e9de71e747795635ac6a3a6c8e44f03a8de)))) (q (q (ReplayFast.packedGroup 6 0x5b4cb738db71b322594868925922ed3b5e6ce950911b136766ce8ed711c6127c01f88df1f5e582432593529f5f18f4b048d9ca8470d5ca114d9d996e238c76b849f057a237ca62928711b636742a5855112ae13a47d78c3b11ba253463a84eb17d65cbc5b0932315d229948f890792c964f0c8738c5121c65d64a3193d726462ba453291f123623a7452a94d4a3634a1c47188db1dae36742a5855112ae13a47d78c3b21ce314446e90e309d632dc4a68c7517d65cbc5b0932315d229948f890792c964f0cbac946323624b5ca37945918ae58ac5ff9310a7af2b5c9eb8a5525b14f5e87190b925ae51bca2c8c572c562ffc98853f9a6462ba45b0922d15f64fe49eb817902ee58727d7d4b9093e00fc15e834507760d0ca118f351f5e4a541aa834f063a0c7cac295ad208536765f5972f16c24c8c5748a6523e241e4b2593c3250e238c76b94b9093e236c15e90e72ade417c4708cc72e9a3cd463a88dd18763144871975911be32dc1f794c52dfe4ebc8429463095e12ec6ce88df11b6238c15e8ed729724a1c82f8f3511ba438c5f5972f16c24c8c5748a6523e241e4b2593c318763144bac974d18ea32dca3196ff093e5314ab78cc711c2439c386818102f6060cb6a96c317fe5584b6692d728de5634a5192171d7e5a248ff961d2c29367656b96f12d9e375494a92751e1a36746cc8f25250e1a7c27084d91f0a4a7cb48946d2156362c8974f2597fe5584b6692d728de563479294a31af6485c62b8ebf2c565a2498891ff2626336466d88612c4d429685c90a49daf23643869403196e237c6288beb2e5e2d849918ae915aa3c8446c90f9265a41e4b2593c321ce238c9438a652d3e558c76b894d09d613542a5855109d2136c63a943f21c64a04a7891fb18765ab4b159463263150fe46f83ef057a23741a283bb286e50fcabf935d264d3b5e943932316c22994b4f88e32586237c1f78495196e31445f5972f15d22b5479088d921f24cb483c964b27861c3446d82bd21ce4924958908511c25d5446e8c3b21c65b5485c975925ae481476b88d90e1a237c92488e1250e238c24a83ef25860af4958975511ba5b548718c3b198e421465b90e717d64fc4a169287072e0e8c99188d90e1a5b54b848cb711be18f48738beb1c7639c4a809209242e3afcb4491ff2b1a549cb158bff262150b68449209242e3afcb4491ff2b1a549cb158bff26213b5e63a946f1e4a35ec62b94f12c554c6696b8c572a4e5162738ce3d1c760404a728fd90e5e39c2baad0a91b723cd2940c49511b60af41a9835706b60d44940957f2eaa3cd418e95852b0604f498c8ed72859429698892d72c5651bc62b90a4a7ef51bca835265a9464992a83c8e119923ecca835527adca314462b4e918e5e5ac2852cd7b21495b0696b96c0ac674824b729632a0bf238c203905ea50f4a1c46d950911b2238c24f803f11be3a4432593529d23238c991928711b6542446c803f093e0af474887252a4e4fdc34987031dba1c3c46d862d0e4a1a4c3c3911b1fa24a8c35c86b725ba4ffca554e91a50e236ca8495b911b14b4ea378d7b25a54fde94388db11ba5424adc88d8aa4f549c94388db27ee4a1c46d950911b2499c46f53f7a7ee2372a93c8e311c212d466482bd26464a1c46d950911b2127c01f87250d26439459a972f17d62ba45b0956f07f6549c2aa94c31d2205a40b3924318ea295485d96f91e76299493f88dd18764d246cb8de12c9655049e190b911be32dc7d990e31b02518c90492171d7e5a248ff958d28de314496b52a3a5461e1c7e88f530d6e3882969d20b25a54296767966325a74b4c93256c1a8c651bca83d2092c675634932d21724c9476eb3191da9d0b48447424fc99d9e598c90692171f923afa8edd1ff260e476c66e96331d7d3a167428ebea50f4a1c47152c3abae4892932d1ff2aaf5a2475f5287a50e555c3c3971d11be49949619506a4cb18f438692650e5617ec37f526598a24c8caab92870e1a5b544728fc518ea499461d8beb2e5e2d845748a652c4647c4b63964b2786438c87393492d8246c46c08cb728c64b5ca37945918ae58ac5ff93111d3a29549e456c1aaae4a1c38696d511ca237c1f78511232d541e46c863d2c124c8caab928711b21c34b6a88e51f8a31d45f5972f16c22ba456a8f2121f24cb498a96c72c964f0ca8490e321ce499461d8a652d3e42e46c0950729e258acb60946f1d9e51646288c56aa0f237c47283ef0a22465aa78ca6516c25a7ca784f25a416528c90b8f252d1247fc85b8cd92a0e4c1a961c03f07de0904961969b25354a1e94388e2a5b34c8c574934914ca2d8495393f925b24f5a943c8e1250e5cec46f51b196c2588cb63964b2d9a2ffcab054f197fe4c427e2c5551f894a1eaab90e311c212d415e8cc924ca30ec34f889b27ba4a1ca7888df2de646c48359249248a3144a6190a52e2e5a6c94a571797d65cbc5b0932322b62ba483c964b27865d647a38a6511b25a7c77b971721725cd4ae3808f25ae315c82896e518ea5af2a78c69f254253c2b8bc69f0c7a1c34b8b8f791b825b42712c0551c49499647182bd24ca00fc7d7831f063a555ca11836d06c20dac1409215077652e4aa996d511ca418ca96927528fa4c142a893bf279e5614127823f2e614996aab921511b21c34b6a88e520c60af41dd926512ae) (q (ReplayFast.packedGroup 6 0x3bdca05911b22121a7c63a906318a2491ca9c8cc6aecf4f6c37f509fac6242d2738d45b19b64224b0a883f1ce1442646c9109213e3dec33986b11e923944bb35231a4ce236431e96d50e1a1c0c34f8da511be3144a848b3728164d245b088e1199248c47d9917d1f2a50249918ae9212a2d8446c950915aa3c8487c932d20f2592ca4b863d0e1a3e5477b95e718ea2ffcb1890b5196e5662b6acc512daa237c65b954311ba1e1c8719267103a30ecaab8b6126461c94574872b14ca47c483c964b226648cc59b9349267231d45ff8f5b14aa5d649ab94632a1e3a5c96b946f2702567c99192672aae550c46e881d0f0e237cb6a9339270231d48718b610e4a2ba43958a6523e241e4b258bff187629549a48b3726ae543c74b92d728de32dc89992331eb65d64a31872f1d82409c9f692171d7e5a248ff958d198e3f1c15e88df2a9206040bd8531092e0fbcb9d96c309aa13a4864912b2831567e56b93f928b2315c947922d2b3e4bac91453f995ae5bfc9fc8fc7198d4fe6ac694a3242e3afcb4491ff216e336466d930708c635ec9fc928f18ad4e0646e869f1f0a22bc44d889528264e047b38f62a673237c1f7954311ba1cbca40955712f21cac93382cd0aaa0f3405993f122f2551c803933929ca5b8cb7584af07565b7494a8e431d4a3ad48f796b311ba1e1c40e869f1f0a22bc44a941325723d9c7b156b3a32e140c9b093cf047e088cb5956d5aa8623748718c3b26461c943958a6522662d848f8923315d241e4b25969f292e5d64aab88d90e1a5b54933940b11be0fbc65b8787103a1cb439089791d82405cb5c8ef124ea331c7d992d30aaa4edcaeb91f8a4eb499c46c954311ba3b048718c3b26461c943958a6522662d848f8923315d241e4b25969f292e5d64aab870d2daa237c93a954311ba4c8c46c870d21c630ec392872b14ca44cc5b091f124662ba483c964b2d3e525cbac95572daa32dc46f872f01664fc4a7296152d6949d663a902717fe3bdc74b928f1b4d4b4e8718c7528c62ffc77b8e97251e4b4a8fcc4b507de0b342aa91f92c1649d49658f5ead6b3bdcb5a8bff251d5ad662b963325ae566e5ff8e96ac674814b19554398a21cbc39590632a8652e446f84970a1e0fbc01f83bb057a0a3ca1b82ff2b365ad47bf5027ad1a1cb4390872b0e5e409c7ae55439b4a31d465b954321c62d84991872515d21cac53291f120f2592c9338bff2d3e5b8489992331eb6555c46c870d2daa237c831872d0e4225e43978ec11dee405cb188f5d216a5664a9c8cc6a16b439cb564f5d8f0e336466d968d08c6217c2328f5d1e8e42d47b480b52601550e61e95432972237c24b850f07de0eec15e828f2152560484e95371e6a594aaa1d0632aae369463a93230e4a1cac532913316c247c49198ae920f2592cb4f949724ce25e4390872d28162364386909f2a863bdc9239539198d4b4e96b8c5725a554e625a88df07de4b0c24a95392866388c9225247abce5d645ff9246a13f23646318c6522121fb43f892cb0b3a219c84f4f03a1ce47eaaccd2d728de56348ff96891d7e59a4904946321ce5c12a40c55109765202a1ccae92871555e65b955718ea566446e90e31876237c6288b6126461c94574872b14ca47c483c964b226648cc7ad975928c62ffc59b934914aa4d5c781959911be48c4b798f4711c212d41fd85310e561cbca618fbd200e4bd416591031e1a3a7a7ded26711ba207446c940b28263ef4b478eb125d13c0e7819506ab33418c46f8c51246232dcaab88e1264625e49339599298654c2accd59929723f4c91e834309d2570c79a559998ea2d843928ae90e5629948f890792c9644cc919940b2d3e3bdc8be94db292e579c8fd94632a0e51bc96b96ad17fe58c27e9d063297223841fd85311fa60734acc92751e6a5244a3d969526aa465c8fb836906c63d1c0f9835f23124bb488b95b31d49491eb18972b251e491c62b946f1af63f2291ed23d22f6523493a555791c212d41fd85310e561cbc1e680b327e2522c97488dea14759a498390a2aa8f1554aa39338a147428caab5727848e5c9a933c8e311be125415e94c524ce3b5c47292870f523674a53917511b651fc8e29487292641ac96d8b3719924c8c9ef90e321ce3144b978beb15d22d841d0960914aa31d48ad935720f2592c9e194551dae499c94388e50f52237c6ce917511b6238ca5382bd28464d0c46c545598765d64a8790b925ae51bc8e08ddb1af6315cb158bff26213676472869f24925cdc470526791ba237c93388d927de236c76b88e511c64d0ca28c8e50d3e5144b7785fd28253b5e76b8d9d0d26237c93388dd28aa490c6db8ef3217936de6ce92871dae4d249918ae911c636dc52a927f129a31d427588df24ce23748718c3b093e0af4a628c512a122b5c87290e72e5e2fac5b08a651e4e592c9e19759196e518c5ff95612d9a4b5ca3792832c5645dc9885243a6462ba46ce88e31b6e295493f9287129a31d42758ed711be499c46e90e31876127c15e94c507de3144a848ad70d264394873972f17d62d844708cc9096a3ecc9218a6526923c9c5ff964b23ea5d648529177a5b2550459a93569b6f3b5c46f926711ba238c1f793231b3a4a1ca8487a3007e1c9434982bd2ade417c9d7908511c21c0cb7c97092de218b488d87090e1e19ac7788dd51e1a) (ReplayFast.packedGroup 6 0x59dcb508fd11e7a238c991909511b6542446c952d24ce595446f849707de59e4a5c8cb716c22ba453296231b2e592c56b8f2123e23edc9a487250d2618b47e886e72cee3e1c45c918f2d42444c63a92b721ca2cd46d7864b0c8e4a649d7953f20223abc2a8928914aa4d5caa094971c22331cb8095e7248e30f440e94b317fe02d484f8c512b32336484195012d4a020c8ce94bea48f4c8c84a96552cf2236ca8488d929725a846d792991d5e237c1f793af14aa5c047088cc715ae3c845b08a6523e23edc57496231b2e592c8729349166a4d5caa09497256e192ca9684970aa24a24a9f911318ea31449234f3d91ba20743c38f3d0c8e4a64808874b102a1f2cb5c4f3d91ba1e1c40e86e122361c9434987030e1e1adc35c8f3d27524ffc96e5701a6464254b2a88df0a1e59e49a488db0e4a1a4c3168fd10dce299445c918f2a122b5c46c8b3515d22d84b8096450106090409b963b03e1384684a88db2a12237c1f78daf0c96236425a8e109b5f425446d96550e4a1a4c3168fd10d761c0a8cec35d2339595647188e1212a236ca8488d9096a0fecb2a864b1c214a2646c92891b5e45f409996512279595684a88db0d261c9438193f32caa17f46f0879d0d7659ba6f0c8e111be425499192b711b6499ca848ad71e422d8452a915b1f6e2ba493f8d972c964394b049349166a29946f09541292e444c63a88d9196e48a447088df212a236c34987252a122364a5c90bb2df2556a914c8dd18762074871922917fe561c74b928f1b024db4a31946f2a0e530cab7511391c64c8c84a911311b61c94349862d1fa2542446c9267059a15546d292e30c965bfc46f52e38dc218b488d950911b21c9434987030e1e237c1f792e2a227238c470909511b6542488988d8a12b425447150cb87de1caca6193af2195425693390952b72237440e878711be0fbc24b96d50c8e18f472990450ed6404494b934d27b63b9cb628f830f965172729d6d50c7a191c32588df07de56e446e878724ce207484a93af0aaa203c9ed874b2d721fa4120851126364f02b6ad2672daa4254adc88df07de394cb2a85ff0ed6555424b9448a5c723743c392e30cd65d6cb784e539ca6331cadc88dd22f2499cba18a552b124d249918ae914ca47c4b6a96550bfe02d47af881d0f0e237c1f7909527022ffc63a8497196e438c61d8b61102a0f4c9278c5128921a4caaa8b3720f257f43a593572c965ae4a878f5b0fce1f8c74b97592d5e4b5ca31946f2506563494794a3245a485c56b8ebf1ce2478a927d2672b72237440e91790f0e205441383d31ca6331cba18a552b124d249918ae914ca47c4b6a96550bfe02d47af88df212a4e045ff8c75196e438c61d8b6118a2493c3499555166e41e4afe93572c96543c7ad8e972eb24b5ca31946f27f256347389264a49f588c5ff911b11ba1e1c871881d18762d84381924f29ba1c3c56b8e0325d63c9c953964b2dc23a5c7ad8f032d814bae9758fdc9ca75b54b2a85ff0bfa4c8c9338f5f2b72237488d8e530ed6200c80895550c521c0ca6e870f2da65b5438192672b723d7c46e8787103a599c876884b108e1f7a729d2672daa4254adc88df1ebe45e446e881d0f0e0fbc9c097432caa02d42ff8e530aa212d424b96392dea5554a244e539f8e237ab69d0b12da6565ab7ad45b11be23743c39267103a4c8cafe874b109a2114b5c96f50cca19ac3f387e31fb2394cae9962f020a04040838ea5209e46ac9b0544991ba1e1c381944924621b149285179a12a237c1f7855501660b341e691792a8e4bd497190071e5212bc1d593232daa425446f8f5f2ada0fbcb2a96090bfa17fc7c291970a064d849e7824f1fb25b7402a95b51eda4aea7afd2672b7223747af8bff18ea237cb798c51196e438c61d909526924c8c5748b612e86299452a91f12c465354ac492d911c2530c15e92d0a5b34b6456b96c71d3a4fda96cd32315d22994b118b611e4e4b649fbd64b292e3a5cbac92d727ed5d6e77896d32d713d7e4709113212948c635a86c30e05551e1ce9546ab7356e484a53f7a8c64fdaab6c2572ad94256933932311b218f4b6a870d0e061a6c34e90110d3e5654a848ae9212a2d84628923111ba30ec46f8cb71ebe5d6c9918b6124ce2ba484a88d92a1218f4b6a870d0e06565434f869b0d3a404462892311ebe446c166855511ba1e1c40e88d90c7a1c34381869b2816595476093db0e963a6abadd32311b254245b092670c7a1c34381869b0d3a4044bad8a652d3e438c5748ad51e4243e499690792c96425440e8f5b2eb21e1c40a83d30d3e595496980b527b639c4afe4e9bad723a6c80b8f7b0ce63d443588e511d713d7e46c863d2816237465b88df21c6207461d8ae915aa3c8487c932d20f2592c4708f5f18ea5d6c5ff8f5b14ca5d64b4f94631d2e4b5ca3795069ebf12d41f782cd0aaa3d7cb0592caa4635b5446c863d0e1a1c0c34d92310f3a5d9a918d26724624c8c46c863d2daa1c34381869d0d36595465b8ae9212a2d84a848ad51e4243e499690792c9636949a48b371f2a5024a4b8ef72bce4f6c05a940b2236442434f88df18ea418c62890112a8630f440e95fd102a2ffc1e99631216a39c4acc9539198d550e933932311b218f4b6a870d0e062ba484a8b612a122b5479090f9265a41e4b258da526922cdc7ca9409292e))) (q (ReplayFast.packedGroup 6 0x4ad27e5c2cd07423d1447052b5a56a3f2c8d496909bab04dc24b88db0d4e22ccb969115238a4ab4ad38dd51b42125c8e29295227136866d08ee8adc75b8caa388deadc7155416683b32dc556c62fe85ff2dde238481495b11e854fae059810327d6441c2fd93f0ae1b237401f80b3075e021cb8653478f3e02cc3d182cd11ca15543c388dd079a4d1ab73d5950d4e5382a25d44b1e8d39b673688e50f3e5b9c83388db1f263cfca4288e1238a4ab4b27c8df0a9e154c1ca80b32c9d512e46f84970266512c956936f22a1512e46f84972e2a2384a2590251de24942a76d2f311be04dc12094ed1b5a5a949be570d8482034a833d6e7072a419c059803f02024df2833c03f2dce153c1d08553072a39b4472879f01660904b4d88df21ba419caca869f2e1a43d40828f471e1e06cc22c9377252a0a0c8ab506791be4374472879f2286237c09b824101665c348338f47280e5d149b792f2a80f238485394071f3605148a556e7adce521a98fc8e5059a1a7c98f84b5200d521e46f82cd1e8a2382b73d6e711b639b4472879f059a22bc95a8fcb11be5a4424b91a8ad231a7c12086af0d5a565446f90dd25ee5d8c97a88dc9f97239495a869f04821abc3569595297222bc3cf82cd02ce3f2c46e88df21ba4bd4bb192ad26ce20ec7b193db2aea237432582412b223a94044807b1d6a4a54afc881d25723d5297ad3f11be6454a95ad4b9079a2394457879f01660b34a8d9115238a20f441d92ad11be401c95a92f527b6125c9d784af09763f2c94f9691236a237439793f1290e39aca7296052cbe4bcc81c97631d4a5a946e4906908be44b46ea94c0adcf39b4472879f059a1c943538f3f11be125cb7388e12d7f5afc7d5883b27b64a7ab73c8df059a3d12736c555059a02cc1d983cd074e52e41a383491cda5b9aba7d74f1df53e6e46f8e451f35593eb2792f2aa9b56540e29714a1ab4354aa688e4a1ab435446d86a711be450c1669522a1ab237c86a9595228607040e1925d2a45435699190d52aea237a86ad0d511c24eec93c9239029a0b340b290dd24d6468c01c804b23e609346c9808700f62374750927b26aa3dd48d0852b078a412a6c9c0390482364c6b882cd277255dca654d939b260e6cabb4d93809600e425e82cd04820c447ba8d932556469406e51a3a0723a948d188dea34b0e5480355778722034a86ad279059a237c86a95229d0f35bc6ba8d77295d501e46f81030202501c28c8f9aa1bb237cb7990dd1d0e435286ed0dd11be125c09b96052aee4694b2f88e5255a148428c88dd20261e1c35686af20220b347998e872a42564c22b8de529123d8c41d83cd29be17fc18a84bb00aa4f3c94892a500824d4c77292950726390a8d4d6bf26cd5486120957711ca237cb2f852111ba1e1cb8e90132b2a437440e92ad1de24e0c874827f0d5e1ab428c84971e664a5472a952103ea07ec8d49489059a404446f960510765afc87792bd073212bcb51565f91be125c09b965f25e53cce46f96f31d0e4354abb88e50f3e3cccb8e905511b93cce46f96f31d0e4354abb88e50f3e22bc05b807b03863aac24b82cd298a04dcb0290351dd22374ba2851926ce20743568f63107640446f985ff1e660244b4d839307424e2c89492a5095e389286ac8df238a0fbc87b88e5038622bc3cf90d526e53a1e16695d71d0d57c695695f0a12f29949a49096a57b4af4a5a804126a5469e46e8f35234d4d2e87481e5255a565488a4f0f826e5814a734feb90d63faa6f4cde91e1d387e3cf88e4a6131254a9d4dbfaeca3d1a7fdd595038a3fea78ccfa11e3141ee46d8e3920f54af695e94b4aa131f844148f68a2830fbc1669140a61b4c3475253c1abf23a829cad3372b6d37aea4988b9116640ac470534591be4d1409a8e609e7f2394459972caa6754cc39286a71e7e192c37d93f30bfa3d8c4708deb2492237a79fd533238a238c39286a71aea3cfc9ca8deb107620f49d193db253a4f0446c4f3faa663cfc4714deb8d4e54cc47188df026a4e548e287251aea35c44708087274637acaa2848d0926112c46c9509253a36fc0f280b5261208b41198e1f26963cba9d1c24704824e8a9cac52111bd3cfe15e8f3eaa6754cc04388b30d4e4e549f98e810c7a191c46c82410262527ca648dcb1b7e079411a908f1f224ecc88c4e818d4e4fcca99808711664e543928703048e4f446e58dbf1d025cb47c886272bd23e240f290e1232554ce35388b3212a54cc9f9911d0f561eb47c886c725324592740ce81276536fe6df8dbd03c94ece27884e3261136d65f590e71e3a47d29d1d3a311b141de956889b20ed568690392f92b4236d499655b796425c44adb93b29b2b2c84899920723e24be457488d915aa43e4b678d94a3a347448f590e51642481ab3bc63d0c965bf289fc8d9093e00fc89f56558102040406b54d7a9ae3dda9a9c8d9092e4d4a86cc8e111be0f9cb2793ab21b24e0a6f5c8df0a423e6a953c0b3075e035aab9d3492ae629949bd92a726462ba2a07c511281d4d166e39344aaef55dc6f596caa227021c122851f03d53fee7fd88daa16f0fbcb4c538f8a224e3a851d58d21454c4e46c8ad51e424bc487c8ae916c2475c989529b91b2090401f929aad0b47fcb4290b6a56f0fbc39294c3275e3a0284ad323212a236c392869324ce4adc88996550c5a) (q (ReplayFast.packedGroup 6 0x3b3c46e90e32926236c472851111b204bca22943d11b2237446d9507292610cc82f94f8aa0f32dca83543d91c2331c82f943d196e19acb19883f19b54036aeb8f56a1472ffc46c90f918a24d245908a5515aa18b436488e119922d347d992092c0e5c6c65b90a29cbf17ec46f93f1059a02d48588e911cbe15541d98495201a0a2c18d82ff006e56ecba6500d876614448c190391e8e547c9be80372e99397e9f883b311be17fc85888e51f5a1a9c74886f90dea397caca88091016200440380b51baa23648068e3311c2497446e96552e52538495694932ba238fc73f8e8320825564a58565591be40346ea88d9016a201c40588092162565472f85ff0dea1be474888e51f5a38cc470925d11ba4ef481c960510023a947a38eb3263659549be87e9047a010483788dd0ea61d2499088791fed41be994906f23163b1c2508edf20ee384c778874b299a11141628e15218549769de83e721623a4481c96050bfe23947d68eaf2b2a02d482d80870a4241547528f4701ae547c750925d26360dfc1c3823d1ac64cac71691369c6740e44578e331ec61d649b39729205a3d1c9be8ec70ce619bc972500d91be17fc85888e51f5a20244058807201a21e443a942f1c661d6477891871dc550beb7988de9dc74e5c77187dea01b237c85885ff1cbe2024b798d6591ca3d8ca4451199f5a2392748d0951b0942c68588e9111ca446445788e0aa3f0704a8f5119a23223746b2828f11bd359605a83b320063ddc8588e9111ca22cc46d911911ba41549de83b3016a35dc080923f011e4c6c6b2837f047a4b34830900ca23302d41d985fb21623a4447288b311b6400c9de91191baa236446f84952c0a50bc123823d215a42c474888e51166236ca17824711be1254af880b50766400c88c94931baa2364145828329ae42c474888e51166202446f828b051e3bc4a1780b50766400caf8949310024ab40eb8ff729c21fa498454d7ace254ec7a3946b20d2535cb5850adab263ddc96083c72916535e397863d0e0550be46f96052be202d41d990b11d22239445988db20064464a498f13215650bca6b8107020a404c28c828b1c5a42b475255f1816a0ecc801911910122004040890b285e57c47bb5119a1623a4447288df07ce22bc4704e919d220fbc46f4e91816a0ecc80185552162524c6ea88d911be1254288904911c218f4a17920f048e4e8c8e68e910e0542c685888dd1b4a42c446e8809222a446495691c511be1254147916b21320e848ea5099a8e6358c6dc901ca1630ecc40480b51baa236446f84952162239488a9119255a471484c90b111ca202488a92ad22324e8c7e6509991b617ec2fe85ff0c7a3f347b1824711c21c0ca8b872f24920e64a45953b2007040c8014fcda38a17f42ff942f1f9942c646f849521620b144048807016a375446c8555212a4ac484283ef252e575cb84909911be1554924509991c23e1484c88df0a22542c1f78555092a0ecc162938f1f2e3d5c297812f2b7639847628e012d4a5ce4b1f509991b61c9482f9098a163375493d88d8ac7b48dcb1e559791b243e45748ad50bf6299452a93492cd95c9e91f972729153f1e46f8cb71f8e58546639632a1e71f8c879959721613c66316905f0cd653e44348f18a0bf19cc33794f4a887040ca21571b91ba30ec871971aa28315546d2914111b950be05a83b31e2650ba984cf471d4a035c98d93a311b5461e8c387dea85f237ca17967126115c0e35697029bab0b346ea88e50aaa417c2aa94b92e99375646f8dd52dc65c3405993471cda3d141ca85530a9e5cb47519549294e090409b969b206a22bc86e96092e7e02247728ea51d6a5b5caa695a529d95b5ebb192ad20264d9cb6b8e5d0d5a471441d8f531ec656b494c93db1d524ae49e0573f826e0904b9f90392695582610e808126953b9601c81031dc953b695680b3007e53b2aa4c8e11d460b34aa44ea3ae5a3d142a78553092e37549a3847b1d46582412081372d36437494a95f91b3e040c08281011e8e539caca94069b3f5c346ea972d2d364a54afc881d1d463d142a78553072a02cc9a388e12606367c86c56099e8a11e4b96847b1d465c3444d88e10d3e4f74856864b2c125b8cad492670a9e0e642a98395092e375405993471cda3e1c9f587cf2756238424b90a71e8e4534a5e8ddf252a45549a7817d02fe43429d5c0f927561cbc044929f2b625b5a751d70d1baa5cb49a38f45294e5a6c94a95f9103a04dc120847b0c96153c1cc8553072a125c0598e6d1f0e437475185ff0eda205c3028e2b249a5654a7380fb00aa4b84768524d826e02cc9a38e6d1f0e4934ba2872f25e6361c9d2948b26dd3a8e9a3970d1e8a5cb486e8dd52d364a54afc8eaf08f6192c2a783990aa65b8c0598e6d1f0e3eb48da8ea31c6a4512751cf591d461cbc72d8d87274a522ca2554e78206041c7a397632b22539c956808908b2494cac9572d9e8a5b8c9a388db0e4a1a9c459972d27e644548e292ad263e4a7cb2785fd1f994c7e46d96e30d4e4fccb868e6d059a17648a2954911c13d1624b96e3268e0b347a2931f115e5b8c9a38497059a4ad27a2c8db0e4a3d14459972d0d4e5afa7a2c8e1059a3d12715ce2b1c52533a98fc2cd1e8a23826eac8df07425b8cb8693471baa5c7498f88e09bab0b349a396e30742375424b8fcb115e) (ReplayFast.packedGroup 6 0x2392b73d6e711c954cea9988e4aabb530caae52f5a5ea23927e3d4c31f8d3f667ec88e4a283450447252fb916623929c7d4c3271d58cea619632ab33530cacc4feb9fd623926d3d4c31b4d485ea619216accb59944725669a98659a2a2cd4c328b15d26a6197489e233c4447252f7a5ee2392b74d4c32dd141cea619072a2e345c447252ffa5fe2392815d4c320555796af288e4ab4b56944725699a9865a628a4d14911c9447e88f88e49be737cc4725683a9865a0aab2d4c32ac957ceaf988e4a9ff53fc4725513aa2623926e7cdcf11c93fd6a618ff4a567530c95954f3a9e62392a3ed4c328f94f869f088e4a01f403c4724f599eb223929bad37511c9467ea61919ea337530c8cd4ddb91522392841c99311c956fe41d88e49fcb225c472503191322392828c8ad11c94de635788e4aa9b1e4c47251d3907a239285bd0b711c94db6b1596249d9b47847668ead22b6481c9918b20ae6b2394357879b2e2942065f58f1d24ce2c84471852111ba247c8408ae91db63ab4b2593c31876401459b915b257e550485c956327925984b9a921f26da31d46ea8ad523a648dcb1e8ecf196e4aa6933851111c64aa48a9852118762c8446e891f21022ba476d8ead2c962fac8028b3722b64afcaa090b92ac63c749e19677057a1254a62954d0e56415c9f19379211241449f68eb5242231448188ebf246a47747ea8fe4aa9b2cdc93392ad0a42237428888e50f2655348028ae918762c845f588e314ca4d24aec95872e6a567490f936d240a56fc63a92a9016643e484155bfa6922cdc29088dd0a2251bcadf9267200a148461d88dd0a22238c15e8b21092a2fac66c8cdb1f66103c2328cc72186376c1908f31294a4224aba92fb23b156fe9f692111d7e47748ff96252415476656a91d2a1074d245329267200a148461d88dd0a32144428e8b2111c612545f591531baa0f3456a91d3246e58f484188e31baa2b548738beb2416438c8ec8fd4a107528c9088ebf23ba47fc66c96152106103ca7295bf2935420693d9080ac1f499c47192a90506192cb0788e3038a358c834560fae52583a954d153058a1254a6283b324ce236412092a9253601ec0e19590acf74a549bb4e85a46e52949b696e51bb6482c66394a31f663a12ac7c5fb2e0637ccaff55098ba254227d6c78b0c7a1cac7d685a31e9219d4ac7870b0e2659ec9d393e329864c2c457967f1ea620a47fe88f1109257b2b07c495216202cc16294c522a6583c7a397631cee023c82b96d10dfd522ea458e7724a9530ea6188e2ac4b31448719624ae174f44b85548f9e1a523a96ad07125a9458e1e983cd102541c66b78d7320e154ee08081032a7537a66f49162a987530c86588e111be0fbc24a8eeea197432c46d92b711bd5aa6b548db321bd3e1e0298f87011e3cc4b54960ca197237c1f794c3275e432a7e7c0c503cd432e865879f1f9e23847c2950d21f60f4c6e788df0a2242548c181c5115e0fbca6182bd2ada0a3c145828305be23747a3881d210a5104b8496fb0df652bc758804928b60c5486f8f0d1f423e1c0979185295955b646f84952a16530c865879f1f9e23847c2950d21f60f4cab68511212a460c0e283ef22b25704190831d063e3cc404780811c32366aae0cb6121964254590950d1b9e2994899920711be0fbc24a95c115aa3c5497c964b0f3e3f3c4708f8521f62ffc9a488d914aa3c5cb7090e723ca47d40e2851118a23c2c7c4946711be12547e788e11f0a432c15e879f2a1a144445783ef298649641dd951305d2596ca2087730ee21dbcae091591f121bec842912511b23d94b8486730cde197480895e1205d519e15e83d3230631d48028cb7198e519c17f8ae900764adc87c8ef7258a2cdc8e5909f1e06581c96b94632c8651bc62b958d1af648348ed9615211239dc7bd550d91be144484a9183038a0fbc7e788e11f0a530c15e8495298a54347a3901b07a620b470d8e6f1e623a94861945b0506031406494351e19386e46f83ef2986543496184951f9e23847c282bd2a16144484a9183038a560cb8f95752636386ca8f88d9047a391c270931728e6587a80dc8df07de530ca8692c31f9e23847c282bd0a2242548c181c52bca560cb8f95752a3e236472384e1210a406cb0f4e6f811e4c6c70d8247019239bc37f54738506430a865c8df0a2207141f78fcf11c23e14a6190952306375446c8fc509c20cfc46e863d2196391c9f88ea5258651cc1458f571b723c2a7f7c3492d3554bea978ae916c2475c7f7526395aa2ba452a9656a0db3c347f1906d060a36fa723ce771c8d3f3ea61924911bd3f6635387250df536fe6df8fd8ae9f1f8c3f2974ea28322bc435967eac1f0eccac150cba1620e4c8658f952e061abc73b8df32b055d46ba8960ea41f0fec46f8495241d4d7e15e84b521a64b549af90709cbf23741dd82bd11be0fbc24a828f2b024644ad791669eef35d46b888df05063ddaaaed6032ab942c68588e5f11b6237c35388e5228242c472f88df11b61a9c472855507de51cc6ea8807101242c472f88db166a237c37c8e910d4e17ec5328b612b2a3f3c2ff926311ca15541f7969911ba0e5c288919f15d21bdc6288c3b1dee29549a48f1717fe4a3c62b90e316422b549fe8f21240e3c5473c970723923cb4acd92d72a4e4794a4b97591d9e428c1ce880b201a))))) (q (q (q (ReplayFast.packedGroup 6 0x481c5328f1525f2592c8f288e311b232dc63a8a552e723c5c5f59497217259a4a31927b23fa5674b1293afad2e3fd6a37920a9b4b090446c824728053f167e288e2aa972cdcaa54fc58aaa3f146d288e10a623fd446f5335a422482aafbc3cd2bed36966d29335255a3f1484a81c5275e37a40598fef079a5b7caeb93aeadbf5b7c7ab919f1b723b1481c81f72c813d5e2aa8f5728f94cd699a88df212a542c1d98fc5038a0b349d78de90aaa0fbc2888ff5271e5594b8f9153092a14bca8f8fe122523d5c11e960f1afe37ea99ad3af11ba4cd47e29095038a375446c82cd1bd2155446f85111fea58149c7852f06920e8c1cb92011de21d34aeb96832a3e56ec74a81fd207211b4a218fdb2a05480684a8fc5275e192c6ea88dd266a237c9c7839707460d242aa8ff50a5e58142889049103a1e1c0e288d9059a37a49008e690fc64ca4aeb96832a3e3a540fe903928861caca81935b1dda3f6a9d7d3af11c215547fc53afa75e3f1491296dea75f4ebc16685551fce433c1e680b31f8a4fc425d84af227237a446f8493271e3fd4aae804f1eae56f48b48ea5040e53929d7c1c51f89433e16685551fce44e46d290cf11ba5c2425e88df0e5615549d7849720925b6446c93e31dd657ecaef50cf838a3f1646d8fc5219e1554aca8deb11bd433e46d8fc511720b3447083fb0aaa12d4867872521621bea7e2cfc51baa23627e2c8db1f8a238431690d52bc6155431e8e790bb659e486d8df5231a237c1f785112db242dc720975f205a04bc7ab8ea92e4a20b47b54e799baa42c456a88db1f8a18f439286ff21aa438c6d28c3b18a22d84af18ae914ca588c8f88e792c962cd489991d123da5b3c74e94972eb2425459088e122360b341e68787269218f487c88db0c5a331c39287130e162954b5d8f1921e64a74413959b17fe380c96b928f2a4e315c76792091f421b2c5a696072e36598c8ff96889f4318f446d862d0e4a46343ec8fa10eae53e47da93289f8b155492488dea1ab369446e55e3abc649ec86a88d8abc7369446e512796422cd446d8b61224d37a66ea88d91bd249ecaf190d311c1578e6ea88d90c7a578c6f4878721623adc7e288db2d4222e43168725059a0f34bb280551e924ca482f93931cc620143ac86a3254a193c70e4e3191b622e4b508e312a063bccae74fc59f8a0e5c1a383491af235dc6ea9095038a35cc79882c511b218f4af18de91d6e15549c28311062e01546f1950320da520420396031fce44a46fc8db91b76123c11e8219020a093c7629141225a134c4b98677240619b2a81c63d0e5650a4a8155e3ae1212d425784bb228342546ea88d91bd249ec47082cd0aaa450446d95e30e5e1cac90980b3009e5ba446f8f572c0a14447fa951f03fa5d42af1d333212a2c846ea8ad51e42481c5b088d91bd249ec97891e525f2592c7ad8bff059a23848a091812dc25c1431e8c511ae635e49628eb70aaa578c909903300aa30ec3338e9725ae238484a8de91baa236493d8b2116c22b5479092f12302236c87c8ae9059a31446b98d79258a3adc6bb8555265250a453290332d9e30ecb30928f18ae3f1a909c8db038a155405983cd11be58141f7955ca28318f43c38eb7117218b439286650cd60154994905f27260f4c7d0831b062958ce62b9632a6eb4c3c395863d26ea1c2c389914124263d8491185a31f5a3d24434866f1ede4d6c7fe9509108657b44785685892a53129b2d3ed26c951e6b8f951eacef59dc31e9478a94b5294905ccb711be482ca519685242d3da67b4975d2ae154be87c952ea84b07147435697a1c65a5a6c0d0b91b015c166289704a98f04dc12094c728495a0e7ab9682a4234a3cb1251df810e0a3c8c89590acd3438c6c0536d98764db2b0fc8df051e0eec04385152b763cd4b0f93cd2e253f3e0648fce9bb702d49be5307a4da237a8fecae91ded4706988962b18ae35ec8e09663241a32dc8fe9216aa972d84991954aa9a351bc8e08fb2ae0b47ecb8290e329a15cde6ea8c749f6732dc46f88e119923eccb9b532f987a31447eb55db95aa475a8c0c8db166e46028f4d2bf2a81449e56a88d91e3e475c893562da7c24b528bed4db22fa58b2829c3d3105a516a6f4c8dd010e145419f83af1bd155065b09540abc750a4af14fe1838a3f829cfc0b30766091cb55939f20a63d1aae4cbeb2bfe572462b91e928de5634aed932f260d595e53293492cad536616594d8a8bf2364120812b28bd3f967f28ddb22295b2e46c929b2d954d966639364ae6f48249b2d365242d449e95f9126a61b0af498651a79ace35b48d35451a12a5142989d32326253a4674890952e6d56a684a8d852b515a26b44966923bd485eb4492172421530e8e094c3250559d6b3a88e2ac6b4c8cb1a50719ae241c2718ce3120f55c0eb8188e49d173a2c9e450138a22404c472548184ae5202938d1d324e14026adf90089ef33de447256b9ad72499ab01c1c52986580a950d09525422392a09d41311c9502ea0592669ee742547b95495a92a23928e8d1d11b894f661d9808727b146fe9918127237e511c95692fe9d7f438c62890b925ae51bc9f692111d7e47748ff920b2c4a5674b5d907d15d14e565909394a6f747947ad53c995d24f249bd5689a3ba3afa930c05124c147768ee94c32d1142dea6190b6ab1f563c4724fad9f5a) (ReplayFast.packedGroup 6 0x3f14aeb974311b94f26aeb88dd24f642545b08a5527913b4e3c3863d1da5575e5b088df1f8a238c1f795d7212a021c7a78511196e2c8463a849527960eeca1b828f29c6564c0978ad51e42481c93d82bd15d24bc48c892f923ca4f9cb258c510f0e3cd496188e29e6b3cd4b898df1279a4cf4b858fe11e2658ec7fd88db224e50cc967870b0e263fc4a4b88e1198e2ffc413882b105a5b847018ef7213e5662aebc8df23aa575c2748e5eabaf0d141a188df11c60fbc72f81c92c76575ca3a4e5f91be42540438f4f21d2238c2888e5e9e9f090446c8f4f048e47327c7c32b00920f247c7540187a650027a7cfc511c60af47a780c7019202d484a88df07de14449a2849504822364123919b20e6466c8738fc511c60af45b090951642090456a8f21240e3d3c52a8f1f25f2592c8f280c314f2031c06480b511be125446c823d048a091c65b8c7509b6475493d940315d229948fe90f90c7a3c5caf3910b292e236c59b9005262e472cb8282ff2d5a2ffca31828f2d2e581c61d946f2c865292839d0730f464f54798958305fe0a3c14588dd1d4a2074407863d2d861dcc3b89646a337238c15e8f4f018e032446f849507de08f412285112336469c7e2909511be238c1f7969918a2439c5b08b2104822b5479092071e9e295478f92f92c96479424a88d9048e32dc63a927b2806438c8fe90f92ae6579c058949723f6518c5ff9023213e5d54b4b8c3b28de4cd28d3c8dd234e4f2c1479581025e0bfc70797491c0e360c2454f4f9f8a42547a791a711be238c1f78e6521c635b46b392b31876314424a824111b20b0c94b85111b123e249a28b2115aa3c849038b61048e32dc63a927b15d24bc487c92f923ca592c83a88df11c612541f78e651ddd41d683a940314aa3bdcb42965729f6525c5ff866f2eb2566cb18917d28c64eba83acfc5212a237c47183ef0a224d145b08b2104822b54790920711b23d3c8d3927b25e24be4b2590f915d2439c7328d6d1ace4acc61d84950506564c8cd8e0f058608f41228247196e31d44708cc72806295477b96571e8e566cb4b946f2b1a41d48618e072109399646f8fc511c612541f790951e9e0a0cac985111b123e248d382c3268a2c841208ad51e42481c46c8b61047a09141238cb718ea1544732907322e65d5c70784291bca238496d8a551e3e4be4b258c5121c649ec9c4940323fa430c532863d1ef6400c78b8bff26f64224b70909f2b3139967e290951e9e469c871834318763144471855111be144424a83ef0506564c9a28b2104822b54790920711b22d8411e8245048e32dc63a8e651c4e111c22e8fed198e4b6c52a8f1f25f24794b258d7317d64f0cbac94632412485c8ff958d28de5a5c85c8f1728062992732c8df11c612547a782c305060fbcac98dd91cca380470493f49ccb154411e82451cca587c6ff8e4aac3f3d3c6ec88e30aa20b0c11e82452c3e29e47e29095047a09144718f4f234e438c1a18c3b18a2237c2888d891f120a0c16184951642090456a8f21240e23645b0824718ea43acb2488e114aa4df478f803b25f2592c6d290c32e862ffc9bd8a6524f65d6478b91fd2dc25cac31e8f7b251e42246d3561fa7124fd26b9cb611f8a42545908ad51e42481c52a8f1f25f2592c87188e311b231d4ba18bff26f6299493d97591e2e47f474b928f1b4d3696471855127113d3e46f88e307de144424a890b047a09147a7824111b2091ca0190951b4a331c46f88e307de14449a28d731e8e587a7a7c8dd23aa0eec9e5828f2b020d1409791671d423d3c70b95d7006e0bfc6fe8e0911de15449585003a0065b0c7058e64ac3f331c4708b611f8a4254590824115aa3c849038a551e3e4be4b2591e52692299478b949711be238c24a83ef11b232dc63a927b057a439c96191fd2bce5c14a31961f1876566cb4b946f2b1a41d45f5959d2c4a482a83accb71f8a31d45b090951642090456a8f21240e3c7c97c964b23ca525caf3970528c641d446f8cb729463f1412088d90c7a238c48582470a2231d4b9c8f0b2416485c7c4962523fe3decb1595ab2111587e46f828f2322587a6b9cb61212a2c841208ad51e42481c52a8f1f25f2592c8f2934914ca3c5ca4b88df11c612541f788d9196e35cc6bb933321c65854628927b258647f4b0f95e718765c145ff8e97251e5a5cb19502b8e5e53947524da59b4a425446f88e307de14449a2849520563fbc22390af25b6560461d88dd299a3d1c78a502b8aa214b48154fef9fde37a41dc88df11c612541f7890b0a2223748ea93cb051e0d14097916721663d3c6fe8f369bd3238c25a8fef0772425446f88e307de14449a28495121637a461d909127964b24097946b283a3cd4907837f2ce543ae25a88e29bd3237c1228fef1bd243ac47184950482236476388df1bd20ee4b2c88e3092a42541f78511082640b487e88e307de192c92250fda6fa00ec87e88db221617ec78a4ec79d8e0af489a4ec791c6237c2888f0b1f12125411e82451fde37a422690eb0772090446c824726fa00ec763974b241e3acc15e9389218619bc339932927ea1dd43bd8f5322fd37a646f88e307de1254a6690af1bd13fbe11e824511be4b0446f88e3092a53341f790af2b02237461d8de9a12a237c47183ef0a224d146d28f4725b63c565b08fc5212a2c841208ad51e42)) (q (ReplayFast.packedGroup 6 0x3e54af98a65235a2cdcb30872f251e1bfc7958a552e7242c490296072b0631d475e8e84a91f2364a2f929b007e0904a478d992d3543de46f828b21ce482447192251de20a3c14196772e8a3d1c46e954d2e3a41a449e82bd010201ecac18ea51e623a8487b938705de5b0c024812f255a376c816915127c2086470590712932471c0df8fb11de95d1647188dd2a9a5c7446f905d11ba2ba4aa6971d16423b6c5b0915b26f630ec5ff88df20d25ca4ba28f8d1d5a592c8c08e972cd24ab409a821b227632dc56a95db2cc24a3cb188f2b240a48dc82b9760a46f07bc9c395ff246e58f452a920b255231d49b6505da0d2417403d94531d415d8646e954d11be5c7483497292e8a3e3459b913b200a4d2453288dd16c25534b8e8b2117fe438c6288c5714aa5b94b03971b241548966b19224a41348244718dc311bd482647192092ec24c8c590805317fe584c15e84bd2ac649ec46e8c3d010e237c65b9397092a55ac29094c718a23d849388d7923223ce456a8c751e42481c8ef959520d256948d7900916c23764a0a959327963efc9ed90010df64cf49f381d51e8e2954a2b83d327c23da478f916722922fac6da86d125f24604532970710962104bac964b1d2e4c44b1a8cc719b6518cae451df857a12548c89039097a094c029932323be416c889823d1f0e3d1c75292cd2d1e0dfca0b93e92841505ea0b8f71018e35da6e1c28f1b8649b2a10d3e1284135de1e880fe9f0f3d847c34d79857a35e46bb8de329d1558e93688dea413238c904927b24da237a904d26911bd47eeaf391fb28c6482490b91ff2b1a51bc96b8bff213d4dd684a9374ae6b4254b9a55c9a12a57227b0d0951ec13f9684a8fe4a92b4254a4a51bfa12a46fa742d0951d09474e84a91d2ac5b4254b164ebfa12a3afab73d0952dcd54ce84a9532a5eb425497a4d65a12a3592b81d0952e053f6684a8fd8a69742549a552fba12a4bea7f5d0951fd5599684a9664a76b42549da566ba12a59aa7d5d0951f554c3e84a930ea1ff425487f4d63a12a358a880d09522013c4684a8f10a5ef425497b5171a12a45c2938d09524e15bbe84a96eeabcb4254af255a5a12a569279fd0951e7d402684a9008a29342548a45489a12a52227bcd0951ef146be84a91aea23f425488f4df3a12a37caa42d09529095c7684a971cae2b4254b8a55f3a12a57caa8dd0952a3553fe84a94feaa274254a894dcfa12a373aa79d09529e5510684a944111c94f8684a93e0a01f42548075413a12a504a7acd0951eb15d8684a9760a233425488c5083a12a420aadfd0952b7d4b7e84a92de9c3f425470f5031a12a40c2828d09520a13e3684a8f8ca6f342549bc554da12a553288ad0952229361684a8d84a2cf03ac076830c9f8b3f148b353c3a786558cb8255d791ba30ec85c9696a6db4db446e4e8f98a23a3a7a7cc5728de3b3c6bd9662a43f487c99751e99642236c59b900523d13f16ad78422a27f1a0c33988d9048244fab65c821103a560a747d0e72b45598eb31920d1d1e485aa07cbff2c6142165ff8e969b6338bc71b85fd1b61425684a88df210a2364a0788e307de5b2a7facf2b1fe9421647182bd11be42147e290951e9e2c84aeb88dd24f62ba476d8ead28b2331c87c90e717fe438c6288c3b18ea2d848ad964b23024dec74b97592d2e51bc8e094c317d64a3cb308a5529a9421684297091f8a425446f8f4f11b6401459095d711ba49ec5748edb1d5a2cdc78490f9092a0fbc5ff92f121c6314461d8cb718ea41248118ed32372299456a8d95202a50e4b6791ed1eb65a1cbac8e9728c65a5ca37920b2c4a4a3c5b096609e9f51646638fc5212a2c84aeb88dd24f62ba476d8f090c7a43e415e88df092a0fbc5ff92f121c6314461d8cb718ea22e431687251e9e20747c18a65269247c497c92dd2bae237493d88df25e20af445c8f4f103a3e0c53291f1092a0fbc74e52dda5ba19ac33b96c32c524224894933718a2575c61d88dd11be11e49bb8d72a66f408c8dc8ad51b2a5b3c8f68f5b266e5d64a319209242e47fcac6946f25ae550474b5129abae237493d88df25e20af445c8f4f103a3e0c53291f1092a0fbc89492449e9f575c46e927b0e4a4bc431688b90c7a0af446f849507de3d3c84a8511298a44cc8c194251fc2560c92c8f8314ca5b0c8f886771d3a19aa899d2f11172575c46e927b0f0e2cd48998e891c6144ce46f8495057a5314aeb88dd24f61c94978862d117218f43c391331afa4e7478d931d2b9a3cc471e96c329ea19dcb4594009d3b5c249229129a25246e474e4f838f0e17ec4168ed31f065b6a899cfc5212a2c84aeb88dd24f629948f892bf15d2237c24a82bd298a44ccad0934921c6314461d8bff1b6a5d645f59459198e439c63a97112ac25b34b4b946f27924702a2cc4b52bae237493d88df07de4924922915b23723a7656a8cb71f8a31d4aeb88dd21c6314461d8b61212a2c845748edb26f65d64a3192f92c96439c5ff91d71d3a3a5cb4b946f28b2315cb15928f26223bdcba18beaa373237c84a91b9281e4a52978d5d711ba238c93d8c512bae23748718fc518ea32dc61d909516422ba476d91e125e22d848f292f92c963d6cbac94631f6651bc96b8a5521ce5b34a1b8b61212a2c8476d92f92c96575c61d94d517fe3a7474b543797d62ffcab054d5a9aa) (q (ReplayFast.packedGroup 6 0x579cb66966918762ffcb18928f1e5651bc9b68ecf2415491625a9163248a4b54a798f409b6b2ffca4782e91b6a2fac1d98c751042238c6e196770506489483490e72a9a5c741478c3b05163bc462890e32e8a5d647a3929b1cde5534b8e9349200a17ec2ff85fd14aa44049ab4e6fabca458c829882d1d4a4c6c73787e926d14d5e84b8ae924fe2c8497c8b3723d24d5c988971126da575ca378ecf2cc53d06aa68d6f043a023c040931b1e821fa492a96b91dc14a6e4718dc315d22ffc1478c3b050659dc05980b5015e3c345b08c751fb2456c94d8f4d262a4ec487c94132c962c848f68f5b23023a5cb3493bb11c6370c05a9677015e4a6ca0982831e1a04bc9129069057a0a2c1478ef12a9a523c41082d9018a3f3c064951322c656449568eb100925cd47fb83111aca3d4cb848e4d210d4eee4708cc927765a5caed946f2cc23b3c90896629d57523c47188df092a3aac1f88d6d2b8a237c7e2891f1f12238c9388eab1d5e4f6ca47922711b2514470f8495057a4464abe8eaf11b218f415e8e871cee415c37f872f29ca02cc06394bb224253faabecf312afa0af4ac193e126fe0154b404d6dab26571446f8fc5123e3e2490488e324e23aac75793db1ada35aca47922711b2514488d8e1f092a18f415e97151f4a5bec74395831e624f8417f8fe3008200ecb848ed9295e5a0475b8df100aa4e5c9bf90871fca40c498788f12376497c3b88ea6ab8b3f1490488e324e23aac75793db11be0fc46b6948f244e2b547908ae911b243e4996931528a22c8497c8e1f18a2125431e922521ce40149a48bff2b2a571488b81d9236a2d846d8952f21a232dcac98a551dee29949bd964b166e5b8401d96072396427cb8292c52c863a3c62b92052476482c6bd971b18ea4f640598df129ca41627e2c8e311be3aac1f88495291e3f14aca901322d53f1690488e324e23aac75793db11be0fc46b6948f244e2b547908ae911b243e4996931528a22c8497c8e1f18a2125431e82bd17fe3f1487195a716c2576c6d8952f196e4f2cb9a966b26f6592cb3096e11e0630ec9ba8e97251e4214b4b8c5701660f3497a92052dca39c499f93649d574824a47922715aa3c8457488d921f24cb498a945116424be447192711c3e314446f84950c7a489415e8bff20d23aac09783f31f8a438cad38b612bb636c4a978cb727965cd4b358d6526f6592cb3096e11e0630ecadf85ff2c624a3c9ba8c57210a3a5c74796e501660f34902920b1ce25c6c9f695ff242e4dfc8ff80552b1a59246df4eaba412238c9129069291e489c46f8f0d1d423aacb4d8d991d0a4824a47922715aa3c8457488d921f24cb498a945116424be4471911b24e2387c62888df0c7a48945ff8f89276a42c480e8f390742438c61d924916c2576c6d8952f196e331c9bd964b2cc25b847818e97251e5a5c62b92052dca482cac6971b241a57fc90b9011223e47fc92f8cd919b65a3442f8e0ca76b237c48f9209291e489c56a8f2115d2236487c932d262a514459092f911c6314424a94690c7a0af4873900517fe31d49da8f8d166e4afcb8891ed1eb65b1c8718b612bb654bc65b96612dc23c0ca31909f2c625a5ca37920b26da46441a8931b1efa585466391faad8f237c48f96c69d0b4bd47428c752412523c9138ad51e422ba446c90f9265a4c54a288b2125f2387c62888e311be125431e82bd21ce2ffc8718b612bb636c4a978cb726f6592cb3096e11e06518c84f96312d2e51bc905936d23224e64b999615198e47ea742c8dd0a425b1a842cbff251e438c63a9463210a3a1480795fe9f8b2374043852123223f1481652f595aa3c8457488d921f24cb498a945116424be447192711c3e3d84628863d244a2ffc1e6901d1e724bd41d090e3187649245b095db1b6254bc65b8cc726f6592cb3096e11e063a5c947969718ae4814b72920b2b1a5c6c90694a1212a563aa50d21723fe39c4b0a936729415b1ea47922711b25144471863d11be4ed47c68c75187a4824574948f244e2b5479088d921f24cb4a34931528a22c8497c9005166e4afcb8891ed1eb6314447182bd11be125446e9191258a5d6465b946317fe2d84aed952f2cc23a5c94792d718ae51bc6bd920aa76b49c424a900922864f6cac996fb1d0e560c82c900f27e737c49cb4db19f1a3eac6d893f32769489e47182bd093e00fc17f831b1e623d1c0409226aaeb0204aba94c72b2a404aa47d20911c648948738ef111be0a3c14582832cee5d14a4788df0516439c90488e3244a3bc414782832cee5d147a388dd2a9a5c7483496c7007e3754aba909b1bb643ec75296cb244e5ce40249383288201ec78690bb21be4ab472a81f92a3d5b1e90488e311be0a3c46e8b6115d25534b8e8b211db659dc8ad96c72c964dec87c828b21ce489477882832e8a3d1c61d8cb7200a4d245ff8ad52bb654bc74b966921ee57cc87b88df051e23749048ae911c65534b8e8b211db62d84b3b915b26f630ec5ff96c72c962b54a978e972cd2576c87c828b21ce489477882832e8a3d1c8348cb7057a35a4628969721c64814b8f82ef1bb63f64b30928f2c62315cb72920b26da31d4059939f1f2a1bfc9f8902aae3f238c1f988dd2a9a5c7461d934917fe2facb8f9479262243a4956840f2c56415ca428cd914ca29548408ebeabe73a8478680912d56) (ReplayFast.packedGroup 6 0x42d490f9463281e39ec46c92692d7618f4aa68db111b617f42ff92df24ce021c29091af2b2a554475e4e7b987639ec7918ff4a81f499c72288d90c7a49a4aa68db111b6401459b8b610bf64d245328a5521f22b545908ae917fe581ab5dcb611c8a2ba49338b211e123b6c56a8f2111b243e499692f923ae4e548f69597292e17ecb5d95e7281e42d490f8e912d2e49a2748c8e3216231d4a685267a4d2391457492671d2256a47b992f716c2524c97d91c511b649fc83594952762592ca0592691d22238cad492fb11b6438c5b08e4515d2295493f93b12c963144a498f73238a41ac47084b5218e4b6ca4a92f724ce375424b8dcf1eb62ffc532954b2dc23c0c82880b529a25a5cacd8c3b205254d47a15051a4d2499c74888e32b524bec46d8dd517fe2d847228ae914aa49fc9d8964b29263dcc8e2906b11c212d486392db1b9e2994aa596e1292a3d6c62890e31e06414487f8b3725ee3614aa69413220e43ec56b870f104e4c94916952b29a1502e46c940b26264a84a6d949723fa579ca0797052d5a5bf2a95d09f2d2d40a624b88e120525bcc7a380392a560124a2d823f04920f441e4946125820614a3b9104a5ef238c63a97372162504c46c526991ba49a497b8ecb1c3e23847228ae914ca54a4a34962321f252dc56a96cf2c6e236c9f78d9523da4d2452a8b212cda525c628863d0a4230f44718bff1d2e4cbc7ec90b125ae3c4270fce1f11b618f46d8548b81661484b7993f1079a522c7524ecb9c3e4bdc31e88dd0a42021c7658135043659c47b0927128a255449a59595222e40249ed567191ba148476588e311c20f9cb384ecb9d964f1497b88e31f1a4e8c392863d11ba021cb7990bb1e8e42aa9e2d2f71d96387c31e8db09d7b0eec75552d791ba4b5c75e8f7c9d973914574926914ca54a4a34962325ee43e4a5b8ad52d9e58dc76591ed166e4d2461e8a55278a525c8e7926925ee237429088e328a2504c7bc88e1016a1cbca728f7ca39f2c848e7959b265e41149348a651c8a2ba49a494b715aa4bdc87c8a55278a32dc8028c3d17fe58c49478e8f240a48ec5b09606a477314462b923b1f65411646e83bb1d553c4663a94d0adfb3a3ca6854b791ba090404394b6a5ef237446c8241010e52da934c8dd11c617ec395926911b204dc97b929f2df949a631e90570bf6504c934872b11ba148404388e31b9e3c4441690452bca12541478ed52afe4e5c6f6970b2b2a4a72934c5fb11ba238c6ea83af11b249a414788dca4d34e5c9349293073a0e841d188e31baa236431e90570bf6504c1d796050a42021c0f595151e72358c7f484bb095e4f4406b8dd11e014f464718dd511b217eca098d8d01ae4a4c9e88daaa5271cacaca929ca993565494e502d810e40b4a6481e52526445a722c8df11c63914471930711b63e348a1926d092a0a2cac9927b244a4fca722c2bd260e236c97d8f8d1c8a238c8a1926d092a49ec46e91d5051e3efa8ead1d524e24c1c46d92fb1f1a546cadf93db2516238c8a18e1f264649b424a88dd010e0eec14793cb2b264e5c0978e17097a014c94294151d4a56bc99e96fb0df636a491f90e92d5202bc84a90fb1fe2074cba9884b1e0a3fca84ad0952d4d47568ea928b18ea4c1c46d92fb1f1a4c8c72288e3228649b424a8b2111c212dcb268f812a2e505456a816d2cca4b6c5b08f2114aa2994b83909727fa3c5c903953b20324794adb9497283a3c346ec958b18a2370c75e930ca83b2384936927b092a237404383bb051e5074b559397232a014c8b093aca3ab238c936927b23a9562eacd927b1879370e96b94d124f64cba945d30711b63e34471914324da4a2c1d0927b23a94a1624a928524f60c846e1958b11b94c1e98395952646238c12996e711ba021c1dd920911c212dc0a68e1f21a60af4b098d6f1ae200ec9428103285641c47c79431281a5b0c190962d0c7a0f4472c81af035a3e9c250849b20c25a4c891561380a62384869814d096e4c8c043961304a63e34aca95672bde40e41fe94d905324d547ce911307a245342958dc72e324e22904d6e711ba0eec90456e791c649ec93688deaacf05341298f8d2b2a57bcab396e7012246fc7505307a60e523c0a688e324f623746f88d751de2238c93d88dd1be254cc6ba948f029a02d42ff85fd24c2094cb7793dd26aa41a481e4ef1a7ba3bc4761927b11ba54cc9aa903d2c2641a29eec8e327ba4ab47be4df191c649ec46e80871be24b1405a85fb28623772962cdf125b6238c93d88dd077630f415e90e7291e12dc991900518a2387c5ff92c511c649ec46e83bb010e00ec31e96fb21a14b1675292c51d662d8494e8db514ca3f7c92b96131d56014c047931b0166520c66496a918ea43ec56a8a552e0e2fac78b967d1e3a4f0c98890b92b4658ac7a74db58c7a46d2a47d48f11c14d1646f8fbf268a0a0c834548f91be49b4471927b1de3237c80988e3092a237414791431f7e0eec7554df191c6489446f8495051637c446f926d24f6238a6f8d397228637c4ac9522591c60eec46e88df24f649b2b3bc8e31b8659dc141922520d20af4873828b051e3bc4aa6948f104236d4663974507ce49142fe85ff2202238c52a91e11b8a3b34802954d2e3a2c842fd9097166e4afcb8891ed14ca42c463a828f18764d248738dc32bb247a45b09587292e)))) (q (q (ReplayFast.packedGroup 5 0x4be45328d9523da4d2493194971cea30ec6d88cb723ae18f49348bff1d2e31447eb969721c648147d996e518ae4e54aedcfd92bb539d69a492671c8a236431e91d71cea5bcc63a95950a4240146d888e121f22b54590926915d2238c5b0952f1fb2576c52a95e714ca415c7438f7cabcf3b6c790932d25f2592caf38b3723ca525c8e55595a4ce40146d891d7164239145748edb15aa3c8446c90f9265a4be431e92692b2a2d84a978fd92bb646d48f2964b292e2cdcaf38a6514aa4d248e5d1cb216a487cb4b94d0ade72364b7994851b62475c31e88e3016623849a0948b2bee013c83456f39b625bcc4715485875e5214933808723ae236431e92690e56415ca6493792b225c0c6c69405074a37cc94653799b625bcc4715485a90a0ebc8eb88d90c7a4de4b7d8521010e238c6d888e107ce4ef40599107254e48fc6c690a1020a041caa2813526563d1c1c18f8aa90b31d49bc9267200a475c5908e4515d23b6c56a8f2111b243e499692f90c7a3c249348bff290a2cdc95f971123da3d6c8669267200a2c847228ae91db62b5479088d921f24cb497c8b37257e5c449348db121c631449a48a65213e499c7228ae92bb5427e93195e7213e3c0cb4b94d0a90b4de4aa694850f7a43026d8ccb724ce2c847228ae91db62b5479088d921f24cb497c863d24d255346d88b612a5e576c46d8b3723ca592ca4b95e7200a2ffcb18909f243e500c53293492d2e4814a37928f187638dc46c863d24d255346d888db23ae499c816928f18760ebca0188d90c7a49a4aa68db111b6415405983cd27e2148404392711c6e238c8eb82bd1c5e4de4b9a8f59220e450c3de97272142443c09a812f284e3a947508f39052649ca816d02d1d7951be63a946f2416589452a960721ce590a816c521026a086c816528fa4ce2c847228ae91db62b5479088d921f24cb497c926916c2592c31e952f2a9a36c4aed95e723ca525c5ff9631213e487c65b9697240a438c62894032692299446d9005166e4a3c62b96e524163f5491a8a552c0d38deadf8e371c72499c5908e4515d23b6c56a8f2111b243e499692f924d22d84b25863d2a5e55346d895db2bce4794a4b8bff2c62427c90f88db196e475c7b0900926ce5654b948ebd1d5630ec1d99084a807391446c92690c7a475ca0190cd1fd64de4a1493751ec23ffc3f0974eacc349a447184952cee430a7c5c52b1f15576e46c90f916422d84aed9660a72b2ffc94751d79c8a2ba49338b211e123b6c56a8f2111b243e499692f923ae4e548f69597292e17ec9a48a6514aa238c8588c750c7a49a4aa68cb72d7636c45b091fd11b62cdcaf390052396) (q (ReplayFast.packedGroup 4 0x55d409b82411baa531c9a592ad04365cd48078f312cc14456471926723ae445446d961124d2438c6288137206a30ec7228ae916423b6c7568bff2e6e2d848ad964b23024dec74b97592d2e5342845c8e323ae3754934954d21155846b0882bd11c5584693391d7222a236caba813711c612d41f38241092e49a4aa6961122c602d42ff85fd25be524c01f90d326be59dc7988f472b4e59843b7953ca2c7238c93391d7222a236c8b18f7720b9458e93391d7222a236caba88e3096a49a4aa696cb22c64b52a49c8e3096a0f9c8eb849724ce49a4aa6905d028a112c14c844329264d9ca8b511591c612d48eb92692a9a3e343928f3f222a3eacadf93db057a4a7ca92511591c60af447183e723ae125c934954d1f1a4bec88a92ad2042499cb2f92db25e6391439284b517fe5cdc5748b211db658048ad90bb16c246d497c8a552a22592c9bd8a651e8e3a2c981953518763a5cb34969729a1475e46c863d23ae36c47ec88da9b6336c465b91d724ce2c847228ae91db62b5479088d921f24cb497c92691cea30ec7848beb1e3a438c5b0952f2bb6592ca4b90b92b3a360479592051f665b946288c56abb7236431e95da9e1349a440e91d711b218f4784872b26b2572c3b591190df53c267228ae924ce2c847848edb15aa3c8446c90f9265a) (ReplayFast.packedGroup 3 0x52e48348ea11dd24ab4a445083a3ae238ca5c9083222a23848e995bf27b6471493391d72aea04dc81a88e3092e43ec01f904323ae499c09b9035238a445447091d32b7e420c87d803f0112238c934954d27b60af424b8e451d6a41749a2828329764ab4a7b944d218646f4b9a8f551aca407c84583230fce1f8489f859f1c921d44727916f243a1c848cc5043a0863a9406290532bc943ee04493db11c6475c24b8dd524d2553440e90fb201e45c4a7f87cb2a093a9647192692a9a445447091d32b7e4f6c15e91c523ae3754b658ea52d0a597ca209012a107238c934954d222a23848e995bf27b60af4841926723ae))) (q (ReplayFast.packedGroup 2 0x499c8eb911511c255d447192692972125c82e8f3124d23914933954d23ae04dc88a88e128be18f4aba88e329724174b659069092e37547508d6907e63c1c76482bd2cf659dcb3a86772b4e5c24b8a866b0dee5102a2fc8e328be3a82798c03f057a3cc4b3b82f89d4349a4933954d2106475c88a88e111c6) (q (ReplayFast.packedGroup 1 0x238caba83f12106475c88a88e1026e125c934954d0506569ca4452fb91b64bec7c687251e7e3eac8479013238a56fc9ed924b2cbe4a7c94e8d8eaaeb) (ReplayFast.packedGroup 0 0x237c93391d7026e0904471849724d2553488a88e125f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000410088040000800800010000000000000000040a00004200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000410088040000800800010000000000000000040a00004200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000410088040000800800010000000000000000040a00004200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 58, 77, 79, 86, 156, 175, 187, 206, 215, 219, 228, 234, 250] 0x4000410088040000800800010000000000000000040a00004200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
