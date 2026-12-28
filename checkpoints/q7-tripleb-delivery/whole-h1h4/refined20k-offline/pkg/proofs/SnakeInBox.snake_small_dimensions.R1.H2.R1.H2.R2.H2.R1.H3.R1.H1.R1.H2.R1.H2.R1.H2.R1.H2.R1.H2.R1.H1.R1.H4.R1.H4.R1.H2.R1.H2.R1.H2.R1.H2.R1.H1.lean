import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc4581300)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17e2ec4f89b)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x141852))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123896)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11a804)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x10d197) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce19431843) (leaf 0xeedd63aa)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae35469893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b634c6585b)) (.fork (leaf 0xea1cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe75c738c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdbdb035e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d432835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbcd722e2)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12d8aa)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c234467891)) (.fork (leaf 0x1ce1dc37867) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e42c839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec578ab)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a625c49883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x128820)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac3182b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a452889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23bc678af)) (.fork (leaf 0x19623c45883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd7da8248)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023846e8d1)) (.fork (leaf 0xea1cc32835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb7d68236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722844c889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12c828)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21a433865) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x122814)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xeb5cf252)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1da1b435865) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c440871)) (.fork (leaf 0x1622b45288d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x145683504))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdf5b724c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da394718c5)) (.fork (leaf 0xf21dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc0d7a2f2)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef25c)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ce1bc34867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43b839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17e2dc578a7)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12e25449883) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf37c)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235462895)) (.fork (leaf 0xf21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x101153) (leaf 0xd5da4246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be35c6785f)) (.fork (leaf 0xf21d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb5d64234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b22644b889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf0dda256)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635469893)) (.fork (leaf 0xe21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce31c53867)) (.fork (leaf 0x2022043c861) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcdd94242)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc39863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe95cb252)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21b43582d) (leaf 0x110619430))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x20238440861)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d88a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023e460881)) (.fork (leaf 0x11219b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf8dea25a)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ce19c23827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x18620c21803)) (.fork (leaf 0x1c629c51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c71867)) (.fork (leaf 0x1021f43a86d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021c437851) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde19c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1de33c5786f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d432855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb9d6c236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf4de2258)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd1d9c244)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xed5d3254)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43584d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2bc4f88f)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63cc69873)) (.fork (leaf 0x1a224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xee1cc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfc5f13e0)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1a433863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x79072)) (.fork (leaf 0x1c22844f899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43b869) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x11f80e)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc35867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21a432829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x720dc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a472869)) (.fork (leaf 0x19226444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd4da2246)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4d62234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422644b889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12b8a6)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b6354698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de39c63867)) (.fork (leaf 0x2022043f861) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121892)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61d439853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x107145) (leaf 0x1b235c6a8d3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x111195) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x129822)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235c63897)) (.fork (leaf 0xe21b435865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba16c2a853)) (.fork (leaf 0x1762b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f63d479873)) (.fork (leaf 0x19e27c4888f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdc5b1360)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1942a835) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbdd742e6)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf7de825a)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e234467891)) (.fork (leaf 0x1ce1bc33827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x12620c09803)) (.fork (leaf 0x16629451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d239c53867)) (.fork (leaf 0x102a03) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe5dc4250)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3182b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba15426845)) (.fork (leaf 0x1d22c454889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1de39c678af)) (.fork (leaf 0x19626c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd8daa248)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc2a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb8d6a236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf3de0258)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635c69853)) (.fork (leaf 0xe21a433829) (leaf 0x107607262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2b452825) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd0d9a244)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0x101147) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12a8a4)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc39867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11e80c)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x87)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf025c)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ce1bc33863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c48821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a859) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc758723e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13683c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1622bc568ab)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13625c49883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a452889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19623445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124818)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d439835) (leaf 0x125643274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb6d66234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722644a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf1ddc256)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635469893)) (.fork (leaf 0xd219c32849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x20220438861) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xced96242)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xea5cd252)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2f4568ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12689c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d2394718a5)) (.fork (leaf 0x108175) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbfd782ee)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x20238460881)) (.fork (leaf 0x14227c4d88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12e82c)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1322240c809)) (.fork (leaf 0x1c62ac51883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13783e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc638a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc568ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023c4688b1)) (.fork (leaf 0x13e2444788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xbbd702de)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf5de4258)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb2d5e2ba)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xee5d5254)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e638c59873)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12781e)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239452865)) (.fork (leaf 0xfe1dc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f2fc)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x5d03a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfcdf23e2)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7506a)) (.fork (leaf 0x1822844f899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x104177) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc4d82302)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c5d89b)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a432849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc53827) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15226444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd45a1246)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb4561234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x112a23)) (.fork (leaf 0x13225c4a889) (leaf 0x149862))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12b826)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae35469853)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121812)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f636c6989b)) (.fork (leaf 0xea1cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x103145) (leaf 0x1be36c678cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10e195) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc838e)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762b4558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d42a835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbd5732e4)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf75e725a)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234467851)) (.fork (leaf 0xde19c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11620c05803)) (.fork (leaf 0x14e29451883) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d239c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc8589310)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1722dc5a8b3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16626c49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1288a0)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac2582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x1722c454889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x142854))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd85a9248)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8569236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b22844c889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12c8a8)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a433849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122894)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12a824)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b43584d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e440879)) (.fork (leaf 0x17a2c45688d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc157b2f4)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7)) (.fork (leaf 0x17e27c4781f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xfb5ef3dc)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c2344678c9)) (.fork (leaf 0xee1a433847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc35867) (leaf 0x115623444))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c578a7)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16625449883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc037e)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd65a5348)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6565234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1422644a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf15db256)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a433865) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043c841) (leaf 0x140850))) (.fork (.fork (leaf 0xc214426811) (leaf 0xce595242)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee1cc29833) (leaf 0x138840))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b435865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdd5b324a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d2394718c5)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbf57723a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4d897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf95eb25a)) (leaf 0x1de33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12222408809)) (.fork (leaf 0x1662ac51883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1021f43a83d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63cc5d8b3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe6dc6250)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12581a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21d432835) (leaf 0x128649276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba56d236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf55e3258)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635c69853)) (.fork (leaf 0xf21a433829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd259d338)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb255d2b8)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeddd4254)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de33c5788f)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144858))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc357f23c)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfcdf225c)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1a433847) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43b859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11f88e)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394568a5)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622a453889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239464869)) (.fork (leaf 0x1922a444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xd55a3246)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5563234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644b889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf05d9256)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c53867)) (.fork (leaf 0x2022043e861) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcd593242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x109145) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2644b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1298a2)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43584d) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc558a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x143856))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdcdb224a)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11d80a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc60881)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf85e925a)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e234467851)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x14620c11803)) (.fork (leaf 0x16629c51883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de39c718c7)) (.fork (leaf 0x104a07) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63746d89b)) (.fork (leaf 0x108a0f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe65c5250)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda19426845)) (.fork (leaf 0x1d22e454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1962ac45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb956b236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x10ea1b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf45e1258)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd159b244)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x104147) (leaf 0xb155b2b4)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xecdd2254)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2c45688d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63cc71873)) (.fork (leaf 0x16224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe05b924c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e88c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfbdf03de)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c64851)) (.fork (leaf 0xee1bc33847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e434859) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2ec568ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16625c49883) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe45c1380)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba35462855)) (.fork (leaf 0xde1b43582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1722d41c835)) (.fork (leaf 0x1722a452889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da3945686d)) (.fork (leaf 0x13623c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x124898)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11b806)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b22644a889) (leaf 0x14a864))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf25dd256)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c698c3)) (.fork (leaf 0xd219c32829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x20220430841) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xcf597242)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc39833) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728e3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x10915f) (leaf 0xeadce252)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x145683286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdedb624c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239471865)) (.fork (leaf 0xf21dc39867) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x5)) (.fork (leaf 0x14227c4d81f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xfadee25c)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021fc3785f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1378be))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be35c678c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14685c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe75c7250)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2444788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbc5712e0)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12d82a)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x15224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe615429813) (leaf 0x123816)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb355f2bc)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xee5d53a8)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1942682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee35c5b897)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12789e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc3d802fe)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x6604c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ec41882db136e0534387812b02f90c8e08a817c862f1b9c3728178862322ec438430b906e05e2184c69f151a1a82181c11302f90c0633f8a8d0cf90bc64d489af14210bbe3dd87fc85db05840be42e1846227f2116c22d13f9044608886351401021e04385bd13f50a8616f82a0829b21a40a6886e85b727ec4db870885a7062436c86270c410b3650286d913362602165c9f7048201c405642c993fa09040c78232858f18fc34f42c590e22a8443742c39366207c43442c18ee21dcc50842bf940a261c5568982857b27dc03e824101590aee47288e702f10ae64d98a04856f0f4415ac4f9096d0ace27d89c113f50a9643c82a4856322cc4588a1085530e2c1b882a786820d0c0bb415982b22164152c87d02f90a8e35183d109161182150c2d702ed0a7e3548a8b0d450a7606b80d902f50a6e3d6893112090a461e588e314010a161c589f682b321540ac8858850327fc4fb8281072e05dc14682f684fb09f4141c339066a05da140c9f7072e09fe03980a884fb0b64105427b9cce39da0e2c1c5198909e60e28cc284ef07146604275838a32fa139c1c5197906ae0d58bdc84e306ac5ed426f83562f62136c1ab17ad09ae0d58bd4837306e45e7425b83722f3212cc1b91795095e0dc8bc8849b06e45e341c183822ec2125c1c1175d08de0e08bac845707045d5422983822ea20f2c1e516ad089e0f28b54844b07945a9422383ca2d420dfc1bf167107560ea8b288437075459341df83be2c6a0dbc1df163106ce58581b3036e2bf210ac1b315f1084e4f885a084230a6c3d78a00841b0b44230420b87060dc2104c6a914f61a9a0fec9f7007a02a20f9c63b0d4d07be356862d0d090786304860b142100fe01f8176819f033c4fc41c59972000465d402593fe0bdc01282fe83832e940c48ba683732f0c5e281258c8604944fd41b5976628cc5da41ad97be19845f041ab97a206745e9400b96b6002c0f181e5171a06ac5a48b5716ce002c5c78b6d16ed06ae5bf8b7d167e28bc5a0400b83de07cc0f28b5903c62d2c0f08b3d03aa2cbc0e281ad036a06e40e081ab001639d47398abe8017002c56641ab83562b6a0e0c1c115c906e60dc8af2836b06d458141ad835a2c4a0e2c1c5164107ce5ad8b6a83df2db45bd41b383662b9c0bf8ae8836706cc57541e5969a064c5a741e3837e078459d41bf83c607940df81b703662c345878b0715f62bf457b8aeb01362ba20f2c1df1639078e0ea8b2a83c307840ef81c5163d07860ea8b2c83bf2c540018b1683ab2c8c0c18b24838b06b40df8b10835b06d40d68b00836b06e40da8af0837307040dc8ae2838307040e28e731ce22af20e2c00b159507060d58ad8837f06b40db8afe835b06d40d68aee836b06e40da8ae0837306e40df8e711cde2aea0dfc00b159106e60d58ad6836f06b40d98aec835b06d40d68ade836b06d40db8e6f1cda2ae20dbc00b158d06d60d58ad4836706b456e81b3036a39ac7348ab4836b002c56141b383562b420d6c1ad036639b47358ab68367002c56241ad95a606ae4f98ace801727bc5604009801229dc00541a9801229d400541a7801229cc00541a5801229c4005419f801229a400540078012294c0054005800a2884003419d800a287c0034193800a28740034003800a286c00340018002286400141898002285c001418380022854001417f8002284c001417d93ea27c4506417b93e627bc505417993e227d4504417793de27cc503417593c2002a0b9c9dd001505be4ed800a82db2764005416b92b6002a0b4c8d50015059e469800a82c7234400541618fae001a0afc7d5000d05763e9800682b71f4400341598f9e001a0abc7cd000d053e3e58006829b1f2400341498f8e001a0a0c7a3000504f63cf800282771e7400141378f2a002a09ac793001504ce32b800682631954003412f8ca6001a096c64b000d04ae32480068253191c00341278c8a001a090c61b0005047e30c8002823b185c00141198c26000a08ac5d5000d044e2e98006821f1744003410b8b9e001a084c5cb000d041e2e48006820b171c00340fd8b8a001a07dc5c3000d03e62c9800281ef161400340f58b06001a071c581000d03862bf800681a715f400340c98af6001a063c579000d030e2bb8006817f15d400340bb8ae6001a05cc557000502d62a980028167154400140a78a9e000a050c54d0005027e2a58002813715240014099800e151c0024097800e15140024095800e150c0024093800e15040024091800e14fc002408f800e14f4002408d800614ec000408b800614dc0004089800614d4000407b800614cc0004079800614c400040698a220022033c50f00110196285800880c7142400440618a0a002202fc3b7001101761da800880b70ecc0044059857e001202bc2bb00090156142800080a70a0c000405184fe0002027c27d0001013613d8000809304dc002404782660012022c1310009010e09580048083049c002403f81fa000201cc0f5000100d604d80048067025c002402f812a0012016c091000900a60468004804f0224002402580ba0012011c05b000900860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1c65a422b84ee08ac24f8ca48457001c659422384ea088c24f8ca28447001c658421b843609bc0ef8bbb04b1086e0d68be6842b0854136825704562ee210ac1ad17c906de111847f091a086c0db8215092d14c601e89f688b738542458e1685ff238431586d90a150a1e6d0838d1b3d015e00089ff05fe009402b828687cf0f9c4fd403f940627f422d846102a600fa297c0010fb61ef43d2452d93fa05140d144698d5a11a228ec18300e201aa20bc183010a01aa202c18308090d8e20b8a04801300241b142b7856e281222bc457140508ce4fe822f147a08ca0d4c389035211cc28e452b8f2200244ab88cf13c912fe25f8a0486cb239c1b2409d83260272294c4bf140912de25b8a048a4f1c444fd45258e1a27ea291c70f13f5148638589fa8a3f00043d2451b920a280228cc1a90a3902b605689f68a2f064c2eb451580020a1a289c0030b0d06260cf88d681ff062407f43bb833e0eea288c19d0cb1143e0c1806a815302a44fb40ab815627da057c0af13ed0bde17b89fe805705fc01542f585ea27fa200c40114010ff61fe8a0087f70fec50043ff87fe280209cc19d0271116622c8a028a1b116c501450b831218820fac1f513f507de0fb89fa83f307e44fd450985fe27fa17ec2fd13fd0be617c89fe8a0f1184501450592122802281c90b140114060d489de89f7260c50244f780122792278c97f140913b64808a0089d7262450244e7930a281226bc9811409033606689f8897312e450244d3846627f211ac23513f9133e2fd89f88983060c2ca44bd8bfe27e225dc5f513f110e62fb89f8886717e44fc42378012148a112c4330872283a01ec03d13fd077e11b822517362e745c98b9116da27dc06f8b7d17062dc45ad81de844b08945b68b7116b6077a25ac18104be08e2173c2e305ce05da161c7c1058512ce60886b5182512c61e4817681a303444fc41f38d5a07ca257c29f02521ac40be4497892e2c221e6c3cd1c7512b61e68e38844b08945c4448d891a2cd223fc47f1685102e101820113fe05ec14a840b05fd12ae0c680748953073c51a81d2894f0e2c4ff44a59a560c84696407583060ce403a44a398c21c7c63144a19af621fc6be449f993e078c64e449d98de31c46308c6318aa2944626449b8e1227ea17dc2fb13fd0a164ff82ff144a0bea0fec28503f9117e15384c288af117c52e845687f3280414c84e507f1126643d887714210d7e40f8823056b0ad4502426994020a5421683fc816327dc0588a250159098e4fd85b905b5078e4fe826304d227ec3c789f8834727f4122822e8343068c0d08176838316e42fa41bf86be28120dcc6410d3d06d60a2822e835705fc2ac400b836a12640d581b903aa2f040e0800b16b606fc5b18b6d16e9002e5b681e316ee2e2c0058ba2893306b45f541b597fa2fec24c81b517d912660ea8bbd04b609c4125c1ad17d107561258499044a2e2c0ea81e316f112665d08225170e2df45bf8b9f172628c45c8422583aa2db45ba41df83662d7a0eac1b3037e2d920d9c2250932126c0ea81df092e06ca24dc48d166d126623f8b44892f2c142b88b06800f32ac0038cac892b33940028ce6892727fc67982dd19e90ea624989f91b560ea46d644939b5623346d6448f891e2804705894f1c19123e70583db1c190f361e68e37086238d21e6c3cd1409089e72b81a91cb1079672f80091cc1078e0df8b6903ca11fc0f18b48837f089c247848d037d123e23f8b46891b2cc44fb807f1665120e66b87c319b107c60f889fa843f318410f8c6288ff2cfc0438b4080eb01d4035447582fa064c0bd44718f5a2172234c63b0d49118e21889630981057e405881102f9055e500815f02ae241222ec125010e1c140f84331866227fa22ac9fb13f216b42fb810f0e1d114e6f784371be103de351812901ee05f2224ca01120e2a74484444793f2041c08985f682531a7c09486a2888b0ccc194817a87df27ec08d83ee83f707ec4fd420d9406121c106443189a6106620c8a00884f12f450244199332135c502440b93fe07fc100820502f60c942058a0e882f265446c898880af015c0bd441388ce11cc507440f89ba08140e7440b93fe119c19382fe880b06140354173885a10bc0bd416782ce04dc0b98a1088070f7c1ee817687e7216454e885a81fb27e42fc80fd0be90fc64818a00875721cc1d5886887df08040fc43e783e207dc02183e3840605ea1f0cdef126a37c20e8c88b111e05f20e6c1cd145207421edc47114050f66501845f14c211621e7c4a304590a461488458879b38d44ce8e3687971a9c53c86a486c7230c1b143c3982e30b21e0cc61040e318a163c65b058d0ee64398a7d10d90ede50183d1090e0eba1daca0307a20ece24483ae876321cc53f8870845f08bc4fe43638f220d8a1d7c4571405069670f81a51c410eb6525822e8757041c17643558f8226cc1aa40d581aa27e21d2c37314ca0dba043c0870b7627e21c2cd4f1ac50de66db819f1b710d9e720836686ef1c4c4fd433d867a392a1b3c33d1c910d9632d863f05a50d8e4e789e486bf130452484b686af0d5c2fd423193fa08c4523822c86af29e42fe433f93660cfa1aac30b10d10d3e3da8870869b135425e434b9bde10c46f8434992b2115a1a3c80714f6201219fc7c110d10cf672281a71c8d0c2e41c830a8677)) (q (ReplayFast.packedGroup 6 0xe1c1bd466f8bb6177c0bc466d82ba052443940c38186038c21c439393ee0e4c07980ac8cd7133c05f84ba8cd31f04495466793fa052c132823087b70f6c5004605855e1452262c4c50985180e3028603142117e608485f88ccb27f4122814505c111be501814508de1162331c6ad0c721aa232ec6ad0c72082232cc8d909f5195e24588008c8726cc321465589f2130a042c08500d501b6040806c8ca7106428e807103b2073a2f0c9fd04ba1782087c2d913fd0416082810f08711946356817c8c9f1abc351464d936e192e2dc88688213042407d84388c9331843928c6283672db40d946479a16347a322cdef129237c2011c0ad004602a20b8cc1102e2304a215c42b13f5190e15283b9058a1ee42d7817c8c7716d40bc46358ee21262318c41f14b2108a315c87d0b5e21ba313cdd51bc91896393817c8c4730443608c128c4330dc61f461f89a2130a30ecc610e4e318a0e8cd7b03a235f230dc10701f6216230cc5230256126a085c85d0216215230bc49910e5065e0cb819902ed18560c5818d02ed184e4008a9f1005182e6638211199110ae2d8886f022a148a214c42b08511826439810710d117fe123823d141d142e311850a8bfb26dc2dc82630256148a2f4c7170bd117ee2b789f88bf3111c42c45f78d5a1aa43508661069117d609b816f142117c65c98b9101d203bc0bd45ef8a1605e22f6c17d054a1ed443a45e98e3a28422f2cd5f0bc735cc6c3406d80da143a2f0c14b0459177624385068bb3032405d84388baf175c152886e8baf29fc2d885c48bab0e1c1b840d38cfe034c34245d3950a1a02214c429141d085610a85e88ba31c6c0be45cf86ea297c1b845cd8cb6197c0bc45cb987e31522e4c599098116ee50184890b750c0e4fc85b910de053418184ce8b8f030405645c393f2231c2e145c5854a05f43da88728b8727e42dc856f097517064fd86390e32149a25ec4bd14fa10ca1ecca03028a280c23783d88b7f135425c45bd8b6a13022ddca0302960eba2d5c9fd047a094c26944e993f619042dc89bf0935106627484188b53205c4098a108b4f2804319894f0a0916964ff847700760bda0fbc1f5146e07da1d9c13f076510c624584870ff903c607980f1141d109e4ca8a050862061c21345a392aa06e20a1c14302ed16864a886b30d45167e12e82388b371ff4400814901ed165e0f180870975165617c8a5705f9164e318817c82b714140ad83f08b23236c46e81788b1311b42c4452f91b614ba2c7c931126605f22c6c3d7077a0f44500858b932e135a297c7ab0a5d162622c8a3f0a0d12c61e384b08b0f0a3428a440580e210122c2c8d9052214fe2368a0085d70ba417581768a77237c47081788a73237c3dd851e842308444ff453788da280c1de820c8a6b355c6b545339a62351a24fcd071a35124e6838d2084e709cc249449798ce31f224acc671905123e1358c50891b30ec62844839876315a126c24d185911d65f88c0884b32fc46014223800e127c6994007800e125468e400788ea088c12c8007199d11d62418d08844711d4111853b192911d6199853918fd0cce194853718d10ca6135853518a509ae1358533187909ae1268497185d09360d6826b183106b60d6824d180906b611481ad17e501ae0c18073033201aa13dc333101e20641948474842b270c2d241b383662e0c10a848f173108a60d9822904f62e121e6c48d079906960d2853e8b07123429f45819bd637f22bfcded1bf515f66f58dfa8af737346ef45799b9a37722bbcd9b04f115d66bb8d8c8ae735e46c545599aee362a2abcd4f1ac915566938d3c8aa734a469e45519a5234fa2a7c2751a25071664481c48a9b322c0e2454b98be31ca2a4cc5d18e5151e62f8c748a8b30d4623400b801630922a1c00b184506ce2a181b316c1150e5ae8b7283cb393c0f242719c9a079212dce4f1ca5092e7268e5283ab0754606421b83aa302a005c1d50016303a0efc21b17e907562a1824b04e2096c0ef81d5177d150e10d8bf88a83086c5fb41e59ca2079219ece4306790f3671983cc8a7f38c41e644ad9c5e12b229ece2d0959069670481a4891b381c0d2447f9c0612321d4ce0108fd09e66d4827884ef369c13b43799b4a0de41d48db086f30de46de449f9a3212562418d0484eb335413a426f99a609ba136ccd104d9124e66682588907001c24984951996120c66d4495892a33a2249c49319ed071664d81c484af326412b422b992e08aa139cc930445001e29d8273000e324424f8ca0800f001c657453b98f614e66328537989e14d661c85339856125e60a826b980209360d68bee84532e5c10a41ad891e06b4135824d176e2e5411441ad835a2f8a247cb8104f72d745b741b795ee06da113caf5036d079613d81e5044e39720f2c1e51cc909ee13d848f044e396a247c1e51cc506960d28e1d091e384a0d2c1a51c4d12362468e1b091e3842246c1a51c4911fe23f8e19091e383a23fc1a51c4509e613c83a91b6909e61bc8dc084ef09dc1d48db284ef0de46df427584ea09dc2418ce284ef12546784275892633fa137c26f04ea120c6704275892a33ba137c49319f909b6136826f0906337a137c49519d909b62498cfa84b30964136848319b909b624a8cea84b3124c67c41c5838a096424f8ca884b3001c65b425784f2095c24f8ca684af) (ReplayFast.packedGroup 6 0x81604183e683ff08140ff8a0e83f327ec100811b03f118b636c86db02f1144631687190d5a14423cac1e305911e4e4fb82410f1f27dc06b8732872b0e6c1ca460b991e094464641d58c1607543c48c0683ab075460f47899822304c5218bfe8bdf14ec2f7460d847e051425a46078c0e18340be475d8eba0eba3c3c0f9024205e2373c5b90dcd1e162dc866a8f07281446c869c84ff27dc13f817685570aac28a478193fe11b414782f68eff1f0c15787fc8bbb0f442ee409d90d22a94435402f91520b741b8402d91920dba013c02d005e009c04e4239829608e23bcc9fd048a0eb23bbc1e304be17ec35143ad93fa0eb41704775871a27fa3b2c56f0ec91dbe4fe8241045d1db645f876b91920dca3b4c2a502fa1ee443943898712283a3b3c9fd048208ba3b2c78b0371152e413854a8ec7318410c8c628a97265434e45478a96151c6308c6318b231345288c4a8ec3100c25b43f19402265c1f846d58482063c11c42c792aa0b1a34eca0509ae2a64275457b96fa2d6c0d9457993fe104c34e4287850e15ea13cc2790af509b613c8578845708ac136421b8436307a305c1d5184115ee36a857a86f31b546ed427586f235fc6ca426f84de182c13a8d148ebf09bc68846d784de343a1bcc3790dad09de6cc82768ebb122c50144ff938213fc4fd425184a227da3adc9fd04821854269459f8482052c2cf45bd903616642de4759940625641de85068d571aac50146598cb228122fec5fd13f50ece1d98a028b4f11b42d34539906e14e22c4ca0305b21622230c48b08c10a6e14d8a008c0b27dc1c382bc85c70b8c3024709906616f21e6c80f088a20641e644539bde37c422987088a5f209429745378a6e280a109c07f042511d619984748d231a444fd4757936613aa3aac99b09cd1d4e1e983d502ed1b1e18b86c68ea328144cd86d9057d1d3e20185148e9b2654502474b8a7613ea3a4ca05103e26cc32c474794060a843a2c46d08b118161e986048e87365c13b47418ade1a7a11dc2430476283a39fc81f136e21ba39ec81f1409038e35886a4817f038c05f86a88a1718dc285473b8336195239cc241039d1cde1d1837a8e6b0a1c2bc40d18e520cc4507402993f2034451380d4804f009c01481ce8e6727dc03b80b083ef360c36b8d9306f100d649f8df0806707dc4fd402f805e00d40e7402d805a00cc0e743e7803e00644fd825f07cd194635886508e63213c42883f08e5f04c40be472d803e00742f889f68e57268c28043319a560cc469647299a5a34ac19689fe8e4f34ac5318d2c8e4715bc400472193f2230425d45258a462a2429242dd85ba27fa38fc42901ce03b40b9471793f6312c251871398aa31aa114c9f716da08a21f1c20107c5016620d805908451c46500862f07e11a9e35686390d4d1b9e4fd866b0c320c0a16dc9fb0b6e1b9c16d470f905e20cc0bc470d906616dc26045059402265c282402b82a6003416f803100551c2e01882f6893b31c424e8c4b18a90d5e1ab89f88c9326cc1b1402b805605da30ec6490c3a05f2384c43d141d0bee4ff82fb14aa0be2191c6190a460c8c436440b88161c1e23689fe872b0e5450747038daa376237fc489084519b633683468dfb22ec43446f98df22802205c40b13fd01fe03f89f68b2b19dc001817a8817165401b840a8df3146c5438502825704ac35246f58f7e147a0fcc9fb03f228b40fa46f393fe00dc1cb86dc8ddf27fc19783970dd700dc17c46e9806e05ea293c1e30a4d1b8e46c89b313151b8668b8d371a06127a2dec5db0b791b7e054802d0155193e3be864e8dbb27fc14c846d05ed01160e58045039d0a4e4ff82930a1115de2b78432822f036c06e8a0e8203040407fc11701fd0fe6500846d07f108a60d982290ce62df22a0c4d10ca9116e14185d485eb27fc17a8a5d05f90f360ce817c844f089c1e64287850e15da1d4c22707510de614383788667116c2a042738c1609ca136c60b04d906de22d81b70666320a137c60b04dd153e305854e8437116c10d41df88b6077a0eac45b03a9001e22d860b036e001a247c45b036e123a194c45b036e0ca2111c1b708b6182c1118d468d1306dc22d833318f9093622d81b7049906b622d81b7035908a622d81b7045106ce22d81b7036509ae22d81b704d6315a2a2c00b0a89160e1138582834b089c0d2447f844e11fa2bdc6890af515e6344857884ef0a1c13b4279850e367413c46d78d12372236ac6891b951b4e4fb838b00451b360a8815302ed1b2e1e08c6e8d9320ac41681788d8f26d432cc9950cb11a1e3438a870d0109ee695827b1a591b164fb838b006202a2361c56f12aa1ff235fc5b110d908ce4fe824104651af607380e50825141646c858f0a0908d64fe814b04ba08d235ccdef0cee37c235bc9fd04be134a357c1b708b606b425983c28d5711dc0a286a188b229b4286469d85f20c6c18e8a0e8d371f7445d88ae8d2b27dc0558a29015d15762ae855b03551a4e03b820303a51a462908a9309351a3612082328cf728044ca87ab07e1150e46488bb0749002e22d85430d1a2ffc0b8867b00151a3610d800a82e305c45f646899406370c1eb8dc488b72ecc0888bb4844f116c50141b7836e14c41134287850e27fa33dc1df03a919e6243841a8cef25244a3817c8ceb177c2b481aa8ce72e4c06f8b908ce3))) (q (q (ReplayFast.packedGroup 6 0x14ec34e438f85b21e9a12dc4e1071d079612d81e490db21bc54f886c90e315b415d46c38f82231c36148198ade03f20a1c14308b11de66c182768deb27f40a287788bcb1d7c69144cd9a721792264c4cd099118363068b7c8c27159c40c861289731eac37a422393fe0b6411142718832265425c424b849609c2416cb930c0e2e4235fca9f0d7d16fe441850e869b16fc537834c881b104420684b6905706cc12c48299a721e8215ac2a705690d3619b834c8d77135403e81ce8993132408b40f1972603c45c8452989de14a2241cc37187e120c44745959aea361a195cc3706521f544128688864b21f4438421f83fe0cac192421798c2318c10f82168a9f37bc2ca8df08a9b304435d8c1287cf158c351408d93fa063c3b3402b811a1b941f3400f8022003c015426f8a9a09ba0e2c1c504dd0cf60e2854e84b70cf412d424b867a092a2abc8290aad1f464148d608f4320a46af421b843620b20eac1d51059095e64382568f0f307441542a388f20a8a3bbc7d114051d863b08a048e171c2c4ff45dd8bba280a2a5c54b1409097612e87768b3f06042cf450b8cb6142a38bc7a10e2d125e05a878684e7125c13941b98ada06e2466c5630865105e038841691232e4c5c888910be1232e26884b8918b361c6b38d728b9316dc2e446898d1209ca225c44b1bdd225e63584948f43225c3d04325864a0f8a115cd671add06de0db822a91870e1c14185ce91730f0c24143f391761e6a1c6c38d072e0fca24bc48f0782125a45bc6070d2922962da83568d2327ec4df85b90f16190434845e5905217943a1482f9a6e20ba44bc89718d522165c98b91110a17c244bc4a318991fc63f882729123001430345938b2611221bcc3791bcd1fc625684968f4734ac69687a30fe11b8641787270dc103ce5c980f31721223e38b83c118d503ae075871e911b321412b488b912e17e221fcdef087e37c2204cde1081210341fe43ef83f20fba444cc1b1055188e311861c85270c6414948879a6a20ba442c19d0c0d0c360f0858e860f0c1c1868284864b0c940ff488383b2074a225c44b1be122061e18c40895b0f0c2464367895a0d9a43acd0d1a3d202e40581f4902f34d44178d5a8e2f3104625871718aa205a433cd6f03ed2196640822a90c30f0c6208c54889b1384507444b889611340bd45979bde165c6f8485b8d5a18bc34148538ad606aa3cfc24f07361e7a25ac241096921462528d00871f0e3c28c4529899214a2299c49f0a6521364ff838b05ed212e54486a28107020c0bd42c78ade0b1a41fcd2b0b5234b21fec3fd14011da64638768895f07cc0be8563095d1ede3db880f0ffd1afe43e86be907b0644117823f13f90dfe1cf837f06e5057e0af8188906b15b40d546c19036175a0a3ca010f5a051a35dc6bb0d8205f2095c12f02551fce3d58538843b318410e8c628b7f281419b85be805b22ec01647f1901e05f21c4c9ff0712283c284805d06f51fbe12a8a0e8a7b14f41b346af8fde2d6c35745338fe214ca0dbcb5b0fde06da2abc7f10aad0e163f88384891f2d6c3f7848e86532d6c3f783288d132d6c3f78688849b2d6c3f7824c83672d6c0d943c38fde0f0a135c7ef16b609aa2a2c7ef0a89002e3f7800b186a312219ec7f306790d9e3f98366905f1fc46a5482d8fde30ca415c7ef186120a63f88d4c8ba31c642e8422393fe0e2c2d240078fde1fc45ad80070a661fe411148258782312a2cbc43f032619da1f7c9fb023627ec10083ef0b2e07d2411c2110509205e6368c370919107621f841c901b15bc07e859a842f085c5074495892a08aa405c1250d3d201e4fc88c10aed1fee2b486a88eab281441387548ff31c9c68b47f39c7a13fc71f47f19a82208c6a1449d98b6127210ec21d043205ea3f7cc27032230a2365c9fb189a31643654191832227f23f4c38b06e10ff62008a3507f91f9e1f184a88fcb228444a885c8fc71c0c6f347e18fb61f740bc47d98a620bda3ebc2b110b91c2e1cb870a828f280449885028287051c0a147d5892e09ca3e9c2990a111f4625886cd08b1083e630820f18c50e8e1d18372835b2d6c4fc8b7f0ce606b2387c1790e1e147a3e7c3e303f508a65ad82288f43310462a87a08f9b15bc46388088f971b5c69147c98962141a3e3ca03078a0f623e2ca0308da0f14283450d88ee14323dfc07f00fa215a1c0c39d07020dca274c9fb0f1613a2134ca01052a09a451a840087130dfc1c444459a56111469647bd845631ac640460b9a560f34696422b8c1608aa139c60b04e5095e30582568a9b182c2a641c58c160712003c60b000d088e30582228f73266c42a47b3883213aa383c7071405195e24386568f6323042cd47af940a266c40f84fa87ff2804086842f07fd1886637849d09461882293c2e1075a149a3d4c4e5039510fe21f844102f50f5e1eb8a0281c7159c07147a7940611dc0a284588f4b1ed443c83b08f4734ac40c8d2c8f430f04635459588821652397c0d30e5e1a122e1c5c30f1627e23cfc4cd0a311e76425884909d91e6e3ee856d0ff911e623c89fe881310246f040fb90fa03ec43747999406177451d83b685b7078c16d47978d6208223b4c62b0b8918a62b386b10d4503de3f080f68b2b10fc2ca457b8af60962162c2a50ed216c416245ef8b6a12ea1f3c07b0116196c314863d0bdd) (ReplayFast.packedGroup 6 0xdc17a470b93fe0b7c38540e190ba1dd407040338066202a41ec145107924d61298261141d048e0918425083e049447c48fb8302090426948f989161d02134c26907c5233640d885c91971e2c2dc837690d73164637477d8efa1e4450845118c7214420e0c9f90f160702375c6eb07c50c364fc858f061a2332267c9f90b5e133c089886a85fb084417e4205840a27ea1f2ca03090e0f9225eca0305ca0eda1f4c5b9117e05321f2c2e5075d0ad615a8a04839712f44fc410387ca0fa40e540ff820603fa3a2c7451405210e33083ae9083099c08b480981fa10cc07a817c843f1f6c10f4799856e280a387c9f90ade111a1bbc377125e1482063c17d0ca2031c352468d8c2a1d9a2b0c6b10abe1a92298c5630d620a7a274c191033613a2173ca0305ce0eba292c9f90ade231c3c585b9087114660c7868c898301fc36484c087e30b3c47c43df848e1462193c1790f761c3a190c7b501390c560f182e086270a943da881b064d0bbe16c87e8805b0a9c01642ed87be0a9a155ca0305ca1e62070c85700fe02a2066c9f7048202b205ac3d1140a18b42c640a5810e16e40fa40a38ab615840d54029917600a43ee883113fa27fc50182d90f82022403c856d12aa1ff44048321016a280446c80a308f217340d589f70a6203841c582fd0422029412081fc814727fc2b687dd11761f044aa802914060b6432f80a3071627da05ac56d0fba22ec3e08955005227fc50182d908da197c4ff80a3071627da052ca0100fe01f44ca87bf0fbe0bb2051c9ff0ffa20240d583210555013e1f88a00805320c445d8a0313ee27fc03d80890cde27e404f80b50f8226cc1898955005211b423c8525092a28044fd88d910b6190433480e3075500a64ff80a70fba22ec3e0883114060b64189895510121e6c19089f7071601ec044866f13f21cdc05a817f050a013402782ef0051013e4fd85a303c61d6a014c07b011219bc4fc89fd04be27dc05389ff0fba05fc4aa879b10120c8401480cd13fa0a14283804f032e134c05280a305f1033618a80cc862701ec044866f13f2199a066c31301990f661eb88d907b2280235fc5b110fa26dc40f86bf0e7d0f5650183d5075d1cae19b890287ff27fc16c872a87f728041ff8a5707f510a64658a04822b12142144107822a041c29047df811e0254152881f10ad1f664ff82d10fb10bbe04382ee8437086c60881d503be2fb45208c128b7f06642df47a7859e1e9a2a0c841108509ae0c38540849b093413540f78fbe03da1bac8bb06e90fee1fd8a0090430b4447d43bb8776281209fc13f1405172641085c8869b0d3450245298a522812292c4771405105e29289fa830b061420b4165824a05943524931807a02a2231ca03075e28ec28342b38566118a121c46d0a0d06a612181a884ef09dc2508d828eaf23643ab492f83220acc4b984b6925b0a8c42d40bf817e05f2325c9bf0c9524a63288208924f1b341d74925936621ca491c9f70046009a212c425147210821bac8c906e91cbe48d872e8e3f1ed43ff880f0a110aae29882f881d71c7c07580e502e50a2e14582aa8473090411c491b940218cc4cb815a8f9f1f3c4fd49178a7628123e9c99709f51d3e3a781768e2322ec4d987c110621822281c9ff08da1f4a176c71105da140a1edc94f07b52436501847908b1242e330845881ab12042428116819f03540678087119226dc41888688f9b0acc4db84b6876306440cd82be867f25543e6432f916a0362144c289055503664fb803701b202aa135c26b10c90c9e45d83b085df22ec19f421f91760bba100c2010406087c193832f02f50fc631983f09213265c29d898a8faf12643eb43c3929a0f0a483c9f7072e1b7a482cc3f0d96316c3104717919222fc1ba426b84520ccc6038889188209ac38b81b692070e1c39b4689989a1a22480c21110b922f61eb83c509f50e461c889f6904b22fc45e472b93fe0e0c36e46b7936a16b438a449593fa09040c086b689072db44fb89f916fe19cc19543c391661caa0dbc2290666301c44482590786120c61b8329036e209424a48ff8d9a12d21fdc10d085e0fea0e6ca05132a23fa013c1cd004d096e235824f04b523fe29d84d68353138c0d446ff9be223a437f48fd870a156247dc46711b70c7414247a787160a9c39b46bd8d7a1cca335c66b060512e646d84b88dff37c42cb88ed01a5049e0938682855b0ab40bd402787c6009c0bd4649940a26543d3412382461bfa21bc43d086e283a124ca05103e19220ffca0f03fe09240e74047808e07221ddc3d10a51037606e83ba88ff37fc23f451d88321be201ac0351bdd06560ca851c91f30e841b948f18bb2030c341402780ee009a286c55d02f104ce09681330a4104e60dd8138861b24b4497830c827f04fc28648439402210c152862f09d91c4e61f871310c91e7e239879e91cf11d4259888891cb252c15848e3929e141a0e6c201039923765008095013218bc39784ec8a03253428048d7873a104a0e6c10d03991b560a582650da9235663582568a4716e429142398c2a08e2245c48b140506b64fb8b6d0359234e69c855691a31f54251832a891f0cac24784a30fa9233e1c58370871f0e3c50148bd8b7221ba3c6c1e3046113de45e89bd0f1a13da447c3d709f51dbe30a876e910727f411f8615045d17ee2fd87208f4f)) (q (ReplayFast.packedGroup 6 0x2e00585468d4315142a345839c52160a0d2ce29034914f6714853c86df13fc1b7420384062802024c0950091130604584c08c970cd432543398d42280a121c24314050c4e0498312810b0ce4042441f8f86107a070c49901c117c61c285728877231c4024435887610d42f845ef93f222fc2f7472f807a0bda385c5b710d11ade39785a68c8b053c1a344df93fe0a64385446b8ffe2a8c401439988d6137c1cc83de8b2711b44ff40e588a603942a7443b8be210ec07844158ba21ada01ac035082a07843c4440b88161f52220cdef1be219142208890828f28044d281470b1e164a419c83304e51b866868d1f0dc1215e4fb838b051a09fa419c7d1004222123fccc63040e3182010c021003e10423f8c08f01221e8a3e8c09701321e8a3e7c019003610423d0cd0306311e266f78df1006a1ae44a286028f0f26fc2db88328ecb127c6ad423b980e08ea2a9cc4d0aa627ea389ca01134a1eac37c4701940a0f4415a44d9910e1d7a200c4d90801192e16a85868633342c18c45539102154a2f9c88111710ea65bf85f316f90c6647d831886cf0d9c6ff83a88b4715b43bf4229940205cc114459193f631341e087f08b170f04389455398aa13d61e087bc89ab13d42778a0e897f054c4fe449392e230dc48244639a1623e2226c8c70c951116686849281f7078c2694049811e03ec0ac40478092011a212c58b1409020e4fd80830f9d107616c88ce882b37bc4a28df0882311144ff440d896620ac256440b896612b218cc8290f421fe468f429593fe0c6414a43f384a208ba1edc1e30459090e1de848705a2090a1e7c3db13fd09a6205820113fd080e101817304d10eee26d844c86df244420e422994020ef41fe41c7845222243c3878904b1070e2dc891c8153070c0e380a8864b0f044a1423b911205c40d941f187a60abc33c417f890e10920aac5af0649026e4d2885680b7280c02d82d913fd016e02d855311b2281404d8411082a1f444fe409b80b6060c50188d9140a0f5c1d7809b06821b344fe409b8aa6016c46c8a0507ae16dc4fd84f9037d016e02d8a03123e24641eb85910136121c1f9409b88c60f5c04d85bb13f9026e2c883d711c6210c02d8553124224642b089fd03e227ec2d8809b062605f204dc85b013611a202dc9fd11b2280c2a981f113f616dc2c8817f140a0f5c2dd856d079e05543b281510b4627e415381e306e20dbc02d83a713fe063c1dd840d09a608ec28343cf87ae236450283af082207c44fd85bb031e23645028553124224641eb84b7097e16dc2c883cf0ada135211dc467047513560f1830883e3236450283d70b76154c0438921123213e40cd84b706820d0c41784150fa216442b6830903c61c040f8418789f2061c26a491d918e02722a9c91d123e280c2a989ff013a23244b589f68aa7247440d855292a7096425648339066154a4a1cc4b0959050e0a18a028fa3021c2da85b713f227ec12f819b03e1050e23b8142836706cc44487870f1220aa357c60d12810cf62a2833c8c43123435785470d9618823d0cd3b0f411d7e69d87d08aaf34ec2ab45518ebe154247dc75f1a491b5e36b855091f31b5c692425798da095a432cc6d10c9086e10d8c429043086c622400b8436002a0eac1d518851abe0ea8c44891b075400544758d5e1232114c22908e90cce1148332836706cc23a473788f2122c28344c180f21302193c7e1064d0f26167873681ff0f240a880fe8eaf1d5c502481d91f627f21dfc48911f10a4e14989fe86270264189426b877e09aa367c82113fd12e640e84b88b931b3c2e441cb8ac6072a492c3d70b750cf62a3833c848b09144a148e792a631e44b78c45038a223424a89708c4322340e2433d8c42071209fc13f03aa08a4199413f827e0cf463c460d83660cca09fc13f12de2494501859f128225cc1998bed0c1a06ca09fcc77067a25bc114833311ce25045f68a0305b204fa4bac9fb189a0f04435497383be25024b8c9fb1896128c4354295852a0a124b7c00b188a151a492cc4b13f6002c2a48547094630dc62146898f822492194c3290d1125b64aa80e292d70e2c16c837291a3255431481f302f91a26468868889fb0b641544081830e187a037c06f01020ce40cc850e846f13f411b4969803e006412083e300ee060425449658c5a16f23b2c14b02aa1d9233fc211044504fe5018489027d00ee01e803b0cfd258e2dc88bf10d11b8637088868f5301f43d4492790762812105c013001a0a0c105482f924e280a26ac4d509870f44261449f910e20bc3fc849e8e6f0e2c39b49619406054c1db495f855e1b32131c9fb0f1618f4131495d80021b322d9c9f90bb616cc2fd495b93f222fc0e0495986861d324a9c1d504520cca452c8a513f1253e15d8a04881f01f420749498c522a24071494784a2134a392ca0305b21aaa103c725040e27ea28dc3d7077a146a28cc51913f924ee2b7878b1275148e4db85228473099411c43a387160b3c1d14943828a0eb24a0cbff096624e2310c905111912d6365862118b212d46254131826204b435243db87b608323cdc481090a283a37ec7c112aa1e6a2a9c7c10df915462a885530ff2348a2bbc57713f10cfe3e0833e8ecb25543b242598452096249dc5b9118e180249ccc07111124de16b85149017122c42147b380fa073c35d87b28eeb) (q (ReplayFast.packedGroup 6 0x1f82158c3d70c661944341873711d2254a03fc07f1261057e3f98499117624c40568675100614ec4d482f112f20ac4308815e8803252c3598682822b280408a84010f3510c63da866c883f107c218472f89162522389c66104820eb2322c78b12661e1a31dcbed18f22ffc31d463f87ae0832096c65102fa04b4104446b8df21c4c108817907161f6433a415792ca05e20a7ca010c66266c3d6815712361be439b814f08d5097e460856f104e266c0f1825f0c7e026c2e0c8e105990e363db8284833305440a9846d0332065c1508001051e05e41c5872f0ce90c7e3d681570c8a1be20e8c1d10d72262204dc8c10ade042440c870f013619ba17ec99b0a9e10fc2ce887d0fbe00dc18f838d05f9132e6f085c0865f10fc19787aa8097012c007440d97da103223ec39b08fa132a360c8bb0d810f9e35883e689eb31344fd898d09e918fe31f8818911720342cd863f9146222a31dc98b04e5154e4928bed03be25042598bff04b2154a2d8cc4d0c7627ea23fc78b0d4e16c21f0c88108fe0f846f086268c77262c4c640c78c7e031a2bdc82112e2127424a857a8a93354c18c86471aa6178c2a4863b03a1266641588e28b8328046e8834b130d03ee2e0824101f50b9e1738a02903327e44608818909727ec4fc895b040a19ba293c9fb0c72149a2b0c6b10ac2157c42545d181320254048878b0ba125e64bc817885cf121c17349918f161972444c415092a27e23c3c53102f9199632e81e30cc9149e38c82410a4d0eae12f81ed03d227e44448678857719044db88bb005225543e0878712da0aec1d5498d8d5e2ffc5f684b310562182492ca03124a167c4fd498b892a2df24c4c5e30e86261e39a81a4930b35bc2bf49258a32281450186d113fe0b6449287ae8aff15242bf44358f0e00a415d4225844a10d2450ca0510622512212c8a1115210924b9ca05136e25ca2bfc7790afd20e650286db107213ea499c9330a211e161e287448dcb0f4415b84870dc908fe4fe823f028a08ba3afc6cd075915fe13681a58fc615fc0d2440b9a2e17943af421d843a102a363c21d0fa914be502852f0d8d069644081a50f09083e446820e8f13354c3708d6f0f121d0c14388f913070de42c08575049614f4312c88108fe189431349438faa22e247ccd530dc235bc47c492b8966238a107c7a1041e0c92005c821001523ee11d882091c717cc27a894310c9087601087cf0439234e25085e28457221c1158d6f04ed0eae1d5892a8dfb22ec37e475f9a2e1d7c68186468e2b345c43a8714917311143b24573894215ca370cd170dc107ce2348a7903e51ade50085071086238c35b47159a06127a2e8c5d102fa18e438a44918be6095a20ac08f082908de2488261046d05c61998171117108ee357860d047511fe6fc847e834b37dc0d248819bee11fa2c1cd0d11f515d66ff8582844f37fc11345578aae15d21c2c3850ae9156646985588ebf155c2ac45738aae15ca24ec8810939127e24f875e9303127c6ae4887910e3572498c93113ed1b963728a0287ab0f5450146e98dd227e24bfc26f100925ee446833d1009218e4c689a913151eae6f8854f11d6042a016ca0308da0b6419c87590059026e3d5809a90bf28144c689a909d50fbe1f7817a803f217c43187fc8033006400f49798c5a142a4b9ca050da21f4a1d0ca0513361b441d0496f8fb61fca4a9c9490a2205f24a2ca05136e1b440894847851a0b8a41bc3d30b75083e10787bc900728144cb853b057d044e502880309e102fe089863d017d200e55884e685c70cd4171470383da07a40f845b187ce0a9220ac0970da21052277c9fb0b621c6c20b44c7898e13bc26144158c821e2c20a46258696373a115c22b0f11081e103862488eb2fb461b808308ea199c5be432b97da12cc19542db8b9a0b6c48f451f908e147a1c1c28307060dea1fcc8c7106e1c0a191ca01077a0fe2185c9fb136e0c2c19188028a47148c4fd437d873e0df2490c831136e2092102c20513f508a6500846d04510d360c7834c923f1984118437d86fa0dea48cc6510ff316bc1ab46e585ca0d0c1a0882e84c7020c3ea42058dca098a041cbff1231007e4fd825f0302007400f82051472020a192cd17111a1f2c3d088290f7a1fe413d425791aa0c9412b402d9292054c0a8802d0bad24764a4817c92332fb425989528dc31b846ad478d8ace19044b688830cc21e32441c9550c820c221eac15107a90b1e0f182c685bf15bc234876885af27f450186ab028a0b7c16b8882800f340c003480d901a27e2488c57f0b020f846f04323812e023c4fd89b7061616c42158a9f064506d64fe823f0369049e35681270d4923e625081f691730ccc4a043a1940a26dc1d047af940a26dc3d746cb90421b2a1d0c81f09cd08de1d0823691230b0406947858a7a092a385c9b70e15132e26583de8dd322fc3c2467d8d2a1ccc37441e183c205f20b8c171038d067e0cf82c08bd317a420b40ed887e03b422940c38186176433e450d8cde1432444c7c312c50d8643c834e86bb0d741b08a0e889b1f04226417182e224e231dcd6f0fe2205a1aac8c70c760d523ffcdd50ffd201668186d6900705340be47038f76193213acd8304e915fe381857e8fff1c0c6f447899aea36222bacd730ae915266b98d88891b12342a445458a8a15222a3c48d0a8d) (ReplayFast.packedGroup 6 0x3784166811f16da0f2c6b380cd0d5a15240b3406b877a242a027c92513f627e446087dd0bbe20340f1881c803f27ec054807913f6066c501815302a20a9c27c83d10e7616ac035807b0cc2091401d89f912de055c17f8125003e22b416481bd03c602942fd401f940627e44b7815711c20b64492856f029e198417f81250c5a142c045863311820e2c413899b1212218c4d7801f010a22ac44a8507009e0684245894b0c9e1f5c17881e1093208440c488130a11007e4d78125124a198431989f90ade230450182d90716209c4cd814f010a141c24586570c9e007c057889b034202aa057c827115e239402740a984820eb204dc9f90ade23042fc87b080d7280c16c83d100ba11f43e2846d098a0fd4035408580ba19842b7899b140611cc22785a70836108c3e1843d02aa058c35b407b940601e41e8838b02a6054415389fb0e7619844fc87dd0cea00f40544079940600ec16c89fb010a0ef4236805d0eb2141c242809b124a27e42b7866105b211b43ac864f11820e2c03d80790fba177c0cc86750e46203401e81e30f220be42698947065a17fc0d385a913920f0a04dc66113f215bc4608827133625bc0ab862d11c21d4417f850b0b8210944d489af13921c8c3fe81490135021650189fb048a00ec0428a0302a62494330863313f215bc46082d90716209c4cd896f02ae18b4470875105fe142c2e08425063e13fc4d489af115a272404d83d308a2065c027894b03c2201c1808356809f18cc027821105ee00f4093868b0d05026e44c88ad09fe249433089f90ade230450182d90136141c23086570c9e007c055c5a91046233204dc12513f215bc460844f0b4e106c211893f0f8607843fe8699100d02164928bff18f227ec501824517da12cc6818b7d09ea345c323803b1aa62db406689f90cc21f742ef855d1b9e077c49c86210d96223440285e50f4215cc4608de1094202144e489cf0d7216546b38166810b24944fc86610fba19d401e8a030bbe157403d86330076230416c882713361a6c45888b3010a0f5c228885f063e2134108804f0a36252c3be809b025902164fc88c113f6280c4928dcf0bbe19843ee82d90156280c33080af08e60212066cb7d13f231344fd881710661d92057c18113f502ae283848b101a078c40e408593f6280c2d584a1124a27e43ee8675007a091463c8bed03be2ffc25989390c421b2c44688051a2e2df427a85e51a06191c01d8d530f4215cc1c58de11ace178c12084d30dbe02ac130825f0c1603b440b81668077280c4fd803b066e061a035c4850711017650184670902141a01dca0305b20e2c4fd805d13f600ec4e488a914060914319892513f215bc46082d9071601ac1de846d010a1b742818759121616f401e864f0e46100433a881305e2200a035c9fb02d225bc4fd803b139e272445488ad140618cc4fc88c1133619840a98151050605ac4fd8a03048a05440a98661007622a445689f911820b644138675007a01ac23c8241050101ae4fc838b00d60f4c057406b82a60544141866113f21b3413f807300d60944066808703de0d8413b416b82ae18b4470875105fe142c18f89a902d60f4c4fc856f0c961f0c3bf83470d3220220b5c6cd00d6021c1ab81e112960b020b4c241075901765008399077a11b414c84df0a061d1428381510706017408a8253103902be1c5864b051a1f0c17a8155068e0f3412089068077209c2e089f9140625bc0ab865f0fba19d401e83ff13f2209c2e0896f02ae19bc34d87dd124a280c122865f0c66230416c816902a2054c14186610c6627e446082d90716209c4cd87dd0cea027c457803d109e00ec1eb858d08a21d4c28d885f009e01cc035816b010e02ba0b4c33908f2060439883d702d100ee4fc86610fba19d404f88c1104e22bc422803d011201ec16c838b064e0a3417b866113f215bc460864b0f861dfc01d83b8864f05440a9824104fd0c4611b8a0305ca066c19b85dd0b56131c46b8670858327e4500838702a61b34141818300e601ac29d8979019a021c48d82778c0e0d5a0d0c7730a01067e1eb82e502a611441c18305050a0bec108803d0cea0c9a0b4c34907b620320b3cd6f04da09dc0d24163928e078c49a85a1033d00ee4fc866f135e26a423c88bb10622804319895100761f843f585b5114a17ec18881690d1e068201dc15102a627e433789af135211e445d8831140218cc457816312a200f401d868302ce1a3c403416382c6090442b416382a6054414189f90ade22ec31982d9070e0bd421d895113f215bc0b1880f058207bc342868f101110ee21d87c30b0e090413f40af93f21b6436d87e1117628044268211009e14e44a6866f0bf60d5c05786110ef9049e31989f9007a00ec09384010d061dcc0f08918810b280c16c846d0672054c0a8838311920ef44858759070e1b6436d87e10a0a27e404287770002192c2d1862c8a0b1b6436d87e10ade087c316866f0dba00f441a445d900a1e8420585e30e86132a1f9c651095e0f2c180c1e308b9078630181e0845b1acc24741a185821a1205dc1a1124a100c366890d045a0fcc3ae83010a0a078c05d8308855b1b444db84ef13f21e2c45f88f10675046e318817f02360ab235cc9f9006a1fe435c478791b224542d346b3892a312a004c9af12ae0022336c9b7117620c43da84310e16))))) (q (q (q (ReplayFast.packedGroup 6 0x26441f480bf0cdd018e017806314060ef44ff806594060b643a24063805e27fc502806314060e1c0a9815105060dd44cb801f136e1b4449282d905de11b4037875911be23bc24a851100e5018e501815102a6007c01589f90b860fe4337827d13fd00be501802f05b227fa01bca0111be19ea017ca051402373c6f08c79003e1b444928bff17da077c25989391042128c6b389b700c619cc47383a10f5e207c25088df005e12d44468805006e007c50286d10f5e0f5c501802f124a0d2450088df00c626dc1c38543092a149c03983a50baa0d4412085c705c100de6a988fd092a312c29380650b9a17242cc88ad04822db46c782e104b21cd443087bd0f42178c3a18987130637c40fb88eb1ade1ee43708391091e0dcc0658b7e805f128400f8a050d7e1b443d78a03124a2ffc5f681df096624e46f0806311ce00dc6b38a0118f219840a98221092a15ec30a81b1111a20140178d5311fa019404c82b103fa27fa017ca0302a2054c00f8a050da21ebc1eb86bf005e0a0c145819d053a1812039ca050da226dc277802b114219b44e489cf115205f42b389491002173440888150b6e17a2037ca0509f60afc41d85d480c7007c50289b7140218cc49286d1140627e42dc878b118e17443d7881f0d7e0d842eb83d70bb20ac4330890d018609041d686ed0a4500de00f8a05136e359c5008de118f21b444928bff17da077c25989391a2e018c47386bf094200dc00f8a050da21afc5008063136e125407d802f0ecd00de6a9849501f61e8c2aa88fd006e01964928bff17da077c2598939104225c44468c4b1aa6007c50286d10f5e0f5c25086bf1402207c6b389970c66373c2518a0300ca2dfc4c687bd0f42178c0338d8f03a21d0c04980031292261c158895712a237c437f803d048223ac3b9877101c1019e1d08a05136e1b4436088a9115a028c2e4880280cb26dc36885b90f1615bc3b4852310da18a42d0871d10ee255c39b8890805f0e1c00f8a05136e00ac3688a030cc2054c0a8845b05062284336802f115a05f405188030b321c32031c01f140a26dc3688a03124a27e42dc878b118e17443d7881f0d7e1da41b085d9056200de3308766803f007c50280370119013e3c28a02806f27ec00f8a050336280c0a981510e01007e4fd801f04820eb200fc01f1406054c02782e502a224944fd89ff074600dc4d989f9103e25ac464862b07160fc427e83810cc215bc4aa82c30d120b7c43c86b104ba0594032808713fe0e2c17289fb048a24943a481910b560fcc269894703f6018c1238687007a15e2032c243140100de6f08a03003e05440a9804f118612846a98d67124a363c63c8bff13f609145f681df096624e4365888d0c4231344ff8d0309fa0e8c29b86d713f22df45008dcf11fa13d439a83190bc61d0c4c1898703ee11046b780371171013e4fd8a0302a2054c330801f1b1e27fc68182ef12d613f413e8d671076232402789550d1221f443c865104ba2072027cc7913f6280c1228bed03be24945ff84b312721884365888d100a354c25088fd0b62083c2f1874304f2345c6f089830aa607dc47c86471ade205c01087d1009e27ec1228925096631344428b6d0c75013e24a89f8803f007c24a89fa803f27fc027801f0486280200fc9fb003e013c0338a030a6e18cc46c899713f222fc17289b3106224941b28661053618ac32880650bba1e1c2d3890f0795019e50189b311b2265c1d889f9117e0b9441883b706720f6c3ab85a7115a27244e78913099e0c32032c363107222a425c850d028e163c23c846a809f007c4fd8365009e12544fc404f8dfa1b0c3ed8354803f27ec24a801e80770a0c481401f93fe27ec00f8241075900de5b68272803f280c00f8d6702a614dc50089f913f600dc1c58a0305ca121c1ea823703360f4427c85dd08be0a9c2d5805d08e60dec1ce830f141e01940bf4037807627ec00f89f900f2280c0a98537140218cc17287130716121c1ea823713360e0c423831105060e7418786cd032e01bc03985ab00ce211c366818305ca054c1c1830f060a18cc243899b07ae11440cf82d30ea20bec1428125006e013a033c20d079e05fc2398413086e019403384ed04220d6a03cc9250ade280c0a9853714021c4c1c58b7d048220740f1825f0b4201e43a98071030625bc4fc8009104e0b2c0fe86750c5a02d445689c9100e183c0af407993f6280c0c085ab0482128463c824517da077c4928bff096624e431086cb111a13d42a88d031aa60c642f8801f0a6e28041728dcf046e209c6f08c4d041a01742398b6d00f237bc6f882fd087a1af203cc57f1ade22e41398b9317221cb407980f101de13cc112811a809f08441b7851a803f27fc4fd8495003d00ee4b7882711521f742e08156803f27ec50182d9003e28041de874502a6054401d82a709f2020201dca0305b2007c50083bd08da24944858759007627e42b788c10716209c4cd821f009e055c03c88a9112a0b3408f83cb01c61ab40ac82a50b3a233432882110e3d01e64fd8a0313f224942b7801f14020b64236875900760ef448588c1133601e444581e3103901e650182d9003e28041de846d124a27e42b78759043e00ec6a98c7913f609145f681df17fe12cc49c86210d9622344028d1716fa13d42f28d030c8e1e842b98dd10696242c0278157104e) (ReplayFast.packedGroup 6 0x354c03884b31192345c5ff8dcf12921aa424580fb0c7a20bc1ea8153000230dc10d89051ace12843f8813f0aaa23f45f682d9071619cc5b6869504b20bcc2f980d30e9e1f2c3e18829038621a42f18b7f0b6e1c1413681b70fc205e4625857d0c8e31e40518817000e22b40314085810a046c16c838b06f60e7c1d3879f031e090423380db016102160c7811b05b21b541e887cd083a1e540a1890b010a1b0200cc9fb030a23fc1ee8019022a0a2406c817a8293198404641479216021206dc0db0992135426141438cba19840464127824e27ec50186d5011a19843ca865d0236063c1e28429136e27fc098c2d908da10743ac89490d81049e135811b86820d0c04686cd140504564fd84f903f103ee24583ae81e724144bd40f1940a2654364874a81db002c120807d021a13943d481c90322060407640ef87ae121c22b4043808601040e440ed8432148a073c1b317fe12cc4cc40e58d1a27f2071c1790cde214a070c19301ce0392069cc370966095a066cc370c1a0754357890517fe2fb4259882b0921030e2468547094630dc0ea40bf80ee035c05640bb83c6134a05ac07d049e138c0e740af87c60292055c87509b2214424f40a997fe103204dca0313fe050c02685a480c735bc0314073801627f2033c22311362402031c7790fc6220411381e506ce37cc31382751ace14d2025c56f0f6100ee4fc856f118e166c2d7844710d900b64ff847b11b5007e46488bb12d5002e016801f140a280c00589ff0792012c3d382ed02a20f92016c01f140a00b4501800b13f21a4427486e4803f00b4005801f0da200ec1ec80630f8e1eba031c01f001600b41ec881f14020aac4b9403b8076026c501800b103e007c368802d0c820b94500899711b21b8c31989730e5627fc1e483a300960d0c1a0889900c602ea01dc03b13f1016e17789fe80772494016801f0016207c01d853713fd00ee20a8a0305ca280402d89730bba0edc23c866112361912016c01f005a18e438c8a0300160b9424383d500e6002c01d853713fd00ee00f89b70016207c3688a01132e02a4005801f005a019c4fc8a0305ca121c1ea8661028a054c01d851113fe280449e8997136e1b441d187a7057e228447588e9139e22644e488dd0c6a2332054c4bd111e0f92039ca0507a225841538073119627e43d389fe80cf26dc36885b90ba100b6501800b05ca121c1ea802d015200b4501800b05ca121c1ea809b00ce25843d389fe80cf280c00582e5005a121c40f801f140225cc1eb884313fe019c1d140a9940a25843d389fe8137002c29b89fe805b002c016853713fd0206215833a805b002c00f8a010102280400f89f90f16280c00582e5090e0f54330814502a618cc0168a050bba0f4423c89ff140a0a9c4fc85b9071613f438b881b11e20a9441284ff037d020625e83e5140a0f5c368881f136e1f4a039ca0503361c02016ca011406051431981530cc2007c4fc85b900160b9424383d5005a177423c80810482066c50183d1003e26dc005881f02a60b9424383d509a60eac0394081855a0aa44ff4073855227fa016c01f124a198450181451402207c4a289b70d7e01e2005c00b0e4a27fa005ca03001600b44ff82ef06860d04366808c805b27fc0408073001600b4330808c805b002c0468a0305b2002c1e8805d0716007c492815302a20a9c1bd802d074e0e7c1e8818f059214a43cf87ee805b280c16c8313103622ec1e889f90b861e2c2dc8991113622ac04d82b3134a00b4500409b80f6026c0be865101521cdc2ec85d2815327e42b787b10ca205f439b85d90d0502163978506810301cc1a6800a80f727e42b78819113617e2039c00b011a002c501815302a201cc27e89fe80e7002c33089ff124a007c039865d03c60b22039ca0305b21afc18986511176207c4db83d10d8200b44a48a0112ae254439b802b0c6625bc06986830ee61dc42ad849902f216dc39f400b801601cc03d8073001627fc3e0801f124a1904330896d1406255450289b50da20bbc4b5883b1192175c38587af10e211a203dc9ff003e281450182d90b0a0bbc41d833912e614fa039c00b140a007c4da86d1133610d415f4063933626d4368871b1112186c20b402f98f21ef4359898c8017280c01783bd0016198403289fe801727fc03980631aa600bc4928bff14062fb4259807b03be24e40058c79111a09bc16c8925003e28144db86bf103e0e8403c86731b1e128436887af1ace2ffc5f681df096624e44108a0312d611b446487590f4a25244a9817d11de26445bf81ad16da1274126888d08b901ee0ef89390af501e64fc85250f1615bc2dc88c71322168443685ed029a21dc43d86b10bb225244ab81e10bea05b43404073940600bc1de80730cc201944ff4073940600bc03980790b26280a03cc75905b227fa039cd6700c612846a9892517fe2fb40ef84b31272007c502806f11ce31e441086d10f5e2db412c849d111a201447e867306261afc017834b1bc225244a9817d11de04b40988dd1075209343d0857f1ade08b4370406f93f2170c03783f90cb619ba031ca03005e0ef4031806513fd018e501806305b227fa031c063005e27fc501815302a20a0c492801f140a198422d806f06fa0e641de846d0532141c08a823d04aa134c0d7832280df20c44db89f90a4a170c1fc878b1242)) (q (ReplayFast.packedGroup 6 0x208463c8c37067a096425988e30aa212a40ee81db03b2075c2c8850f00961e8400085f1007237840f8834b0dc2038a03dc6e101c5017e07589fd0016001c4b4825b0076064412084d304c2078c3b38151000a12fc2d585e100ce281424a85df01f2229c44d889f00f60e1c03e828301da1394011810302f602344ff82d900b9001e01d819101d617844fe82410192019c26981e30ade16840028a05001209843b38151097e16ac00584950bbe03e445388ad1136227c500853b10be01ec1c38283057a103c02f80711402078c120800b070e0a0c15e84ab1262194c2df8087022210e4308860f1422253442d800680bf012c17580010ce205e402f811d077e1d4c283841313fd01ee4ca896f009e01ec0bc8651023a0822082ca0104b60984120800b070e01f414184e5124612a40468443052e076423283fd0a1e12c2075c9f90929013e43c8470807700ec4ff404b93fa09043af403b809e27e401d804b140a26dc4fd8494809f013c01d804b140a26dc4fd838b114e22b42ed85df13fa002c120881d075a098425f8151039a2804236825b020a01c40bb828f07fa10bc0754105940206043698203095103ae21680eb0cf9013e0258a05114e22b41eb84d7132a0ef4500404b800a27f201dc9ff114e22b4027811514020464278803b115a04643aa8a05114e139c4c9898f09e2045402789ff186e0f5c5028a0108da0b6445588ad113e242c283848b0a6e10d46f0804b01922fb40ef894117fe20844828c79111a03a450085371a2e179416c846d1216141c2458949115622b412c834b00ca12fc19e85511ba212cc453889f092a312c6b384310bae12b425084f70c3a197420587d503c61dec38a88750eb620fc071828f102e0ff46a984070c95012e4fc856f0a561e2c02585a10e1e041430185ad0212145a01dc9fb07ae11b416c88a711561254283890b103a122c0f185370075046600289fc822b229c4568113000a27f2027c9ff05b2229c4568115009e28041da8112809f013c2368a05052213c208ac14b13f903ee6f0834b01c503a663c84b317da077c4a08bff04b2238a071cd670942261206dc6b10d5a0b12069c51f10e503264fe872513fd02c61e887cc815f2ffc0ef893904b2238a052c5b9054a1cfa04ac18f012328140c88181022626dc4fd408f903e1da2046c29706ba0d6a042c831140902064db831709cd01de09b849880cf198411740638cba1e5c360405b917e158c2dc860080b30f1c2374041801a00543b740398466134c163866e806f27ec41885b9010100662dc88250ed621ba003c15b0c0d001650189f7000a0d041a186cd0119001600283c509a2001c4fc80630ade016400c818f0852187c40f84ff0caa1da44fd85b90b8617f431c83f906ee125c042400580b200640c7800700ee023c04883d106be0f4400282d913fd001601c8a0100ee023c020800713ee063c00c805900c602440028099012a27e42b7808d0cc204a4317812d0bee1e6439b80370f3a11242a086370e1214ec4bb866f0d3501064fb818f000e006402c8091008227dc00389f9118e13e421384a700c600140c3856f0032090402d800713f216e404384f9084e0014031856f003227dc0c7824113fe0b64033867f02921ab435482a307a21954092885b03ea06ec0fe406793fe0b644fb8087032a001c4fc85b5094e018c2b78019031e09043df87e512621b14201876112de05242fb863701c5016e4ff84bb05b2226c033808d10b2198403f86ad1259010617789fe8073023c4fb82ef13fd001600389f9118e15bc02c801913ee002c0c78241054a016c04385af032a05f400287ad0072063c40f82b6807313e421384a70f7e008c05683e30d7602940e9885d00720104175817b06e203a444d843280b7063c02d881f056d016e00389f90ade231c00c843900b20a944fb84f9084e0d3c0be86070c0a01ec02d409193f2231c2b789fb0b720f443e6861908aa0c840be408f93ee0d041a186cd0119021609786a880ef01dc1a083430d9a27dc046407787a224bc03b89fb000e27e4463806300b200644fb818f011a0b240a881530cc20214463856f010e079c0f5809d096e1f0c3e0881f08361da42458128810b065436682eb011e24bc5008271118e1f0c3e08515042213e415a835f024625f43158084811f02742d78a010ade0ad41af897d0ed202643178129025a1cdc22440858cee1be203bc00713f227dc031856f00b200640c783d1011a05440a98661054e198c3e686c105de27fa031c9f70a3101664fb851913ee052400389f90ac6000c00c818f00c61ac429883e70d52122c09283d100b201dc3588019000e27e42b1808f0546021435489f70122024c03185eb0c0e23c408c808d02a2054c15389ff07160bbc165895d0cdd021600c800713f201dc29883e70d62018c2b180030866032404282d913fd021600389f7001609040c7801909160f44354812505461a0c08881c10109016621c85b913f613e402c80ae811f0b644ff408593f61a4c27c805907dd01de39289fe80c7001c46389f8803327dc0f182c8800f27dc50189ff05b2046c1c5818f0482052400c800b0daa0b6408d83c907160dec0938a0107a210740c787cd0f2a050c042807d0d82051c3558bed03be25043cf83a7073e017406d82170ace220c6f08077011e153c40d8d030d62) (ReplayFast.packedGroup 6 0xd040978d531ace05644fe8c79092a0904057888d1896134c18c8551032202442f885e30cb2055c6f0810b0f4a00f40858a03092a312c4fe824118f219cc6a983a30a6e22b45b6878f1b9e028c23a854f01c618744a1403d9a2e191c0248d03027e154425083190be2280c24a8c4b00e627f41208c79071619cc45681ab01462db406c803d0b2e187423a87810faa373c03d40499b1e1d0c3c482871306031440b821d0f4620ac4c88b7e803327fc0f18a0306821d34097805300aa00540ac838b003202e405080b300921f7400c404992d6232408587a501ee026c33189290b4219442eb86a30d0e144c4ab87eb013a21cc37b887710f617d4273401983c6280c1a0874d000604bc028805300aa056400c89fd00a60e2c0ab81e314060cd41a0874d000604bc0ac825504ce197c02f88ad1132013c0248651041218e40be855b0abe06aa00cc78313fa0954133865f003215b400381e30cc606ac2ad86c080330dfc1d1896b1192042c3d2856d1252166c092848b0032055202fc65f00a60e2c0ab8003068204bc028805502b20dfc1d18431021615b444189290b36049424584610033106c21080610825000e001805f02be27dc5be860d13fa002c61b81d518f227e419a84a11aa6359c1a0805300aa005c00a81590b7611bc04680cd17da0cf405280e71a02154447e88c71ace12844fe800b16fa033463c8c3717da039c18c85e317fe27e43c58de10b7204bc000814d0c5619440408123003218e4081812d0ff603ea00cc12f13f216e40a68b7d105a19ac3378d8f16da1d0c1958287130622e4062400393ee013400182231405000e0ac89f70682014c4fc801910fa017c4fe812f00aa16ec0408dcf066a354c63c89fd001630dc5be8bed00aa057c02985bb01ce05644fb834113f2006443e887917fe09043c5805f1bc204bc001812f0322019c03c400382060a94001807913f220b46b384a1001630dc5be860d03aa2fb40d98905111a0cf42a888fd096619841f289ff16da1494194860700f61ccc21f408193fa09040c0806700f1017e0af8de113fa27dc1208b7d0c1a002c61b81d518f227e419a84a1068204bc6a98d6700a60154000815902c628046e7874d0226025400c84eb010208cc3b384d310fa21e4501808d0cc2078c0a4833d0ad22fb4066866300be194407387a3054a363c23f86a90aa2156c05386f10df623f43418c63189623b40548df10faa261c2c184cc82c727f44fc834100a6015400b801513fe029650185bb0e8e1e2c23686610eb202920afc159089a27e20adcbed01cd050e0a1824a82b30d144934157919222741b940a58d4e231c1f380a482ab122c283414f93fa1b343b3414993fa05140d1400b801627da039c07313ed050e29e80048033006450240a5814a281209ec81f1409023e0478a04826f190c50240818102281201bc0371409017e02f8a04825f26dc502412d85b62812094c30b1409049e1fc8a0482470814502411b86aa281208cc70b140904563448a0482231304502410f903e2812085c6bf140900a60148a04819f033c5024109903e2812015c02b1409041639f8a04820717f450240fd8c9a281207dc317140903e646f8a0481db209c50240eb91c22812074c9cf1409036e4e48a0481a7205c062cd670942219a05fc9f90dce27ea00cc9b7094e0062053c10f0e6d027e0628482800b00144fe408d8d5e06cc1d98bec80d327e42b7878b0b660c2431e87e080c717e444980fc80bf27e4015866f12b500de4fc88bf13f6212c4db83170f16158c01b403b814605e2003c9fd00760644119805f000e27ec0028a05136e1d9c330824109a6078c25f80630cba0544141813113fd018e00389fb13fa001450289b70076002c07c88a7115622b444d889f00d2001c4fd89fd000a28144db803b0322090426981e304661d9c33088a7113e029c03180db053d018e02f8c79000e03245f681df13fa002c61b81d5007606441198941092622340748d5309662ffc2ef84830b061e840318dd1067a1544002808d069637846a987a1000a090c6b3838500f5023668088b9088a15cc07d4069862e01a44fd89b712ce1eec06940698d3a012409e814110aa193410982150bcd018e00389fb13fa001450289b7007606443b3866100be03e445388ab115a226c44f80c900c6001c4fd89fd000a00ec0c8876702a212fc12084d300be096c00580f9114e22b41c3807d050613943d484a902060fdc1ad864900d2177c4ff89f9057a0b6402e884080c719244ca854b013e27fc47988f511ee1a0c08582430862194202fc05f140a00144fe405f9b9e280400389fb007603e40c888a7115a227c0648bed03be26dc36889fd18f230dc2598241000a1d9c11981d501d2134c33084bf02a22ffc4a081e309260cf432e888d0aa2017c6b3806f0576378405f8063057a27fc06082d90705018e6a989ff0c9226542a585d700c6128447e832f0bbe1bdc241886900f61fd42b0407b8f4201ea02fc38b13fd001e01d819113fa002c12084d304c2001c12d805f0076064407589fd0482134c3b38151000e178403381e30bbe03e4038804b05d600040bc811d0e82164c3ac405f8952017c1b6836904d1017e01d819101d627f412084d30b5600143b384bf02a2017c08284a11aa6374400385e10192002c24a8b7d019a2fb40ef894117fe))) (q (q (ReplayFast.packedGroup 6 0x4142a78493111a1f2c013807e813f04f44fd812f01f20644087407f98f227f40058c37043605c4249888d0f9612cc62589fb01920b640098bed00fe191c26c80e3102e221c6a985330706027c302410f93ee05b44fd89fd048202ec02c89550cbe06e201dca0113fe003c015c9f713fa09044fd812f0cce0f241d18003000e18540a780bb00ce060c015865d0d821f84087803a826f27dc06e813d13fa09044fd812f01b604da0b6c9fd0296099411840ff80821d1a035c46d05b201ac07f4169859605da07fc9f713fa11b416c838b048227ec1b880030eb203fc30a80bb0d4d02f6174883713f9003e0b489ff13ee27f40a9800f017a08c20b4c16913fd05ae4ff816993ee00c41c5869481e304f44fd812f01ba03c406f80da82cf27dc120818b02a208ba00bc9f70322053a009c9f70026005c0c5814e82cb099c1184137832208ba07fc9f708da03fc16c812f12d61d64082805b1239022604489f90ad204da0b1c6f313ed057e4fb815989c20f7a0aac9f70929026600280988293001415c413d800a04f2047c005011d03c600280f0806f001401b407b800a01ea071c00501c503be0778a02825f00140974143800a132a09bc0051096281209ac00512de2812004c00500122812037c00500de281202cc00500b104b60028986825700142bf4129800a0692093c0050f11044e002811282470014094411b800a049a08cc00502450456002811a8223001408c410f800a1fcc502410b800a0452084c005021d0416002810a8053001401440cf800a033a081c0050e22281207fc005021103f600281cc81f70014124402b800a00aa07cc0050cb103de00280fc81eb001407d40ed800a03e2075c005129d0216002808481d3001439e40e7800a03b206fc00501d50376002874c81b7001427d40d9800a13c2069c00501d1030e00280da817300145568a04816b001427540b38322060424d40498f96359c02480aa81631b5c2318026815f354c18c802c8157359c469406593f21ae401a81ca804301f4394833100421f3c032406186f216043128060812325040ef823f17d9012661b88e30c8e01243638090814f1ffc48883e100c1029661b84d9043a127a03fcbed038e096403f84a30f7a12cc430407f986e01fa050c3591aa5014e2dc88c70f4a0c840ac8052813b312c4fd8bff092621ac3118938813727fc2368294811b27f40c08235140500b625088c4804f359c0464025852a0094142802d004e0c6c1dd40998e7a14c40f98136812f12842f840959aa6034a048c4d911a502362508558810327ec626858a80ff2fb40e38259125501de44b84b3095901961f180b503fd010602089fc80c3050c002857480b7025c04980991192171202cc0ed0a5d015602c8a0280a702c40974051831603fa026c00b0e7101260558714807b002c4b4402f93fa002c61b833303a9000e00c8a01000601542c489fe80070064500805300aa280c001890b08da27fa001ca03066a0d0401e801913ee000c026815900a200bc00f89fe805f042c500848b12920d2c50184b317fe27dc6e884a1025e354c6b387a50b8a1874332899113fe27f463c849517da2dfc236800b1896077c47d80cd105600bc2048c37018621ac256897f0091014650180191402014c02a850708da27fa01ec0191402090c4ff401993ee00640018a030ccd00664ff8341025e00643a68159000203ec27d89170b6e014c273838b02ae053408281191406000c02a80510fee121c3fa8843007901464fe800b186e2ffc10d8055071e2fb40ef8941120a0cd400c8341025e1d340ac800101f613ec48b85b700a6139c1c58157020a21f40a6865100a2153432c8de1000612846a98d67002e005463c849512f6223462588fd0b96016c1a0812f0b6e280c0018495082e312c63c8bed0482002c19a887b0716056432c8de10e9a139c27d86731aa622b444c80e901b61c340888b6d0f26212403f80ad08ea1eac34380df10ca04d449d87d70906100403d88f71b9d016e6c78a03092a312c63c838f17da002c33984a11ace2db43c984750a9e21943d085e30e860a1c4c389831b9e031405284830dc1014619a83410e9a000400c80fb02b204bc32c8de109f6245c2db805309ce0e2c0ab811900a2345c0a6810510fa153443f80eb14062ffc00184a11aa6359c02a88431016198448589fd18f21254242806508ee11cc00582411896373c5f6812d123e30dc18a81df0c721a5c12a821b025225043d18657096a184c07a8d030b9625ec44687cb11fa20a42f1826d00be22b41b5805b01060374241886508a601ea02fcd8f06fe1d0c22981a480a30d04097815900a6139c1c58157029a0cd4082805500ba280c5ff80030942354c6b387ed11521fac1bf896b074e00f4330890b13fa31e424a806508ee11cc0058c4b1b9e2fb410b891f186e077c0658255043625045bf8453096a25ec06680e70152012647e87d500f500f643e812f092a105c095894902f900665018341025e01340ac865f003215b401e80a113fe088c085801f0f4a1944343825100a201244fe40518f4a19440b780510ef605d454486a512a21fac30b405181ee198c2d086a302fa255c3f5851300ee21ca024c09509a500f64ff8073186e2ffc10d804d1406088c5f681df128224142598d03027e0e2c2b6801900a60cd4001865f0942) (ReplayFast.packedGroup 6 0x60412084d28043000c4fe8a030302178200fca0305ba1c1c1de8506803b280c23687c8803727dc001824100160604207826104a6008427180d0802f000c4fb89fd03020904269826101c21cca007c9f700060604120800b01361f9a006c00313ee0e5c14986ea8007000c501400593ee001c39040038006003c001800d002227ec00b800513f21e2c09785b90c32024c4fb800513f227ec4ff8525071600c445b400f93f600144fc878b001a004400b812f0b721864047400393ee00144fc89fb0b7227f4120878b027a002c097800312c60fa400388bf00261ba418180bf0266006c0c88521040e022401b8001028204ec0bb8071095214740264003800a27e408c800513f227ec09788c70b7204f4436814d001e006c09e800513f227ec2dc812f118e053408d878b0006181c21c85650ad603d4091400393fa004c00189fe803718e44fd400393ee27f4001838b02d1003e4fb89fd000a27e44fd878b025e02cc08382330ece1984494400593ee27f45018043000a02f411c400593fe27dc4fd8a0313fa090402180270006185405d813d000a1f04097801f0c120444085864112aa019c007892902c219a2002c9fd001600143b18c4b186e2ffc10d886b0086359c50180271b1e151400e801b0076373c4ff80030e4a0b640158bed0416077c6a989410942172c46a826f100a23f4020802d0f42096403b403b8086009c501803b13fd010e50189fd02a605ac02180c10461010e4fb8a03004e25ac4ff4027804e27fa020cde10e8610fc096402b8ea601640bb402798f2280c4fe80050ec6009c0a980470faa01041de87531b9e063402d802a808331e40028763004e011c3ea80410cc2010c02d805d0322017c07840438086373c015404793fa280c013814b028a002c61b8c4b010500ae63c89fd001600143b18c4b186e280c013814b17fe086c435888d028a2fb40ef89410b961ef400d801d008210fc19e855102a6011c6f0802b1aa61e8404b807a808727f45018027029627ec236804305b2051a021c00513f6067409786c0808331e44fe800b000a1d8c6258c371406009c0a58bff043621ac446814517da077c4a0833d0b961ef42a880471bc2010c00e801b14023744114844b0142010404187d48083090c3d0809700f5009e50189fd000a01444fb8a03000a27f409b83d700b2009c62589fd001630dc00287630a8a280c0b68bff043621ac63c888d04de04dc00d801d087e011c6f0804309b613746e78d5305ae03bc5f6880503be25042e587bd0f42025c131807a804f009c239845900820a82013c13707ae115c4fb89fd04620954501816501a2122c243848101aa0e5401389f713fa0014501813707ae016411881e301be03b40b68043048204341f6806b0cbe15b434f86a3015a049435a813880d705e40c18746804f373c16b89f71a2e31e44fe800b000a1d8c6258c37140605b45ff821b10d622345f681df1282172c3de85e50a8a09bc402801b003a10fc0238de1004e1a54681803100fd01465008051077a03fc4fb405f93ee1f745018005033a27ec097800701461b0202eca0313fa054c02d8615117606343a9813d13f604443e1864a80b727dc02189fd09c6137412084d304ce0e5c02d89fd059602dc03a405b93ee280c0a98151072e0a843a9805d022e0af2023c0430832280c09e89fb025e027c500804713fa280c002819d13f604bc0a5878d0d81011e02389f713fa09040c6822e808f011c0c888bd13fa062c3a3404793ee27f4120822e808b35bc095404393fa00140228a0300860f5c1de8753008e2802021ca03000a010c04f83fb13fd010e4fd812f000a06743608de113fa280c02c804513fe340c1fd816d00b627dc63c89fd001600143b18c4b186e280c0b68bff043621ac44681710b961ef4231813f13f604bc0ce86c10fe202c400d801d087e11b423b8dcf01061f5422284d901c622e44c08d530a6601f40218d1680b70a840a3405983160544080404782a604da022c9f7001609040c68058808727dc06e8005027a27f4005824113f604bc0228047008606440c5818d01f2036c1eb8a03090e0b9c4af8420807f280c243803f07a6141a02cc071008900160028a02800727dc4fd800305aa1fa2002c6670009015e4fb839b02b1003e441856d01d500164fb89ff05b20e2c4fe800f000a00ec23689fb025e1d6402c818d0c2a12c414780031216015c49b813101ae1f0c31c86ad1322197435281e30ae2033a02cc9f713fa09044fd812f0176019c31486a70d8100ee333806a800b27dc4ff8d03027e003c4fe813d001630dc12089fb025e312c5008dcf01ba00ec68b80591b1e0b643338d67020a25ac1bf88cf17fe128402d83a70006086c30a80bb000a27dc4ff80590cce27ec4fe8241001e0b6446780030c2a02ec0058c3717fe086c097813d12d6016c25081051ace363c01d8d03189620f400b8c7901ca1d6c1058661019602446a988d112522dfc2e5849301e60c9447e8de10de202a40ad8c630faa049a002c0f901b6378439283d717da017403381df0cba250404e827b02fa172c2aa8949028e122c23983d5042e09f446a8d530f9623f44148735005a1d6c12a800500bd0166500803b13f603246f086fd00b1032650089ff13fa1e4c4fd800f1a06373c01d8d17082231e40058c3702da2ffc10d817101e6)) (q (ReplayFast.packedGroup 6 0x3143708591025e0414029807912521bec089400d800627dc4fe8181048208cc24a822f09a627e433081e312aa231c04c400b80e630da003c00713f9002624a8b7d02b5001e4fb800b18f2003c4fc8b7d000e1f0c0048bff047627fc167838b186e1db408480f7189a020400a400793ee27fc1c58017000e000c4fb8017025e002400789f913fe0b3c1c5818102ae1d9c08486610e4a18ac03c4007800227dc0018011025e0604120800d1402173c2698109003207b40f48a03001a2804003867912b20f5c05a401780122ffc0078b7d047631e40058c37189a020400ac00313ee0004002800b03021d9c0068dcf18f230dc0048bff043608ec482888d1a0627fc09f84a501621cd41e08a0114061c940098153015209f43ea80af088a1d0c04a80a68023003407d8a00801f27dc24a8002801b14dc4ff400993ee000c501859f13f9001e4fb800313fa06040a740059b1e00064ff800313ee27f400582411406060400084d30012012c03884a908da015c130800f071609a2000c00313ee27f4007800914060f1c0008241011a05544fc856f11820604269806703c600144aa80391032164c257850713fe0a3c00f400593ee000c50189fd03020904269800b02aa2df40468bff001e002402a8bed105630dc63c815b078e00540068d53043608ec482888d067a12cc6f0834b000a1c9c121803f0e060abc68080b10b2205fc18c88b907d637440714005800627dc0028a0313fa060412084d303c60234007800900ce004400a815513f2230400388a9101a122c00e89fe801f27f4501816705d627dc00189fd00160904004818109a601c425481d906da1012006c9f7000627f40c0800b1406090403e80090952003c00b8a0305d2003200bc6cd09a6076403a400f800627dc4fe8241030208ba006c9ff000627dc1cb8a03001227f40c08241001601f4254839904d209842694009801222a40024009940204d44fb800318f227f40058c37048200140468bff043605545be823b120a223419e800f02b615445f6882b0966005c2c885831a06313422280a50ae6373c501801b0096060426981e3001a28044fc88c1018600840118de10bf600240438074803727fc68189f7000600340078001004237844fe800b000a05544fc8241011a359c501818109a6078c63c8c3717fe086c5be823b120a22340ad8bed105612cc00b85910b06313419e85511b9e280446080c301a6111401180a50ae602ac032800904da04a400d828d045614cc1718d16804722b4002402193ee000c4fe800502aa27e44608241011a02e44aa81f30216040c014833f022a05740634017800627dc4fe8241011a0554037400f800627dc4fe8a03030214b2006c00313ee27f412081810cc208ba002ca0313ee000c073800513fa002c0c08241092a1d9c003859f09a619840a985ab03c6098400788af116a27fc16c8017000627dc0028007001e27fc16c89fd0302090426981e30b3e1d9c3308495001a373c23682430eb22032006c9f7000600344fe859f001612545be8181036a033463c8c370c1a075435081c502b615446a98005000e003c6818319012e039c45788b317fe2fb4415824109a6078c07d8de10011005e500846d04b609a42548071029e00741478016801327e46a989fd001630dc2598c790b8615dc0048591006a22e4071401789160094406400f800627dc24a88bf13f10036501800313ee003445d89ff000a0e1c4fe800b00fa0604120849513f21b0c2b784d304c2005c2548399001e0a641008774802f27dc4fe8241070e01f4011800313ee00344ff8d03027e27f40c08005092a27e42cf800b16fa009c01580cd100a345c61b8c7902b6191c6b387cb189a2ffc5f6882b014a155c05486af096601246e7826d14020f043ea86c31bc20904269801b0a6608ac0d48129002e10fa007c9f700060604120800b007a12a40b983bd03ae076c20f8422801b27fc4fb8003094a02146b38027189a27f4005807d078230dc0c0824118f2340c09f8a03092a0b445be800f0c1a373c2cf81d50d5e25d4040888d08c602c40da8767002600840548153063a1b3c23387d505060a34006863f0dde111436681cf0f66136403680a106a6052421f88171af63784022402b80061bd44fb4027810a27dc00189fd0016060412080271402134c0ee849513f204bc3d9811301be03b433780f50ad2256a013c9f7000627f4005807d0302090425481dd000627dc4fe82410302134a002c085140627dc00187db092a27e4002866f0fba05e44fc856f004e078c2f74005800627dc4fe8181048200140f184d2800b000c4fb849513f20014015811d02420efa015c00313ee001424488ab092a17ec043808b005627e42b784850fb61f7424582dd13fa060407e8a010e0e057c2e68069061209a4019811f09fe0362015c9f7071627fa010c9f7000627f4120800b0302103c3b381a909a6054c49a839d00260e0a007c9f700fa058c007401f860e0e32002c00313ee0b744fe800b0302090455189ff140612544fc856f003e01f4207802109a6094c1308767115600140a98433010e12ac3a985070726104a010c00313ee27f40c0824103c6134a00fc00313ee27f424a87dd003e280401080dd13f215bc5518181004e078c0318767112a22ac330804f0bde24a43f0811d01f9009e00189f713fa) (q (ReplayFast.packedGroup 2 0x167c37a80088003280c000800313ee00144fe818100261d9c0a9827d13fd001600189fd030200142f08a02800b27dc0398005000e002c001800d1bc212840748d671aa627f40c0802f048212cc63c8bff14061bd424a876709a619840488bed13f22df40f180f31056033447e87a1005a1d0c13c814300c2) (ReplayFast.packedGroup 0 0x4fb8003001627f463c80011406))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000a090000400a0001000000004000080084000000020000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000a090000400a0001000000004000080084000000020000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000a090000400a0001000000004000080084000000020000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 86, 91, 103, 122, 156, 173, 175, 186, 204, 207, 213, 215, 234] 0x40000a090000400a0001000000004000080084000000020000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
