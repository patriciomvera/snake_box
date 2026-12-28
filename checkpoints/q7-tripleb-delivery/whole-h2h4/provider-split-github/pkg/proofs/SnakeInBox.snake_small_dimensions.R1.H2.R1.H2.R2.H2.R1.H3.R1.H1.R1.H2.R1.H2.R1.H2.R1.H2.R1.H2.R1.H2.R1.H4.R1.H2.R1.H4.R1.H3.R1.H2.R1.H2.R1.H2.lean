import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea39462865)) (.fork (leaf 0x19224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22e44c889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc2d7e23c)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239464869)) (.fork (leaf 0x1a228448889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xb1d5c2b6)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023846e8d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c244)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2744680d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1a233c668cb)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33837) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc9d8c240)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c43786d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x20238460881)) (.fork (leaf 0x1e62d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb9d6c236)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xd8daa248)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc5588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc32855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1322240c809)) (.fork (leaf 0x17e2e45b897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc658523e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x16e2d4598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2644a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5d64234)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x1722d454839) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xd55a3246)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 10 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12223c46889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1d239c728e3)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e43b859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c678af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcdd94242)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5b036)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d88a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdc5b124a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d439865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12620c09803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc4581300)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1e22c457891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1181e9)) (.fork (leaf 0x13625c49883) (leaf 0x139842))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11a804)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123816)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1b235c6a8d3)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xcbd9031e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x87)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbcd722e2)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f43a83d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1d239434865)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12589a)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2444688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1ea3946a8c5)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc7d8830e)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde19c2782f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x1762d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb7d68236)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x124818)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14224446889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1ee3cc738e3)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021e43a839) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x140850))) (.fork (.fork (leaf 0xd219422825) (leaf 0x122814)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x73066)) (.fork (leaf 0x1722d452895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc0d7a2f2)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239452865)) (.fork (leaf 0x18624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622a453889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdd5b324a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21a432849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822f45a89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x101147) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc357f2fc)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822c457891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x340580a012223846010) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb2d5e2ba)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45b899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd259d338)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b235462895)) (.fork (leaf 0xe21b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2444788b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de3ac678cb)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13a2544681d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xcad8e240)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca12422843) (leaf 0x85)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbbd702de)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x102a03) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd219c32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd9dac248)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec35863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c53867)) (.fork (leaf 0x19626c45883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba354668c5)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb214424809) (leaf 0x19222424809)) (.fork (leaf 0x1722dc53897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422744d88d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc758723e)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16a2744a893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6d66234)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x1722d44c839) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xd5da4346)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43282d) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a473869)) (.fork (leaf 0x16224447889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc728e3)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43a869) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xced96242)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61dc39863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6b056)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbfd782ee)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d2394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1171a7) (leaf 0x143856))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xdcdb224a)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15623445883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822fc5d8af) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x18620c21803)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11f80e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1de1bc35867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c457831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822e45a839) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd45a1246)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee3cc6b8d3)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x121892)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1cc29833) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5702e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbdd742e6)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5589b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb024a)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744688b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de39c678c7)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53837) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x120810)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e470881)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8d6a236)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x133836))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd7da8248)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x1a224446889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb0d5a2b2)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021e434839) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e891) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722844c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11e80c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da394628a5)) (.fork (leaf 0x13224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45d89d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12681c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ca31452865)) (.fork (leaf 0x15226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea15429815) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc357f23c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c63897)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622bc54831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0x1a22c448889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb255d2b8)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3985b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc54839) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1822844e821) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd1d9c336)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21b435865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac668cb)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac738af)) (.fork (leaf 0x17a2844e88d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xca58d240)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2744a815) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba56d236)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5589b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd95ab248)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15626c45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63cc5d8b3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d432855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x15222414809)) (.fork (leaf 0x17e2e45b837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422744d895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc6d8623e)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2d459893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2644a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb6565234)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45a899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd5da4246)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14224447889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da3ac728e3)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda19431845) (leaf 0xce595242)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc31833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6a054)) (.fork (leaf 0x1722d4598a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbf57723a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdc5b1360)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 8 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469893)) (.fork (leaf 0x1d61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc4d82302)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1be35c69897)) (.fork (leaf 0xde1ac3382f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622bc48831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1a626c49883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb4561234)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45a899) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63d479873)) (.fork (leaf 0x15629c51883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x123896)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 5 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x121812)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5602c)) (.fork (leaf 0x1e62dc59893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021f43685d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdb5af24a)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2444688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be35c678c7)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102175) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc53897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2744d895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc8589310)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc60881)) (.fork (leaf 0x1762d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a2744c895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb8569236)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x124898)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c69897)) (.fork (leaf 0xe21bc35867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c64869)) (.fork (leaf 0x16224446889) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1f63cc758e3)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a839) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422744c821) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea19422825) (leaf 0x122894)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39863) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xc157b2f4)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3b472865)) (.fork (leaf 0x18628c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a453889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xdd5b3364)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62744d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc3d802fe)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c457831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1161e9)) (.fork (leaf 0x13625449883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb355f2bc)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc4c839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd2d9e33a)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63ac6d8cb)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc33837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcb58f240)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbc5712e0)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021f43d875) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12581a)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce31c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1da394668c5)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ea1d432855) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x17a2844e89b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc758730c)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2d459833) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45a839) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd65a5348)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3646b8d3)) (.fork (leaf 0xda1942682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a224447889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac738e3)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e43a859) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844e899) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcf597242)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61dc39853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x72064)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239462865)) (.fork (leaf 0x14624c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdcdb2362)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12222408809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11f88e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13a2644a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb5563234)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd4da2246)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c72869)) (.fork (leaf 0x11518f) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc6d8d3)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43b875) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcd593242)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5a034)) (.fork (leaf 0x1e62ec59893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13225c4a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3a472865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc5583b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdbdb035e)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b8c7)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe619431843) (leaf 0x120890)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x108a0f) (leaf 0x12c828))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c470881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643484))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb956b236)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xd85a9248)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21bc3582f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c4578a9) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a472869)) (.fork (leaf 0x16228448889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb155b2b4)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x116a2b)) (.fork (leaf 0x1021e42c839) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822e45b899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd159b244)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63746d85b)) (.fork (leaf 0x1e61ec39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22844c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11e88c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da39452865)) (.fork (leaf 0x15224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xdedb624c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xed66ee8df083df392c0f78e4c87633b5c1d843b3848603521cdc39b1dc10ec61cd8ede86470c8c53941cf839e0ec453743af84ea0eba1d8c6b50d5d0ebe3a18a76875b22bc44d834c86470c8c5698324875326ac4bc43a7967625e21d2ce8707ee3a221d0cecb092e3b321cfc7d315ea1f421cec7b116421eba1cdcedb03e63b721ccc81904810e1e40c8386871b28f452b438b82be078a1c4ca7911b10e1e40b81d0833f067c536415d82ba061c0f143858fb21f6c542437d915e226c1a7437b87862b4c1e2437394ea2174596885686d31f2c59087c8861f0c3c5394365903e19ac2c3854c868f1dcc4bc433f8ada29d219ec24304450a8e0f9833509810a76151829d0391020e53b83bf078e020c1f981d4867729b408f844b04ad064e42a819310b50ce650f86a48657088c564821c86370664536431991be23840e843178fba1f5c0f1430d90ca0c3218ac895111a2a12188c2f705f20722187c305105e0c3643481e28617037c07081d4860f1ffc40181d0860b29cc41581bd105d0c0e17782eb03910bfe153827e85eb0bd417981c885b30b4c16c81d485cf3bf4786426784ce3552172c2671aa50b761338d5085b7099c6a742cd84ce3532089c11318d50b260898c688583044c63342bd8226319215bc11318c507f60fe8c5c856307f462d42ad83fa3162155c1fd18ad0a860fe8c5483ff07fc620429983fe30fa14bc1ff18790a560ff8c3a852707fc61c4291801630c2147c25b17c50a3612d8be08517096c5ef428984b62f72143c235178109461288bb0850b09445d7425384a62e8a12ec2531741081e5c9825d040e2e12141c25d17010a064008a7484ff0d7c1a6426d94da18f457a863a80d301a40e442679a9200046a542638d661ad435b86b903c61fdc3fc8a8484af0654536424580ea01ba120c8e311ca0742104cbb9177608062b18a6e83ff30d40f48c3683fb314462981238bda29b409185f114f107ee6368c6f029f053c535411398be07b463040cd984630845598bfc8017002c6088c1e8017098c066825b17ca09645eb8257178e09445db811303fa07fc100820903f6002c7858f09168d002e0058b5483f707ec5b1420984822db2100c20916f507fe1008b8a83fb07f45cd4113848a2ea2066c25b04b208d4128825317f22fec5f38be917c62f4c5ea8bc917862ec45d180cd040e07fc5c18b8516fe2dcc0898b70819b2e4c0668b8c84c7096c12c8235181a303c5fe826117ea2f8c5ea8bc117722a845dd426197fa2f9c5558be884bb09745b781e516e109760ff8b7284b72f640f58bda84b308d412b8bc4846b096412d8235040e07fc5ca8b97171e2e0c5c28b7f16e604445b8425b84a62e9212cc2511765095e12b8253048a2e9a12bc2511769094e5ce8003173d09465d581e7175909160fe8235173107f610081fd17110806104820116f10826120820916d5090612082451e123c1c5a2424580162d4a120c1fb16c108d60fe8207170d07f610081fd16ed0806104820116d1082610482351e0e3c145a1423580162d42104c1fb16bd081e0fe81ff16e907f610081fd16cd080610082071e0a3c0c5a0420780162d3a100c1fb16b907fe0fe8b6503fe08047808eff167908060058b4a83ff07ec5ac41fd83fa07fc7818f01167d07fe0058b4c83fb2d6c0fdca6716ad002e5318b4880130024578800a83eb0024577800a83e70024576800a83e30024575800a83df0024571800a800f0024567800a800b001454a800683db0014549800683d70014548800680070014547800680030004546800283d30004545800283cf0004544800283cb0004543800283c729a45328a8083ab299c5318a7e83a329945348a7c8393298c5338a7a838f295400541c58ece001a0dec763000d06b63b0800683271d7400341918eb6001a0c7c609000d063630380068317181400341898c06001a0c3c601000d06162ff800682ef17f400341758bf6001a0b9c5f9000d05b62fb800682cb171c001415f8b02001a0aec57d000d056e2bc800682a315dc00341498aea001a09cc543000d04de2a08006826b14fc00341338a7a001a098c539000d04be29b8006825b14d4003412b8a66001a094c531000d049e2898002824b144400141218a1e000a089c50b000504462848002821f001c2838004820b001c28280048203001c281800481ff001c280800481fb001c27f800481f7001c27e800481f3000c27a800081cf000c279800081bb000c2788000819f13ac00440cb89ce0022060c4bb001102f625b8008813f1184004409b8716002204cc2990009025e14b8004812b0a540024093851e0012048c2890009023e1438004811b096c000408b84ae0002044c2510011021e09c8004810b04dc00240838266001203cc12d000901b6095800480d70404000406981fe0002033c0fd0001019607d800080c703e400040618132001202fc09500090176047800480b7022c002405980da000202bc06b00010156034800080a7018c002404b80be001201fc057000900f602a8004805f014c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xb362a082cd095a34842668d30895b12b469f45419a1614fe67b853d99c214ee6658539997614de65282b799220a860fd8c7e8527309c12e41fb894207ec15b82a1188e309414941fb83f631c2250cc13093f2fac5ff420996fe0822173cb7d04110a3e173828f093e3bca147c28f1df50b9e17384a1093e3bc2250c28f1df10f5e1eb8eb509423aaa1ebc3d71d7d12be2578eb309423aa2257c3d71d7911ee23d8eb109423a9a23dc3d71d750b9617283831c910b960f78e5485bb0b741c18e4685bb07bc72942db85b60e0c72142db83de393a160c2c105b6126c6b942db89523602160c4a51b1d0af615e82c1093635c2160c4a91afd0af62528d8c855b0ab415e849b1add0af62548d7c855b12946c542ab85560ab424d8d6c855b12a46bd42ab894a3622133c2670556133469c42ab895a351a14ac2e5052a133469b4295895a3512144c2dd0512133469a4289895a350a142c2db050a13346994285895a3502141c2830582094c62582ac850707ec63a425d84ba0af41558295189109760fd8c7284130a2423d8209050a097414184ae897b175c53744b5917a29d220fc86710c6107c186441d83ce154c2a643c793fe29dc5028a01097a0f1a081c1e9072a041c081426993fe12d212fca7707ea1072000c00104d20e4c12f438d916a22f40518352801300241c6436583ce0d920e7c1c3039d14d6025803f01b514ce10d8ac1043d14c6537868915f61a1a09dc1ed07ea04540d1810b02750ee61dc80d88327064c53a437b86f629da297c63714d914b631e8a6c8a571a1453745178d0629ba28ac68914dd144e31c8a6c8a2318ec536431f863e29ca287c1f3146113b6002876c83eb07d4276450d906229ca285c85f14e914264168a728a0f000412f4505905e29ca1dfc3bf14ed140e0f48102863b0c745394321864229ca193c32714e50c961928a728a03079c037446583ca00a20cdc19b14d90a6e002829a87db0f1c53b43bd877a29da1e1c3c314ed0f061e08a76878b0f1453b43eb87da29e21f4c3eb14f109561f48a7883e307c42324197832e29b20c0c18114d505ee0bd8a6a82fb05f4535417f82fe29aa003c00704a913fe0fa8a5289fb216c53a44fb90aa29d227cc00914ad13be3408a6e852f079c2a6428b801213ba01cc03914d5094e14b828b185603346168c11182a30041298be7016e2fa2145cc11051513de11f822489eb382c1fe8e0c82f305e453544f3816602bc0e4436d86da224c1a744af895e2e42145c28b18310e861d08ed089e30e84767420984122ef223dc47b179913ae537855f09d329bc35b868488ab11542208a8289cf3ab44d28eae89cb33cc35d8cf489bf382c4358e0c89b70c0c1b1835289af192c0dd81e309a300140ea44cd9a5e092469644c79a0233cc67a8aca898336e43ef8dba897f0d2c554835486230c4424344bd84e629ca1f3ca77096a0dec1f34473862e11cc0f144bb816a1364112419d833a29b225cc11b0e2229b225bc9fb13ee2a1225aca77140228145398273077d12ce1a88ad7069512c6433886315090f9e4f6880114e50b8e115821a852308ac10d828d839a072c0e4428794da17ac20c4261866221ac539425b8c32186c0e8425987ce29e211ac1e50a2d07fe30a860f03a107f63b989890f71044e537868916021a12063cdb905c636ea005c4b10966044c0fe8251189e07fc1468287001608d412c825b186230cc13080c717d2308c2c98bba818f2f045ea829117ce30840638bc885232f8c5e88be117ee30246088c1a850f0a1c5f88291019a3012146c291019a0a346048c1d001630ca259c1fb18f112c663e8c8a853307ec63b4251853212c41458c1d04a20a3460544b1985e0a2c6088c18851709446038c0504c2094e1038bec84a3081c1438bf2840f0a2c25884b304a2094c2578206896708245df44b188f62f3a257cb8d00a22e3a256cd3b000e34f2254cd75000a35da252cd830eee36121c1ce3f07063902250cea3131a3a921d0c3a11d9a113c76543a1874229da24fceed03ea3bba147cef500123bda146c28717ee0a3c23d825917a50a1e146849f04120a1a24fc47b17a1126e53a8d670eae35a224cca6d034e010418d447b97920cfc5e544759842308c0ccc5c10b76078a0cacdb31b8e37246dc8dbb1b5a2b746d2406d94da0654036819888e71ce43dc446d8d6e1ad418b446b80020a94134825e88c71a1c53744019d0e1004744446194de280434143f99d0e0fe4744416d94de05d40b6868288bf29b431b81730272078a22ec82914e5114633f8a6e82e729b420c81730c6d113e5078a6e889b02d41bf834e888b02d426e834e887f1e143c581d080a314ac0288a6c887b0f04215c3f307ea0752043c7f50ff6078a03cca7900f2021c1f44425905629ca211ce87125e3a2220fc645150909d624b827512020f0220ec10b06f510663198a6c882f29dc1fa810b0785105653b83f502160f12206c243027e0caa205c3ed15720f9a1ffc5c30b8a2a12015c02b14d50e867658ecd0742280c53943fd90f221cc0f143e3956e066a1f0c85914e90f7e6538cbc87bb20cc53943db90be2bf442e43d988062a0a0cfca6d033e2ae418d43d79d6e07c475c43d5958e086a1e9c23f01b50f3e7438e89127624f40f143c983c61ce441943bb872229da1dccaa301a90ede1a78adf0695)) (q (ReplayFast.packedGroup 6 0x287c3288a01089e27fc5398a7704e60e041bc83fd063e0c9c217843300aa07240318067078203041148a828117022c3ee8a75032617e453645e1837e07040e442298452164611c821c87fb09a4500844f00c60c7c02a81c884db1f3458d87ce832702ac0c94261845604fc10e41938cb2090c10e822b14d5022e53a80ab1cae32e47108dd10ce229b464689ab0bde3b040c98ac7037e07045378cc7011629d450f408b9daa1944500844f13fe27ec4fb8a731bc229dc73285e906c619d425a834d0012151c74b8a6b18fa08ac31a8d1d043a094c1418617004e325c00581c9196215940458cc3064e33541fe8cc714de3abc536866f098236446d28df514ea34240f686630cee05cc2b88cab00a2099c660857519a215f467684c7076a345414a82bd1b3a36c46e38ddb1bda380c2c885930b2e09b453a8e191c1a098418583d303bd09b671582dd1cbe39b430387550bc21f4c31f826c87fb18ac1fe84fd0ad1064e53689ab14ea287c328819314dd18fe31f83848cf737fc33ccde11bd119de65086431945181e53c8e77074a166c73f8e8f0c0d19d66ab83af1ab117c62f88a748ce709ac0e446718cb202ac121821d045629aa337ce3306ea38d21f8cd570e8235620afc56909fa057c355419394ea287c50085e314e6064c25a85e887df0fc41f7466d8a16052427d466986c60dd41e4466399e61b4467a422f94ee233a114c22f04522a0a32cc13f14d519464f68b3a8bdf29d405581c314de287c2f780ab0c0629aa2f7ca6d0bc626ac0c984b50bd20d441ba85ee832729d40c985690c5504b609685108c7b1acc31e4649845629aa2e5c6b50b9519161158a6a8313062423146418486034231ec6b9150918ee7018e188c7304e4097852c80e301c428046379c3238aa31acc45021a310a22fc0ff01f604bc22f40a982b20862026c04d015118ce0558367069a0aa4152828c8c5f29d43a4850b038a1f4a2f8c5f1061a13f2315c31703c61d243e945f194ea2bf42b485f08c430d8c1a6461d8e761ed230cc22b14d518363aa89a10fa5182e13081d48c133ab422d8eae8c0f16dc23d839b0a960a641d882c887df0fbc5414605858e0b2c25f4603845610320e7c1c30bc62bf40e746018d6e078a2ffc2b5055e0a322fec35115b20d322fdccd119cd17e62fa8b1b0a4e26ac3e745f78f662c543da45f58a4e26ac3e645598ab20a5a0c9c1930d6e1aaa0fec31703c61cec0fe45ef838629cc2f785e307920c3457d850d0e72078c2f9c6b70ad21aaa2f8ca75061a078c3a4850a8bdf2bf44e381cf079117b62aa82968bd302ac1b183508bcf086455f821e8bcb146c11a45e38bbe177635a86ac8bb7262439f85d98f6204cc3dc43c994e60c3c186855f0791175e18681e30e7214320c9c1930d561ad40f145d194e61cfc50684248b9f185c1718a6a839f177c0e745cd816a08fc068444f9422113c539415b89de056c23145cb8bc61ab22e4c9a709f10606535817b156a06022e3c51d046917161ca83930391170e2ea85168b7f29cc2af852b02be14122dec44f092227b21f1ca6d07c60c6a054c02d0152050423245b984d6141a08cc1190a05154e0d181a703a9125e24884868817102c53c444f889e125c53b437586ea22a4539454785720aec0e445459cce39f22a1ce671cf10b6e72d8e3705b515067088e22856f0adc700453f9bca380229ecde51bf514ee6df8dd48a7336546d444ad9b2a36ba252c4ad094914de67c8d0c89af33e468944cd8526338a254cccd19c512866668ce8848b091465e40298052326224fcc811931126e0148c9285eb320464942cd856e151c6fe42b7856e15146f342b78556150c6eb42ab850a13346e04285850a12a46d54285856e0a1415582cd1abd0ade24d8d96850b0a8414285411a490a86150853f1a1d0a8614e853d19f50a76149853b19c90a4e1498539199d0a4e1228537197d09160fd82b7195107ee01482a1192902960f3801305ea0912014c29303f6320a007c00f001a0794024829d005101be0f380a500ea070403743d78c8606d426b4207840e154a12ec207182a09742508c288527081c149849f182d0e861eb83a08a9315241d0454d87ae15322dbc5490a99169e7418e948b473a14749459b9d063a4a2ccce611ce5165e7308e708b2738bc17245919c12387a2c7ce071c3d160e7048e1c8b03381c70e457f9bba37ca2becdb51b9515ee6db8dca8af336d46e645779b6e37322bac2c11b41099e68c82668ae7346c133457199e234122b7ccef1a0915b66788d068acb331466c400b801632d22b1c00b1965154e60a8292840f154c1038bee8aa72fac601428f9dca0a3a164cee3051d0ac67728ee885333b8c774425184a23272141c2511935002e128800b193d094e1418c8484a3154c14c82c90562094c1288c4c8aa70a0c64445518506321a147cee7051d0e6e76c839a87433b241d0454d9d8e0e82278cec509e1152e76184f087af3a841eb45499d3e0f5a257ce9d095d11ee74d84ae87073a6423d42e59c7a0b9216ece3b05b907be71c81ef070639120f7c1ef1ca1151e6f185459ba6150e6de84cd9b4e12a624d8d928583359416042bd9ac60af2156cd61055912966ae82aa89370b3425284a91ab6126c6b544a9895235e2252c4a51b0d099e6958266852b34a414a42899a4e0a22256cd230509) (q (ReplayFast.packedGroup 6 0x146628c82348ddb0dfc1ab46eb81721402373c0d715320362290c5210b2d1b7e0fd824507be04b464646d78dae29d426f8a7281b7035c54d80da8db7385436cc6bd1c4e07ba0d8cca10362328a1d9c04f07651b5e70583371c1903a661180e9184118de701863705b91b561d283cf14f115066dc8add1b750b6e2a082da8da7225c44546d186be29ca367c6ab16061aa2227c44f14dd045e53c83f5022e0fa2329c6530ad617b2364c5870aaa194c36446cd828e052c0e44451961a114204ac09503a91b2e66e84e519ce33f2335c56b0cd60ce2364c8150ad60a5a263cd03098e337467346398f66187431c81e2897f02c42324433886612fc0f143fb87f62a0a1ecce871d1210041ec442f99e61ae467a438b885e1aac1c583e0821b043453546bf87ee101453c81d512761afa363c4ff1cd90ee62ae81e2864329cc1388320832306441cf432194e60c9c54f83208087010c1dc46c58dfe15842d546c3940213ba35fc00303c505d60ba85128d5b29b40cd8a9903391a3e12486ac897b092c12b410994de042408384ef13fe29da06aca6b021a05f202dc0d500b60342086c10d097a29da346c4c11b8506ee1b182f10bf906d66508ca3036a06ec0ea40e581c6039454146699cee166c2db839b05ce39fc747847b0a960ec4524868c8c430c0c3104607914622b4542459394e628043374509933a1f6c13644e794e619a4284425389ce323c5368a6b18fa04b41298c9719550b9e17386068a930b9c2a445218d1e164a16dc5210d1e0b6a1c1c2e7070507be34781ee8aa3139c2a844a587e21292156c3f105590af61f882bc8aeb0fc42ba420989ce094a014c20909ce00a2128c4e704a10a1627383f104120a12266c4e70412133214ec4e704120a72166c20907e2139c16642ab8412139c1f882ab1ba9126e10484e709350a862738209054109162738209048907ee273820903f5019e273820900cd0a4e2738209052633a22b2c00b0ac90ade27383f104120ada2dbc2e70b6d0e8617383a08a9b0b9c2a644af85ce12ba23dc2e708f5166629085988b2f14842cb42dd8d1e0b72172c68f1c620b9235ec5211cb913fe2908e5e899f16142c481d0895722b427f43af8e820ebc539424d8956111c1c0824d099e0a2a351c5850b1209020abca7703aa10ac13883c082a7054c0ab81c884430884558822282c729cc0e886a30e6610920b0c16102c6072235cc6d50da2078a359c6b702251a962848b150a091a8e406880f03a11a86225811b04ad1a7e05180d68d3b0a9415481c88d3715a41f04699943a17ac356469794e60d8c19142ff89ba0bfa34ac23f0142087a16ac2d505ae2a0a345c7890ceb22d444546578736152c1d8868c8c931a9c58686a48ac7195c5374283896a22d41db400b89ce158c1418c8d0c121a2c00542838506002a304c12d18f5148672b88e689cf310c2738c43188a043453544e794ee12f462242e789ce29e475786090c910826104852105cd0fc61f8867514e51a3e71a88af1c651a36775828e8d17094c12845d78bae29ca344c0a104860982285c0a10296142a343c14d08921082341c14b0d05116e22d844b12f1180e05086028327224c0c9450b80921a0a0c8c1c50322142a342c8130d011a0e01684648d03287c328467f84021584192467195ee16b2337ca730e821584212466995f20f72322c64515ee170a331c44b084119663db87b90a4226340bc40cf94ee0f041df80cf07dd19264d58a6c8b8729bc35a85c28c8b29bc35a85d508c518fe4c687b28c6b09ac13e461d8f6606b43d846198a4211940a58a6a8bbb1c2410e813f14d5061e27781870a5509f613e8506826f29bc0b685dc826704dc09985a88c0b08ac0a6821c8bdf0c5c30e81e28bb30c5c0f1873b0f71172e50e85ca85bf0b7c0ea44fb894e121a037c08100dd02a611e80a880132864004414989f618bc285814903c514ce7478e91074a39d473d451185520a942f044959cf63a2a219ccf30d8633d212ec433040f12540fa40cd9bd237fc70a4067840e033412e405580aa08ac53540558156019c10f823f00a906ae6cc8dac825b32840d58ca2818329ac0ea85530066060202ac0ab025a17f41a88055096a29d450f815f01561764322853314da26ac2e78511018214ca2ecc5d9015629b4299822b14d517664d5852f0c55057e53a815e8a5f1f742fc441f883e14ba1f4ca7904b22b541f4412d825a02ac0338649047e087a1bace691cf504b61b18a73025a2804537412d815617642f780670c3229b41bf89ab02590a1e14c82c8825b02ac53685cf025a29e41b3836314e602ac53685cf14d60dd42ed8a770696179c536836b06ba181416285270832048c1148254825b29b414385eb0259186630c85328bdf02ac03386490a6629bc53685ef0bc6287c53a45ef8cd229d22f4ccc919a117662ec836314e62804537451194da177c356818b0a2117662f48a6d0bb21f742fc8a748bb31764537866914e917a632480ab00ce14ca2ecc067015629bc322853314da178c50f8a74897f33cc3638cf4885f1aac0ba86a48013269c00443fd88b629b2114c239048e0fba033c055015617f41b18a7314ea019c5008a6e83271d042ec40c1845629aa045c2b5055e0722033ca1f0ca217fc1bf84be80ab02ac04583670c660d441a682a9054a29bc1b38a750156) (ReplayFast.packedGroup 6 0xedc1f245af99e61aec67a40898432022410d45318b7e078a1e1c3ed0786113c3c7451994ea21a434d44eb8cca13aa098c1310b5d0d364578897069913ae2b5855688e714a411a4449915e225c1a74413895e195a208c5610a61103e1d084f10cd10aae3fe82aa8317190c32581e282eb062c0ba44098a4a096c28c81d087b717dc28f847285032804537403b807629bc37d8a74807700ec53c88d882c7197c3308162807710242088413081e11242258a6d0f06158c2428a6f0ac202d414083da805700ac01d43db8ee629bc5008a750a5e1b7c50f83db0be213ac01885df0e4d1e0e2258a6d08921024209840f114e1dcc05a821b14de1a9450085610f0615b41768a750a5e19543c9478394de15845378a0108921dcc2258a6d0822103c53a88010a5e1b7c32a83db09d51d6e3be86150eb51dfe09585a88ef3162c28e85aa8baf1adc35a85d68e4f1a9434746df916a1c9a11bc227046e08722c8c2270b2119a61cd83b1050d0b7e53c8e751cf60b7a2a5c54b07611226244848d150510263518a6f12da1bfc32e8a470df210242088413081e1e345368710816f1de405b86de8aff1e0c33442e78f060b9a29dc77f0a7513fe3bf857e876b1dfc1da4029816e00a2266c0b70ef2133214ec0b70ef20a72166c77f0ef202dc27f82cc893702dc24d42a1816e1de41504245816e1de412241fb816e07ea033c0b700cd0f7e3bc83de85271de405b82928acb1de42b2400b8ef2002c6628cda856f1dfc3bc80b709fe0ada1cdc78307350ec63c183b08f331dfc6ec47978ef2330a3cac779198117463bf8dda8a63229c2e842ab8f0e0aaa0d6c31704d9044e0898530826704cc18681e3035a1432232ca79118900ee01d846482bb0c5c28f815d04d91e4e0c3830e86ab0d3455783548c030dfc05a834a80631ad4300400f8062003a3a1c1070a0514c62958531089e1d0a3a6c0310e991e3e08684ee8557225c526858d0ce90a163bc877f016e0a1429d85410555195e3c1854d0cad1e3647388d90cc629e23c4c4a909af135c144478594d600dc5358107009710dc0bc403d807a012c0cf45418a8236923c1ced30d7e3b523bfcdcf0efe373c53a88051ba11dfe53982f11ba1131e67684c68ef710ac02d837907020fba2d9c1230d7e24541f4418f8b5e2bcc2d94189831e06220a2c617028a29b208cc1070231141653987fd112e14123bcccb70ac632e23b4c0e70a521da21eec6c71cfd0c5618a83dc8a6f14dc252425d845a09723bbc5290f9d02a626e80a88edf08fc05a85e68edb0d4c56d83508ed70dfc05183528ed310fc13646d18ada204c40086d106a502a605a80a88ec31d8405bcbe7016e2fa22a1ccd319ce150a3b3c2dd1b61117653988a70ac211723b2c36301460d423b1c77b0f0207423b0cc1100cd1d7e539889307b91d6e294875a8ebb29dc0ea827101051d6e2c585c6832b371c0ca8db91b761d146cc87e5085e1d661448cfd1a2111f6242847d0435166627485988eaf041c1df405f863e017c193442594e61584212411d823a040a144c4ff0511129627f84a4852b13fc14a457389fe15ca133c4ff04cd0a1627f8284855713fc155475394ee12441c883ec884b29cc50084248ea329dc2e2842b06f5057629584ef0b5204ac0ae474f8ae21f4a3a6c0b3008e1192247c48f03e91d2e02786408e8f1bfc37c45e99a02131c27285e88d1f08741ea868e8d731ae453743db94ea1d2443283da8e8b36e43f78dba8a8733fc66384a888471e2429487c885bf3a2c74684231cca150a063cdb91b76031c16f4743821a0efa3a0c0ff020a175a1dcca7307720c3a06dc6a509dd01fe03f80da883b159c20e473d8cbe19840e840879b72021c6dd45f988be17e239dc8cf14ed1cde2c5824089ff347c3528d1c84a313fc1288735192d09461288cae8e6b32846518c8f158a3232341ce870d063a22398c3fd134229e2397c5890b8d1cb6537865d1402158408686ff09dd1cae3bf85e48e5306a40d28a828aaf155c14b4727896a02d41a5470989ba0564112470198fa127c5358cab195a04b464682f48ddf02ac11583d587aa08722d6c37f01160eda275c4eb0b33061c0f1459794da07fc20c45718eae29d22b6c81b14e90fc62b8856d19e633d46758acb19b905462d681510b550b9617283f0855b0b942cb428985120ab227fc25119610fc627f8598858313fc73741ef83de384471442bd857a0fc41608da28d7b0af46cf42dd857a36720f7c1ef0d7902ee71682dc817302e405d46bf94ea28aa1fec9b507f91a963848a6e839f158c0e745bf8b7e29ba31ac2af05d618d2350c8a70e0105560aa86a08c8b19145374633872618d22eec6ff0bb9173e564863287f7184c2e740a5801a02921fcce871d120fe41fd4683880e1afa1f2c6a514e5029e0538682801322ec004425d86de0972048ca790122025c1f2414f8ac6053c3778218893f154424f43658aae15ac1b24725849208fc32440d381b22ab406947238e7e26243d84721896a22d405a83508e3f02d42fe471d839a1bec537471b940227b238cca1f13d91c062b087008e07147c3db47018e7e283441a43db87b629d237ece2b05b91bee4008a010def195434046f394ea200450f84fc8de3171431a81c8817702ec0e4452d8156031209ac135025614b227dc1c309f51146537845109dd)))) (q (q (ReplayFast.packedGroup 6 0x110c09384d9027e233c53a8a770722207c05a824301b617d411b85dd0bce08b4228877306f212144538a6f0ac213641a883590e8228042df8599030e057240fc4d90d1229aa40ec53709ca29ba3bcca6f0df629d2332ca6f099a1992382c4d90df629d2093c1270ffa29d2332c4e50a6d17d605a840c824f29d445a8787024e29ba130c0ab04c1036e05a80da829f090c0a080b514ee10dc1c885e70bba0a341e182f7054a0f3400041278d92225c5228241024e222a06dc243029d03560c080d501b514e653c88d88a0f1a9411585610ef104de09b880114e9139e0e680ad0bcd10be6d284c10a710ff6002803087b70d741bc8350873b229c28e839c877707340e5828d0d3a141a1a5c249016a179a163c2890503334436541378f560ff453a803b026e26341408a4711c62394275869e85030eec05a8a6b026e0a044678a77086e13644c68a75007617d41fe8a6d07b6287c5378a010ac20b1c24285ff06fe0d2a163c773074e0b1c30b8b030c4610bc236826c87b729bc53585e7049229dc21b8a1f131a29b42f986af07710eee32a8a6e87731dcc1ed42c794de073c2f983da850329d437d8a6e826f29d409b82810df629ba140c8cf0775051627383b8826f29b453a8a6b0e0a233c26c803b0bea02c653787e3016a29bc2b0828107fa04dc13e82c705960d2c17c846f0d9a0efc058847c826f1dcc1408a6f091a229c2b08655143e14bc3a982b107ca1e4c18787330d4a177c09b8145074e1c5c4c286648fc7184c52386ff0d461f3a3a9ca6f0caa29dc3a9849107ee0efc08687e28e0b29d437d8a6e83f30c0c0fc466590c629bc2b084b10c7a1c1429545f594ea29bc3648897148a09042c5868a89f322dc512871709f109f6157827c89cf1ce427344fd874e1854120442599ba1992158c8a708490a3e158828e827329b42fa852702710f8627e8b1b07c1205615c88149017202c53741138ac21bfc089481b8e22193c35747b782521eda40ac28d0f51101e2038c2289af135c27246438a521cba2afc55f0c8502ee70a80ba9023028c376480f829a1bba406c6bd1b61031e70b80ba810f031c043480b8ac21bfc0c346af8bbe1ad43574809862e18ac293826c900f13cc376455d8aba21a441a41398272144a164c4a101950a6614c82c88d5f1abc57e85e2900b1b2c14446c5914e14743624519963614622fcc5f914d91ffe03382f48ff736c43fccdc70f2d1fde6fa853c8feb0bb40fcc35f06a902e617b82f9017207e2040c0810a01165e33585968fdf0a3425d466594de331c27286648fdb36443f047eb805607223f4c5eb1ced11462288a768fcf381470c47e388c21adc35a84ec8fc312b4260878e87633a2c1d8475f879a0f0a2e4ca250b911436449875f15f614322e8c16f033d13ae2c284ea87af0f5c65045738d9a0caa0c5cca10316328a13ec2f704f910262c480dd08110af62b982bc84cf099c15e45758ae615d21cdc2670ae90ac61cd82b085330e6c14c44ff8ba213fa3efc5d11bdd1e5e2e88dec84a309443cb42959a2e0a523caccad0f2904ce0998a7289e3028427847db846629aa3b4c0dd0ed11d0608787408cc70e3c0a184290cc507d626181f4882310445394635872618d20aac15514d9003e0a5800e8d3f096c3b1897881c3039434f404381c2010a278c22b09e1179629185e4833316a43a081988fab09dc283474d84da183402884b501a1050615481408ab315ac2ac414182821d32202c4051d0d1f3e388864f0df11f3667e84d68f8337d46ff47bf838608fc25d47af8f6e2c8c3d747bb916a18323d6c5870b1607423d5ca7911b11c963ee85270fa905160a281ff065615ac39246a1861a1a821efc3df0941108e45a8422889b0a7c2264799847e070c2f3470189b21c023c2ce8b081f11ec1c1840e8e0f11ec1d8470183861dba0bec17f152e05f2129c2530f2915fe38087948a631a4c37c42e78d8e0b9a228c3ef08a113de2a9819e89e31b3427b44ab94d608ac0a387848197139467e40bd819602f4541416394de0c140b181870a610d4e1af8352891b28cc4c5870709551226701857e850f0e6c1434451891208ca1f6c42b04650f0661180ef18410ec61d08383073613c415883b1051d08ce1198a7686d704fc536423387da2ad41e040b1821a1142007c0b1001d07d621a848d06d608cc0fa4119827a0462185c037086e0d9c34e82be81af0cfc18580d6880f308407884068aaf155c0e8459783a204842cb442f8d1e1a9429540c783da031a069c33f01a507e6366821a819b033436c41f799e633d421781f903ee13420bdc1a502f516ae1608e7e88a31a942284131826216aa3c1cc7d14d629b4647812d0f051a3634687988f5302ac17147a79b5a1e3a025ca6b006e012a285c2b50a1515fe70c85210dfa1b1c2bf47a19a2a0a5204ac05301291e7665587948f37051c08e43d787ae328a3c7cdc30f311e0e17a83de87b7229c1ed4405880a3a22395c3df19a51c9e1ef84a8850f0a1c34dc3830cd313c41d84665895214da330cdc30f3237a232fcca1194606d40f5818a8caf37a47348dff0db50a266888288894b0f7c6698ce6880f03cc54142a185421292202c405080e07521edc31707b5192e28f87b289db0c3431581e3062e2c6c39c84ec82f708c40bd453b8a461caa29cc5390a75190e43483e48be3) (ReplayFast.packedGroup 6 0x15fc07f8783050229bc3f14407880e10c438c462b8ee620222ecc7730c5512f618b864b0bb10a26536811f09790a06684828105111b4e3fe86d28e37325c3ce429585020a5207fca6f198e03fc0e1871a80431c4c31e401d8042008c00e8a7709221c123c8cceb1a0119366d284c10f4d126624c84b08c8f328465186470c9a2a122dac5610b69011602281a703411e2609787d28d63078c01885690d611e06536804f14da046c22c82568cf3137c33c477994de1974231463180a21cc4318825687070e0c706433393ee28543284269886e09a2017ca6d034e0604017819e863b29cc24983330639099613287d48e47147439142358f2208d21e2ca7707220fbc1e2476d85da125a0ddc801037629ca3b5c28d090d0a060e18a6f198e0a023abc14b0ddd0f861f08a748ea713d4001850c8e8b29bc50085610a551cee124871104391cbe53b827107e60f0a278c5e109e11c6e66e84e50f11140615d802a80f701cc03d85008e33097c35643f7889e12441fb4715932a269c31e4707854e0562379c37906b21db2171c1a30216060a167c6cd05c50b2e16782cb01a11b6636c87f71c2d146653a856910d2287c40085190de51c1653b83910d5b29dc0ea842b0d591b0e248873a8cd3092c02781a08c8729dc214825e8c2319a43dc417d94d6042c0d1817c816f02dc535460b888e0fba2a7c051047e0342283c6a50dfe086a26bc25118fa082218ac31514e5091626b8a6e828b29cc45381448197091406542df848a0b7a246c8930a0d02e657080b8881303e42044369916a1b0a06ec0dd06d10ac63088642813b0ac45394071813a01c2026c2b500990eae4fd848c84fb0eac13e44eb900613aa286c60b1c15006600e801903690b9e3d28d90811b29dc73282e680d314345394027811a009c0344417882e09ba170c54f05c11c0e26f8de10a791bc60f684f489e7236412088cf14f207943788a7687d70dfc279425594f20fac55d82548dc7137440746cb8e2a0022362c36106b20fba361c4b501461db2356c271046505463d183170f3e0542305ce0d0dae182a322ca6f13fe1912274c4e914dd1266536824309311a9e1bf804f00b512561c784dd056612520d6c9ab03591a7e539836300ea0c7a343c16906f507f618b87730c9607f2334caf30f6913a62ad84e886d31e0412d872e833b14a44d58368807f067401f8256832b06542a2cabd032d11ae1b1876a864f017c04a832688af239c467846b14ed0e0e4378877150909be53c845703a9020e53b81d504de020a16fc0cb05110aae33482df0a8a0aac1c146678ae216e232dce170db1189e3618a6e896329b42a981d5022a1ab2038c07b00e111763ab8a76862b12c418a42df9cea39ac73d82df1d221c1a131c45d0fe2098a219ca6d027e10ca2f4ccd119da17a22b9c22b0ae513ce0e484f30092016a0bfc98d02fd032e3b08551192e1e746698293019629ba0bdc17b14d517de1b188108af3196c14b456786fe02d43a5455d914e15722afc7dd0e05038e071829489af0a7426b415b821a056a0bec17d14d515661c083790e5110be6c8842e85c3159c14b41f185c207c20dac1b514d5081e21a82068a8729bc4ff851689db08fc2f085e6846312dc118449588521a1a22ec63d0fe6098a22bc42b04f60faa19cc33f06710b4e12187ee832b09240ca428b876a1602127c24f05150b4613d82d305a110ce394819c884b28041e443f78cce1c620acc15909ba1082164c65d0e350aae1d28e8a847729e473b83a5092908c62878a84832b048c3138256826f04540d040938d4e1aa4588408f811e024c168407f81be01fa07fccc719a20b2453740e38f06150a06dcda50afa15e46dc8dbb0e8a36c43f282dd086602c667e8294813f027c3828a6e813f1dcc09b809f08b21eaa04fca751002036c39880b114ea29ac07f88cf14ee10dc04f803b131a1eac0718a6e829f0b743fd40e385da29dc47389cf08de053c2af823308da1ad41fb826d0bee04a4276409f8e6202c453a8a6f032a1cc401d80ff131a02c43d580db119e29d45358a77055629bc21a813708ae239c04f80a307b611440d2823101c608ec00386bb029d065608984eb0481053e3278a47143e0e9c47188e50d3e15ac2ac86e30d5503fe07f880114e9044e2c486c481ff04dc3d584590ee6036c4678a6f0e6202c43278a77072229d407f84eb0dfe158435a86b708da0f0c13683f709da149412040ff822629ba06dca6f0df629d2058c0b109b229bc37d8a74816302c44008a74816311746848a6f026e1d843d580db14ea1bec40f8bfd016229ac09b8a6f14ea1bec46785610caa053a058cd91026e112c5378a750df6233c53b83a51cca388426f84e519ba31f41048251198e33546758d010f4229ac096849f0f3a334436582890d7a002c2b782bd08b236946d8857719ce065427f84c11b3236b43c787df0b06148446c8e770b361dcc2b083911d2e0e9c4c680b1191e1e0c212842f1bd6381470c86fd0d8e39fc747847b07420a6433483831d1639ec73486d91c2a14fc6ef875301fa03fc23a8c11056d117609b8a6f08ba29ac53a88930bea141c1b282408b7f08ac3d480ab0ac61a3a22ec6fb14e9057600d815c88872ca422e4237857620520aec019003a0302093cdc709fd036e06d880114e9036e53581370ef229bc3d5845908ae)) (q (ReplayFast.packedGroup 6 0x1e4464b856506de04b463e87ff0e56131c1f38e21098237d400583f1004226340468021129502360ca8249027e29e40cf81a7034614345238e21025a10e40fb8da5198e0f7c05882bd0afa005c0b48d910ece023450f419599ba038c2728a1f0f56339c12080b103ca024c6d2857d032a0bb4178808d04e60d520cacda514ea287c272898d027e29e41f38e21025a13046fa86ff03e63694272898d1c4213043d2827306be12cc390838106f21f4c0ca851083e736443b3808d0922273c4f2871900b612d41c083790c5e00c4288877904d60434169822d0789071e53a82410f5506563a48030812704fc1bf84590d4e1e3424c83fd0d5502363c18de1076a023200bc2ed002d02367608783011a37843fc4017892213ea00ac017002a1a740fc402194d601443168249148e04fc3b988d914f2067c0d38a75034614340d481a5119e02d41d58e97191e30443c88c970aca0dbc0968c7d0ffe1cac26383e71c4213046fa83a708b6071c4ca87c50f7a1f0c3e38631032a0a246d284b919ba038c272870b143e1eac673857d048202c40f281110606008421a84370c7e22bc303835103e61562010c58d01260084018869110da0dca049c4e519ba04b437f80930f1a0e041bc85108b1b0ebc13986108a2329e466387450e4e37843e683b5101a1fe40468ec1092211441b08224884b1e3c26b40d180ae03421f3c58d07cd0fde539880108490f9e525878886ab36443b342f194ee0bc4177830307ee171422e422580be1c620b4c8d914f209240a08a47119e29dc05a813f033e069c0b482eb0f2505a64678a77086e0d7c1aa82a50a22020411288e700e6287c0b4842b07cd1e4e1778080849f128c1c0824e8b6b09cc248805e825304a43c9412b9b3204aa277c72b07bd10e608f84590cfd055633181550a8d04ae21c84ee825304ac09485b48f1b0cfc3204789902601821a3c98d068d05ae27f816a8eef1ff41e4439f8ae20e7a3bac273057d10962128a728ee31dfc66485e8883b366420e45b58dfe16d23b5c4d904311d862a386628e6b29bc32e862680c3226c03044ad9b3612b22bfc57f14e91cb6248876a8de30c2c39380e907ad1bae4d8877685a31164027837f05a11aae35586cf032a1aa235ec42d0961150663e824489ff323427f44ef8ff213bc229c5411b59010e1bf8042882b29bc53985611402147c28e816282b30acc229815882d731f415840978aa605ac138809707790916122879d0f2a1cd417a4219816a090c10c4083882a020a33fc6f114d919d6537875909c90356535843701a915fe45a81488aef14dc0da87268acb1e74304806688471c9c304830a838b108c53a41bd837a07143da455d85ea1c9a2a8c8b50ab9140667380b080cf019c3ce87950e6a1ffa27fc791192e1e5463e87fe882329cc39f8a0d088610421ccc565073111a6193836707e21dfc3d4418d88d20632014c791005113be6e4879689af37243ef44a99b9213fa250cdc70fbd127e35e857688731af46d942dd85ba15da20ec2dd1b65102626b8cd486df135c66b400b89ae002a128c25119a90d9e1288cd6864f094400540b7816e1282185c0b709510ac605b8cd2848b1d8424f411d8ec21542033c067093d0206366811c801b0034040402f805e29aa065c0cb048908de56d823684cf0a7c3c641bb902606ea09ec0e70811040e09e810284a7200c20e4023804629b207cc36f087102ce059850081bb03e406e410f8eea0ac204ac0fd021d01863b88674809719542bf8a6d14d605041b38037045604fc13386ff01c6233c53b84ab0302012c0d1810d0e5a29cc181806f04e60c2c193844f09de080433f852d00c20252071c4d704a6335c3758cdd0efe1e2407182bc84cf135c1298cd70dd6342413387a1198e17a23d5c8190ca50e661f8839889c3138468486eb19ae099c3d08cc70bd11ea63d0826687330e64133457f8f5215fc60880668f531ea46848c7d041209443758cd704ce1e8466385e88f53184c52386ff0d461f3a3c8c0670aa11e2660880668eff337427287908e87037c03b80c48dd7002c66b83f085c710dc17146b9849629e231bc80114e9040e08d81028c4f29bc2b08626853b0a7440e408d9cca160c290863701191516094877e832b29b41248123032913461b382a7069d05263c481488987130c1b083508913048c3a142ab81d20f04268847480fb29dc7328e690a6611ec1d082ab051d01ce039807d05de070437540a19b8e16043cb848880ff028411f807e849729b422c811f0d72092c02785448f4f29dc46347898f121f222aec771101109fe183855c8027004c006830304fd1e7e26a83a3090d1e361b388108d7329b40278459051119c653988010b25157e453855e8b630cbc194872889c309443b0855089630a9c26a84208047050c011801f0036112c258411d8bc204740e443258ce216c205ec29909c20a3a04dc31f064a026c05e410f821e1ae2040c5e101011e0e40082c88de3151412b45c9875e1ec22bdc75709d913160a1878d0852233c53b433d827e0cf21ccc5e90f41063622783990ca105de0c681770a25111e45785fc804318f401085c8887710ec2238a82891f1bc428643838706382a1f9ca7904f60fcc12a4439845a131421c848e8aef15dc2bd85411b61192e66385e883af075c0ef80d085eb1d8417a40ff8ec2) (q (ReplayFast.packedGroup 6 0x26c2608da509ca337463e8209064e0484684804b1b220e6c2be83b514f206a474b83a51c4239dc03383670efe1e840da8805198e3342025c1211a1231f41048cc704a21dfc3d08de114d6026c2608da5065e012c2be83b50686233c732813f03f229e40d48e97045605741d28e211cee29d46fa850d0b0214842cd83a1051e089423d8e8f07ba1bf431d81f7100a019c668434394d6048427186888083090c02041a989ba198a04dc09b11b105ee255869c81370cbc04d86fb14e9026e04d8a77119d026e04d8de10242342463e8209065e019c1b3877f0f4212bc2ac88cf1cca0d2471084c11b4a36442728cdd064e0e6c2be83b514f20e9420d8e971cee06d44028cc719a1019e63e8c1100cd026e539855914d608ac09f8037086e09cc255818102f606a4539837109a60d0c34e8075013614b22acc1210d1229aa29ec1210d1229aa25cce7714f229dc73283a5097112be0908a6b09c61a221bdc80d0ab102f67348e8f04760dec25782250179028e40285810256028a231ce9708c5116e2728cdd1b2233444028d990256160c39385370fda37a43f386fd05ca166c1d0828f044a11ec74783dd1cca233a21ecc110ffd0ca6734832883e7162c36941b59b4a37d40da41af84861e02063c4e519ba334440282d31bd237fc21a82ad0b360e84147822508f63a3c1ee80bb018e382c29e81af03e5104e27a800305fb382c36b82fd08790ca6229853308b506d66cc81f71b5a104c6f484c10f1d06c6112828e835f328465181b1036a06bc19443b187ba3a3c23d85830db6148473482c11cf60ec205bc0b70eb10cde19b82448abf3a5c23d45598982049a197c1210c0629aa194c329065e2a0a1caca7304e60dc41ca43319bc229cc36d865b1c16383436b853d066215dc21740a38a4213ea041ca77086e020a021c0a3008502665398a7704e2026209bc553026e07522a6c427078d135e6fa84128943166c26b43378c121c6a014c0670c1200a2191ca7300ee0cdc19144638b4e128221cce69058210e429983a108c513ee31d84fa8a97089414c45258b4e110c1d28e748a2339a421c45019b4a13042be43a99b220ea2209c4151bfe148420984fb8b361bf426bc3a107ba0a3c747845a8997148437e84b98b360f74250c3a11d1e118e14c845b88f608920f7ce1503dd0b0616085a288a70b0474044438d8e168a21cc6c71d0110d67028e1a882b380c2c744139c06386a193c3270add002e005856e87e30c9c1f843e380160fc21d0cec10b6d0dee760854c844b3b042a54171844a29ca04bc171012d066e1f1819a868f2bcc20a41f9827e07e2190c5b514e5093e265824e85a310a41a340ad853e0b42006c0ad00190a4e1588292816f0ac405b413d8f1604f2158c24505610bc6539805f00e619ca0beca6b053e05f2037c2ef00dd0afe1c7844b05e10a1e747847b1cd20e8411d828680f301e409d409981320c8206fc0a314e6037c03b86e700ba1a5a090c65d148e048453a837a805300a43ce417d806e10dc0be817b057d0ff621b8774878b2c943e542d39b220b4a1d4cd990c9a37a215fca7306e209cc15f839585b20b5403b831c8337066c18d81230492192208cc1bf072a04621bdc6a30f5609021a9c29f06a50dce66e84e50a01048637f80dd004204821aac0e907821c121a8ca0110150cee39781d485e3109c383414f9b223694260814e85c716f422e42d39b321932163c4a108a6135a14acc230b8230820aac8a702aa04c2144c61307510106020819e83ef369440681f6802f136400b42178c261f3a101cd9b1b5a1a320fcc22b006e0b8a04accf5012a33ca0fbc4c10ff107ce3938194825f04bc3db41c786ce192c14a41958a6e10ba092ccc7058d048609281210df105a61c8876c82b31ff435041558abe1ccc26740178722005a094ca01100220d2088ca7911b1038e1ef8674815f226c22340a1992e1592049c493077900be27280b080431b8401084dd0dca1ba43168c8f18221e4464b856506de00bc3bf8cdd14d604b453a80af0df6378450f84e50042233c53b88d914f20e9410b8e651d2e0f9c7108ec1098237d412480510f5608540cf81a3034e143463e80e30ffe1cac67380b1048214940498cc71b4a1c9c2be87cd076a2034050402f94d629d405786fb14e61c4c3858021148e1dcc46c8a790dfe085c4678a77075618b41248051023e1a4c33f873108b60d1c4c288e70d46071c10a8203099204440cf802f034a1dec1bd810d08c6113c4fb83c704660e1430383af0f5d02be26c80208133026411940218dca29d401080ae81a329cc45383af088619ba057ca73114e158437f8a011002238c47284cf025102361bf808b015e0342010c02114ee233a010c6e911ce0144316802114d6323c6088791192e15941b7812d18fa1ffc39584c7028610a41248a75143e0f9c710812d098237d452380b502b23694046844b074a05540cf833b00da1c1c17781a719ba038c6c8850d09ca339c2be8cc701621c9c3b387cd024e36642c08dad0f1e135c7018e190dfa0b9446c8e770b36233c73b8a750a1a0e946fa8e650d8e39fc747816909221c140e6807a82d33b043c184131bc2195c11d408d94f22362010c8e7004214940e3402194d601443168249148e04fc3b988d914f2067c0d38a75034614340d481a5119e02d474b8c8f1822) (ReplayFast.packedGroup 6 0x29d44678a7703e229b426c80b50bce091c11c8c11143e19541a585f30d5e18dc46c8a79074a125473b8e6511ce34247108df502d6124417682350e3d05ae66e8bfd023a13941938d91073615041b387710f420b746468a6d1d2e137c45385611bbe1d041da8475031605ac4028d99025618ec37e83b11bfe37a43f08c7d0cc904a639c8128846b0c4c362823283e304fc3b54005878211d400281368173051c05c41b997fa15040b5872b01df308c61080e90b760f5a01ec03d119e29dc53584950a7100f601e8a7481a70f5c332403d94e6233c53b803d002e29e446c403d94d629bc1ab8a6d007a13641a5838b016a179c11c8a7305da02bc3b9837f0caa14e44678a7709220e44243849d094618d450f85f30d5e0eac4f281f10d9a079c03d82410a3a06e42c5853b046a0c9444581e300a222c445b861d131a261438c863d01de034c36741f194de0d5c536803d09b20d2c05a85e7047229cc1768c110a72233c53b84910722121c2518df511b237846848d91023a15041b383f107361dc43d082dd076a139466e8e9706ee331c66888051b3204ac0f881a30a6d07c65398e771bc21fb46f4834f1bfe1d6c53b83a51cca388438f86fd0d8a0ec43ed83091c1506e605a837f14ee0e4426c82ed09221c7c26183590d8a115454184310e3206e40f8438b807a13641ab8a6d069629bc53988cf14ee185c30a80b506ef239c12081e70d9219ac24485ac86af29ac01e813f0ed503b626c82430bce29aa01eca7514de00f453686130dfe1f3c2c48585048100f6537803d14de186c37a87ab048100f64678a6b14e604fc35186ff016a0dfc027824300b60ecc3e7803d14f2236201ec04f14ee124422c801d072200f407643538a7e1b621a7c7c108690d266fa84148687229c46888d303a21d8c3914145828a29ca19ac3c101050cc617b82f902a61daa0a4c4b506fe0522197c3a909ad030673280c114ed0b0604a833085670de4160419786060d4a08ac2b309ba0eda076c6ad0aa60454121819681d73a1c7448401080a100c07580ec865b02d4206431d86fe0d4a18cc5211bea13ea180c25107e10bf653c88d8858b39dc7328a771bd637fc21a86fd07ba3a3c207823b1cd21b6c381865a858702d41bf83b685830d641ab4295882a132c04d86790c7509e61898301100d09d61bb834e84c3110c1044221817607bc104c3dd050d03b60768a82834732345368a6b18fa0bd463e81a283f31e1c45a836503e609020a2c30d028906a61e0829c817b29dc73283a50179069e26c87f483472ff40d1872681e3308c610817f01e203cc31d86fd0099068e33b830b0de2041423a417f87820a54247417d9c16383419683350875057e08280fb14ea287c1c3856902be2c6c1c5415d86f21112090c2c10f09040e7328a7714f239dc1d280a281ef29e418c40df94f22362063cde1013637a4260878e8183160c36d85210871028e6f081b4813737d420a8dff086a132a04cca1f0145013653c8e7707f21282025c04b14ee233a025c8d90242012c11e8a6b045604fc110832f0caa026453c809b009a29d42f0863514e6287c50080a3900227b204dc32f14ea026c53986fa813729d419786fb0982012c5358121027e331c63e820904a20cbc04c88cf1cca37d46d28a79074a39dc3718e970dde134c2648d091bc2028c36b8067073217a42be87a1076a160404d807706c608ac09f803704e60604296831d01ee1ca204dc14f0c760ab42cd83a1051e089423d8e8f07ba026c37e40a394ea239c53c812114d604fc115815d08561954467804b023e08f411081c10dde07840e98a1f04b204ec06086ad04f206340f28080813738841a2834101bd0266090804b047a29ac271826080972364197804b0df629d203cc2430d4d012e0258a77119d012e53a832f143e031c32a8a730136204c2de88e7116a1a14467804b14d61e1c115813f0a7a13242698345068202640ae817d014629e422c81ed0346042c1fa8079030205fc13a857100721ed433683168147037c0ea409b83f2012c5358a73018e02ac02681a71b2229d46fa88cf0352239c033809b0ada11aa04dcde1024234242728cdd18fa0824193839b14e629e404d877f0f420b741da813f04560574732832f143e125474b83a5009a388473b86550b7a0b0c181810300c6331c17e8cd101450b0e2358a7283f329dc46741a9865e031c53a88cf1cca37d453c804b14d6048424a8e97074a02ac02681a71b2238846f084591cee08ac09f8d09058a239c63e815d00ce08241b384690efe1e8416e83b500f214342c085210b360e84147822508f63a3c1ee86fd0c7604ac4028cc719a101e603c8a78834f29cc1b18655006e0a7c53a88cf143e29dc21b827307fa239c16184db0da20b8a063c12114d6138c344404b91b20cbc02586fb14e9012e0258a77119d01060d38040813708246638250809729e4025812114d604fc115815d14ea07e41978a730136019c6fa83a51bc231f473b8d09035214f474b84c909a6331c2608da5041211a42be83b506ce1dfc3d0814f082a29144678e650f0e334440282d31bd237fc21a82ad0b360e84147822508f63a3c1ee80bb0dae123c063852f191e10f20fcca4514e6204c1b18a1f0caa16f447388cf14d610dc1398171068a14f2025c04b14ee233a025c32f0686233c7328de114d6))))) (q (q (q (ReplayFast.packedGroup 6 0x31f4033836707e20e6c2be80ef01a613046d28d091b222ff408e8a75007a028c3b7806706ce0fc41cd857d18fa137474b84d3099202d4608816911b229e41d28e77119e399459d8e21025a0cf466382270bd233443d08767024e013401e86fa809b37840a784d7069237a429082d301c607ec6118c2102fe03cc02686fd1bea18ea077cc8d05ea06e426387a10ece049c37d8de1029e135c1a48de90a420b4c2cd83a1051e089423d8e8f07ba1bf46fa863b02fe13d433b82de814729ac06984c11b4a34246c88cdd023a1394193839b0afa00f453a86fb1bc20ed40548c1102d2236453c83a51cee233c7328b3b1c4231f403383670efe1e840a783490a4203bc7108d091b2204fc10c8cc709ba334474b8805014503be64682f5037220141698de9069e135c37e8e9707ba02f4663835303460652069ca6b02d2239c01e88d9015229d40698115191a29e424a8e9718220e9473b88cf1cca2cec7108d091b222ff408e8c7d00ce0d9c1f8839b05ea06e426387a105ba331c077803d14ea1bea077cde1076a37d409b8089811203bc07141379b222ff46cc812b0692135c2908de90b361f841d0828f044a11ec74783dd0dfa18ec7058e0d0dae05fc43c83d70539045611f80b514f2116409f804f00f2047c1f98045026d034e53580a9007a29d41bf80b50df629cc08a8e971a12364466e8bfd023a1394193839b1bc2195450f8313182205a446c8a79074a39dc4678e651676388463e806706ce1dfc3d082dd076a37d4069803d14ea1bec6f08d091b2233745fe811d09ca0c9c1cd806706ce1dfc3d082dd076a31f41bf80b514e6045474b8a1f0caa30440b488d914f20e9473b8b3b1c42116409f812d0ace090c0278079067e1aac66386b50d76001409d81fb0ea6116a069cc8d05ea06e44028d9902560d2426b85211bd2166c3f083a1051e089423d8e8f07ba1bf431d86d702fe034a054ca6b14da093c53a8169007a236453c83a51cee233c7328b3b1a12364408e8c8f066e0d9c1f8839b03363694260857d1c4204b466385e919a21e843b3812701523a5c18d803d0df50c6e6f0814f09ae37a416980e318fa0bd2127ca6b1a1204745368c8f066e0d9c3bf87a1033600f453a86fb1bc2053c6c883f107363694260857d076a05a446c8a79074a39dc4678e651676388412784dd198e3a5c6688805065d066e53680b500f2159c19f804f14ea00f40b488d914f2116446788e7143e1bec5398a6b14da04fc020833d033605bc215868682c704742a083670efe1e840a784c11b4a364466e84e5064e0e6c2be83b5191a3a5c04d8c7d1bd20bd40b182d2818f37846cc812b018d09fe3f681a30a6d08b6647822c849f04fc10c422d98fa0bd205eca791cee0e942cd80bc840f18d4040416994ee233a09ac12d0269031e6d680c682c706e440241298ac20c34094403d807a276a05bc361045a081a044c5af18fa02da01eca6b007a29bc04487e281ef12d42a7403d822229bc044803d14ea03b45398a7507ce29b4225824f05da09fc0a18a750d4602d412187ab0e121bcc11687290636014406e8240807b136407b80fd14de0224184803d119e29dc1c884a70dfe1db45398561114e044c31b8a0102c503de184803d09b229bc0448a75094e03dc467816914ed03de3b986ff14e60c3c2b0815511c900f618484d914de02245368a7501da29cc01e88cf14ee0e443b684a3093a37d460884911cca36942608d9117fa0474647833706ce0fc43bf85750afa37841da84e519ba0f9c710812d02d604fc121804106e6339c25d8cc7029e08b41a4852101ee126c21187cd05a6092c46c430994f22362125ca77074a3a5c73b859b058a10bc63e82a081ef29dc074840681db044c2758240811329ac38084d914de19540448a7901da172c1a58a6a81db29bc01e84d901da022453a865514f22874189831714d629e42f58755069619ac3b986eb01ed0226537865501da13640448a750d5e0d2c53540898612092c01e8a6f01da233c53a808914d50c4e2b486b70d9d022605a8a1f0746195426c89ab029a0d2c2f38089043617cc3b98247045a0c5c2a8826d0a4e0c3c17684910de60fbc119858d12a50c3e53988a707ed0c2653b88ce84ff122c24e879e84970e2453780ed14d613641a5865511b2092c3578a74849703b401e8773119e29dc1d283911b2229bc6848a6b0496323463e82f509b20d2c60881b9100a36646d2811d0a820d9c3bf87a10ece0b4c16380b50bce091c11c8e6513563a5c2608cdd09ca0c9c1cd857d024e195473b827f05da124424b86bf14ea37d429784f50be6202431d85510e42388436286fd04660ec4189867a84ff1dcc5398561114e18dc5008a750a5e0c3a125ca6b027e1daa11aca7911b103b653680b501d9066637f86a3042d05ae536811d191e0cdc6638cd0826b331c1ef4041827e010204ec73f141a174c2ea827f03c500f6535823514de00f40b5822f14ea236453c865d140218dc08986ff114e158405a8017013a1ccc125861306fe1cd40b1880b068e04c40cc85a90dd2133c1d981348497092c53c413582ca04d211aca6b0e0205aa0f8ca77068505ae01e8a6f02d6044c53a84eb048105ae5358a6f0caa00f4453856114ea287c47184d903e229b41a586af0be605ac1b2824103fe162c29d830d0252078a0b5ca6f007a) (ReplayFast.packedGroup 6 0x29dc086813b0856055c0ea85c504e2011c2e883bc809329b40e081bf0a8e1312011c8cf1cca29dc6f080051a1229bc53a8a1f007a158c3b9802b1c42008c189852f0daa012406f8057119e29dc2148a6f000a29d40158e211cca37842608da51a12364466e811d09ca0c9c1cd857d076a29cc01e8563004601242a083670ee21e840a783490a4232341c7825f1822028c663880505a637a41a786fd11b229bc0028a75005638847328a771a1239dc1ee80bd1bea03ca02bcc1102c639dc46c4049943e0c4c4d58773075602d412185dd008a1abc35a870f0e2e18b4367850904da1f6425b86f7031220ec118404593561dcc0d6862b00a218a431684b506721902011ca6f000a29d40158e21119e39946f084c11b4a34246c88cdd023a1394193839b0afa0ed45368c8f066e331c1b3877119a21e84402814f05a60d246f4834f055a1bf4022823500462362022ce9709722362011ca75004629b4020850d119e29dc0028de11a120474647833706ce1dc43d0814f14de331c668880505a637a41a7802b1c421bf42608da51b2233742728327073615f41da83491cca0ab473b83dd017a1b6c6fa8dfe8057204c3648a450482162c030402983d6156c19d400594d6001453a8a6f01da00f4014800514de070c53a86fa805329d453780050df600a401e85ff15921214300402994de00a453a80450efa1b24472824111c61eb430a85e4805300a453a8a6f000a00f437d8ac90bfe1214300402991b2001453a803d14de0114453877d0ac61ff42b0804914f229bc01e8a75000a1bec3be80290ac6015c38e80b5005501262eb86c90ac228045228a1f0a0a09040f9883f0d9d00ae248839103962b2445385ff0c6a02dc17682b3005609e41f58229046501160228049007a17fc56484850c01015e2b088a7141a170c2ed8158809329bc002804514da29d43648241091a17d2022ca6f000a1bec53a40298d9207c2002c03d00b2084c5358de11a12364408e80050a820d9c1f8839b007a331c2f487a105ba0ed466880591592138c1278a6f14ea233c53b805711b229e41d28e771cca323474b80291c4231f417a8df51822022409b4029807a01641078029119e29dc46c8a79038229cc10383410092075a014c059007a2b24271824f14de29d44678a7700ae236453c83a51cee39946848d91023a00142a0836707e20e6c6468e971bc21dc43d08c1105ba034c1da8e211bea31f417a81b9100a331c09b400591b229ac02c803d119e29dc0028a73041629e408f84590cd206940278205008a083c26484d300f2159c3bd855303ba09c42d8827b01220a6a002ca6b00b200f456484e30416083c1028d09049e3a5c6f08a6f0ac636445fe811d14ea0bf44678a1f08b229dc73283a5182201e42b3804f01a60cfc3558e21011a1aec35a83b5027600143a9802906ce1dc43d0808f0256201463e82b0811f23641a48e770631023666e811d09ca0c9c1cd82dd0f421dfc63e824506cd01964678a771cca02ba02bca6b11b2016401e8a75143e158c46784c909a601941bf8a6d009e082c107820514e629e40208459035e067c31a81a50e9601e4046877b00ae12640e4808f0b6209ec14d81e5097e063404b40af94f239dc1d284d680cb29dc467405980ca01645238a6f0c261bfc3e786a280cb01645378a750335016601e805903960734539806500b229d453780af0079006e36b875309ea006c28f80ee805729dc1c88491039a0a7414686cd009200ac30c80ef94ee1c64215898d0b9208ca057ca7305da17fc36481cb039a13ca02cca6b007a016453981c10582236453c837f016a081c02481d680cb022c161405981de00f42b18a6f049e0b0402c8a75143e0c4c5398a6b01a60b0c4678e651bea37846848d9119ba2ff408e84e5064e0e6c66382510efe1e8416e83b51c42304474b83a502de0ad405a813f0486013c2b386a7011a087402b806300ca02ba0b7cc8d0a8233444028d99025609fc1a48de90a420d3c6ff86fd0182110c63e86d702fe0e841eb828505320d4c19440ef94f22362069ca6f0d921cdc06940af88b20684022816f0ea1016653580ef14da04fc12180b506fe00f417980af06fa0164045878114f22362179ca6d119e29d41798de11a12364408e8c8f066e0d9c1f8839b0ee21e8416e83b514de139466e8e65025a093c74b8cc705be334439388050a6e366409587ed069237a4290834f0dfa12e446c42f394de388452288130d9209042c5868a85bf31f417a42c194ee233a14ec2f30c65093e4678a7711b229e424a8a6a82d304b42ae40f397fa37fc079403d94ea29bc01e87e3007a29bc32e86ff148e29b40b44227870a0ffc136805107a506a632e8a4714e628042b081130f0620041f282410d4621142f6419b94da197437f8a4702d31a8c47288e30f56074412d812981ba008437c40f19bea03c453a40c797fa091417a872b19ce37d420a8a75018e132c3e6863b02fe133208ac801148e0b22079c6db02fe1d4c24d82c0807b00f453740ef91b21ae201ec03d14ea03bc522878881df29d401e86c90b160902069ca450f11028e2a080a28153304400c81a881132ff404440a3998e3342026c12903c500f653580a301a61dcc2608da502d200f446c8a79074a39dc4678e65167602a47108d091b222ff408e8a750a5e30443b784dd1d2e)) (q (ReplayFast.packedGroup 6 0x287c11a8483090a1ad40e581cd1592151c0a687610dbe29b42ef80b50d9e1a3c2b586a504821d140f2819d14e6199c146401b94d629d400d800514de00f4011807d003a017c1dc898d114e1dcc2b1847109060c3c33883bf0a5e043453686270d4a0cb200ec005004600f456481cd039629d404b807d05da007474b8d911b4a342453781c3023a331c128877f0f421d9c00d80ff05a636641638c7d00be1dcc022805b0a5e236453c83a514ea137c00284c11b4a34246c8811d007a008c6638301073615f453781c304a21dfc3d08767024e160c7328e210a4239dc2cd84e519ba2b240478537085e37d4162405b914e0132022ca4503f100761cb80608037008c53982ed000a13046d28d091b22047401e8cc706020e6c2be8a6f038609443bf87a10ece049c6f0814f069201f402f8e650ee6025c53a84e519ba072c0e68ac90ac6120c00d8e210a42018474b801d0a5e02d407f86d51822011416981a31bd2236429b834f1cee10bc37e808c803b001401e8023159207340e58a75012e01f453982ed0906018474b84c11b4a34246c8811d198e0c041cd857d14de070c128877f0f421d9c0938de1029e0d2402f8e650036388429083170ee6139466e8a6d191e05ac096813f100a0b4c6f4834f0dfa02d4121809d1342183413684b500a2016c16f86830e4e14dc21783531cd2114c29981211cf639d400e84f6813b008c0028d0914de00f40e1811d198e09443bf87a11bc2053c1a786fd1d2e13046d28d9106020e6c2be8767024e0d24732852109ca33745648a791cee0e941ee859b1d1e103c11d8e6906a610bc29b8c7d011d02362cd83530411018618b8773085205342a384210dbe1cc430688090139006e01e8023090600142608da51a1236445fe811d198e0c041cd857d14de070c128877f0f421d9c0938a731bc2053c1a48097092201f418b805f1cca1dcc53a84e519ba072c0e68ac91136204c52287bb1822018453c8e7718fa03fc1d2801b05a637a43f382ad0b36023474b809114da323c047812d008214dc217853f01760f74747840f047639a40f782cd184603a42ca80ee811b10a40a685470ec2108453687310aa101f601e856314de008c0e18a7500fa1adc3a286a501190276536876114f101f604b805f14ea03ec27a810508ea027474b8005098236946848d9117fa047401e8023198e0c041cd857d14de070c128877f0f421d9c0938de1029e0d2453a85690d6e156c73284e519ba158c50f83130d5229b4647816b025a20141698de9069e0ab4608808d09361a9439384e90a2a14dc4e58165085e14fc05d807d008e238a03ece2106a639a4229852500fa0b6c63e82cc813b00f40118a6f14ea070c0e581cd1592158c50f83130a8e29b4262405f94ea00f45378563131229ac02f873f07720e74506856101f6041435b809d0a2d017e002803d004629bc53a805f012d023605a8a1f0119017e208849103862b242b18479090a120c50f805f01460c4c1b5405f875626242088773062e07f42c68611115e2bcc451805f12061c8418f85ef08ca183410080030a5e10ac2a18a6d08161c543a740a3943e026c2f986a5049202d4195409b8ab61aca04bca77119d0236189808c811f29b46478168811b1034536405994ee39941d282868047236453a8a6f0df600142608da51a1236445fe811d198e0c041cd857d04a229d401184e314de13744678e6514ee3a5c26984c91bc20ed46088059012238845358c7d048a17a466887a1029e0d2405785211bd20b4c04480f103f50166684802309c629d400284dd198e13046d28d91023a0c041cd857d1bc20ed453788cf04a23a5c5368c8f066e17a466887a114d631f409682f501c6040c710802a808f1eb43c4402394de008c53a86fa804729ac06f88d9023a331c1288de11a120014011814f0f4215042f440239cee233c53b83a51cca011c6f08005098236946848d91023a331c180839b0afa0ed453a8a6f011e29cc4678a77016e00140238a750ee614bc4d5803d0046331c0e081bf016a29bc0a685470ec210a41c783d50b220a0c64685410842097c3528cd102fa015c2ec867700b229dc6f084c11b4a34246c8811d06020e6c2be83b50692399473b8e210a4237d463e863b05ea0232047ce9718fa0914668809717fa001463e824519a23a5c6f084c11b4a364408e8301073615f41da8349074a04b4047875b148a1e242c38240811f3884265809b1bd2304416980e3011e07ea04bcc8d05ea0244710809b1bd20b4c608808881231d6c52287890b0e0902047c17f1bea18ea046c6fd01c60f7416980cd017901663ad8a450f12161c120405794ee0e3c0df81c10a8e158c2ad802901661784181826b0ebe16e2024c5290481011e0238a7911b1011e0118a6d008200f4537800514ea331c08e8c8f066e33446f08d0904a217a43d0814f098236946c88301073615f41da8a7300923a5c05a813f07aa2b1c2ee812d0382158c0e981df0056388402380591cee015c07e8645091e0f3c6fa863b0dfa03046ff8de905a608b4071405994de001453a802b1c4200f401181d314da0104663811d191e0cdc6f08d0904a217a43d0814f098236946c88301073615f41da834900923a5c4678a771cca0e9409d84cb0a1a37d431d405793421dcc18b874c808f29b40f5855b09d21adc22789ff0a2a) (q (ReplayFast.packedGroup 6 0x2d46f08a731a1229d473b856d063a239c5358c7d086e0104096825f05ea331c286872b003604d42f48399005e140400e81f7069214842cd83a1051e089423d8e8f07ba1bf46fa863a804729bc0158a748027342408e804d0a820d9c3b887a1119e29bc2348a750046139466e8a7914ee0e947328de114e639dc00280291c422394012801314ea287c53988cf14de19540028029016a239c01e8a6a8027369428083b5007e1bdc47380b506be1374153842705fe05742a6801305d605842108a6b016e1644305403f9d2e331c668880503ee135c6f482030a6e30440d1403d801e00f2012ce211cca02d46f08a731a1215b4012831d0a020ed4092803e809b29d450f88cf14de195401184e519ba00145398a7704e629e41d28e65016a0d7c6f08d091cee2ff408e82bf1d2e00a471088e711ca29ac63e8437025a05041228cc706ce11a43b88cd10f42201424f83b5007a36940fb84d71bd2080c29b8727007e16f422e830302e20f0460881fa807f3a5c4d58819070e10fc27e876905ce06d201eca77086e09cc14f837f0da20b8c0cb402994de00ac53a4023816a233c53b800514f229b41218a73005200f422c8635009e02b403c831d05de008a01ec0291c4234244678a771cca29bc0028a7914ea29b415f88e71bc20474647833706ce1dc43d08469198e3344402849f076a3a5c1d28e7703ee0d24290859b07420a3c112847b1d1e0f7437e8a6b14da00145398a77086e010412f850d1bea18ea014ca6f14ea00aa011c153004500962b6881305fd006e684801a804729b412b806d0236075434e87ea803b36941bd401b826a19d2002c03d0036084c00e803d03862364011801d14ea29bc00d86ff000a00f42b180250ee60eac5238029021e184c4d586cb04820a2410886a30aaa20642bc89850df2063c0c3833f0e1a27dc11340298036008c537803d0ac600a46f08a01101500a608e8a6d191e0cdc1b383f10036008c0128a6b025a29e408080fd14ea233c53b86d51cca001474b8e7707ce388404a84c11b4a36440208cc7091e33442f485750afa0ed463e82f507be02c40a78349099637d431d4025803629bc0128a4703310096536801d14f229ac4678a770cc60ae401e844b023e08f433f80250bc1008e46c801d007a070c0028773003a29d4537801b0dfe00f42b18a470052008c08789ab016a0134535801b007a084c0148a6f003600f40118a4714ea06a453c88cf14ee0e3c3218613000a26ac16880b5007e0072026c241051216142aa88190af20544170833f04da03dc315403f94ee0e3c4d586ff041a06fc0e085470506108402b862a8053006c3b98a7514de1bfc01e8563114e1584089824111ca1a8c0aa82530099008e5358a6d025a008c74b8de117fa0474647833706ce0fc453a801b000a0f9c7108a6f119e29dc5238a79003a00f46c884e503a604ec6088c7d05560a4c15884c70aea036c05883b5029e01946f482d3198e032a011ca6b14f229b42258a6f14ea006c4678a77071e00f42b1801d0dfe08f408f800503521dcc21481430c8619fc01f805100520c5c136895c803b29d4537801d003629cc076401d804600f45648a6f00361f8c5358005004600f407f82d311b2017c0028a6f003a29b400d802306120e944678e6514ea0f9c71084c11b2213945fe811d19ba0c9c647833706ce1dc42ba803d038e0b746d28767024e03b46f0814f0692148473b859b182204b474b8de9069e1bf41ee8e8f081e08ec7348df51bfe1b6c0bf8cc70495017e4678a76803b1dcc00e89ab000a29bc01e8563003629d401184d5003a287c189881b1012017c15d82b90519017e05a8282803b29b4011803d003a017c088401d8f4e00f40118a6d14f2007402fc47f039a072c3b08a6a803b006c01e802305da29bc53b89890ee611fc37f8563042207340e586450136151c00e4023803629bc01187e280b7291c10b4023803600f4109801b0d4600142608da51b2229bc272811d19ba0c9c5368c8f066e0d9c3b885750afa31f417a8a6b025a1cac1b98767024e29d400d83e71c42287c08a8de1029e008c74b88cf14ee399446c8c1114f239dc1d280c68047006c01e8a6d14de29d43d58563148e1bfc120896d025100761d684bc803729ac46c803d14de00140118a750036007474b81c3143e08d42b1864508e21ad40f684c11b4a34246c88bfd023a331c180839b0afa09443bf87a10ece049c2728cdd1592016c04889ab0bbe178c05a86cf1c4231f407f8c11049215ac6cc82d3058e017c2b0874511c611842ee81ff04820614030405b807a29bc002802314ea006c00e8e970ac6070c3228a77143e08d41d28e650d6a13046d28d091b2204746638301073615f4128877f0f421d9c09384e519ba2b24536816b027e20146cc82d3058e016c6c880051b4a3424537803d0046070c5fe811d198e09443bf87a10ece29d40b5880505a636641638a6d025a323c73b801b003a3a5c2b1864514ee08d41d28e6508e207b407e84c106020e6c2be812709ca33745648045182229cc6f0804106920d546f4848f069e31f415682cd056e166c110405b9c4231f40478537085e37ac02d85610e8a2804352816d016a1a3a030c5290a25017e53b83a51cca29cc6f083551bd20c2c0ca805b9cee37841a4834f06a6148437e8260803b158c0e1864514ee) (ReplayFast.packedGroup 6 0x22446c40998ee629b44d581730359025e523865d0d461d1a02dc28b00b5025632a86b503da02ac0258a6d0d5e287c12486cf06fe035a049c4b5116a1342044ce7714f229dc73283a5011101de53a82ed0ee61c844f2807681130f7423140838106111c1fb4085902615fa02fc3030bed013653c8e77074a0132027c7f9011101162128045009e017a03bc7490321007e01b837114ee02141fe801f00ee0e5407a80c4810b29dc13983fd05b2042c0c181b3010a024c16a408f80ea029406480c48107020c539408d89ce15ca044c0450cc20d3c02f407d8e7601f2041c8930eed01f60e7821a80833694406804080f30dbc1f1405780ae0dba039c4ef0ce901b6387831480cb02e423e40618d82143a027c63b069e137c0274013867e004a020c4c10081016e290805a801f02d400784ec80bf148437e804c800b001446c404d87ba110c02680530361016e31d859b0dfa01341ee80530a95013e6f08660808f011c0278298808b37d4022405994de19741a8405789fe1e4405040539d1e157a027ce970d35013674b83a0808f3a5c2a4404589521052020c1270b0100fe39584c6807b1e3c6f5403b91b229e201ac08301dd00be2098a7680531c441a54025948200a200ac4c9016d00460df879a801f004400a400d87321402002c035001a003c176802f000a02d425983790702009453787f505520a9453c8a6b01f2233c53b849104e60e443968233093a0f2c1e8822908661f8c2f3403594d6003453c8a75001e1b0c4678a7705da0114002835f07220c840418091008229b2017c4d9001900a64d484f8804b072c0e6869d034d008e37f86a3042d003e00684d9001d00860c58726801f29d40068a730c6e29bc5008561001e121401280b5039600140e6869d069a0c142c986df0caa011430084830a3229ac01a8005001a29cc012800f090629ac5378637090a02d40e581cd0d3a0d342c98021013e00bc74b84df008a37d43008ddf023a331c128877f1a121e8407f81f70c760c0415e8501076a160471086fd05ca1b7c28c8cdd09ca26ac0118028806b29b420681410d4a0eec0c385990ae204cc2a283c50fa100be0a686bc804729cc31b8a6f1402158418285930906121432a8005081a050435283bb030e16642b881330a4e1f2a007ca73001a02d40228005006a003c23b84b306fe00ba007c02f135629cc0068025016a29bc32a8045143e008450086370ac229e4002837f053e113401186010be2112419882f905ee1204237859314d6179c007834b0d9a08e412383110bc6141c0f48109061a033c281813111a2048c2cb403594e600945368219027e29aa017c00d14e600bc0028a79074629ac0a6842d096200ea017ce97023a331c1288a6f00421dfc1808a73004a34243d082bd008a37d405a8e2109be33742728ddf0a020ed42c08a6b0bce090c2a08cd1100a07dc31d86fd05ca00a653984df1bbe39dc0148da5040614dc60881a2805337a46ff86db0b56169c208805914f100965378655143e280431b85610dfe291c40584eb0a560904351813d0c361be4186869107c10086539800d14ea070c11f80b50042179c535402194de280432a856109d61bfc52382410a561a8c30d853080270c1c2678556801b29bc00680130dfe016c351400d94da29d4009800d09c61bfc32e86a311c61eac12d80250df2008406e400d80261a8c009800d0dfe016a006ca6b14ea004c523800d14e6006a012c7ab048100360028a6d0282004c4678a7704e610dc37f865d14f20104012801500520464040830300e6003421582010786239a014c00506be00946fa8bfd023a29b4647833706ce29d400988cf14f2331c2f483f1025a334463e82f507be00bc15e844d0a0236947108a77057e3a5c12e80b5028209cc21b8c11074a39945238e7719ba139437d801d011e378425987cd076a07dc1c08349052a148410180f10541009653a83e70027004c59d4023853e0d6c13a401d94ee15b417783030dee1714227845c8027004c537401b9402195404c401394ea1bec47388e511c629ac00d89ab0026233c53b8a7314ea29e40028773008e00740118025054a0aa404081e70051009653c8a73119e29bc0098a6b00463a5c6f08bfd18fa091408e83671a12001466383990bd21e8453b801d0a020ed453a852f1b4a388460888e511c610dc11f83a51cca0d7c73b8df5007a37845fe8c7d048a04741b38a7314f200145358cc7073217a43d08501076a36946088a77074a29bc7328a751cee185439e8387004a07dc1a484d70a4237a42cd820307420a3c112847b1d1e0f7437e863b091e00d405483fd191a0ba4312826c807b25e43d2876904da090439e838700a2079c2aa802503ee0d2426b85211bd2166c10183a1051e089423d8e8f07ba1bf431d848f006a02a41fe8c8d00a6047c09f8141023203540d0808106060f1c1e684568053090427e87a50ed100965fe8c7d048a00145358cc719a229bc53b8089143e07ec2de80e90669008e0028a77086e09cc05a835f09ba0a9c126815d029a02dc2c883ef08421f6c249843a803b02d431a800f0f260c7200dc013119e29bc53b8a7314ea29e40028a1f0caa006c2de88e714d629b45398a7704e60d7c21b80410282046418181708037008c710811d14da323c19b8367119e29dc53c8005057e3a5c1d28a6f1cca)))) (q (q (ReplayFast.packedGroup 6 0x8ac055804b14da0054001800f0caa025403e86af029600a4146822f0bfe120c132400394ea012c53680030156002c3cc8a6a8007195450f83130026000c47380ab000e002c535822b002a005c2ff8600802f02ac0058a6b0456005432a80070376012c53680290ee60152007c0ab00161e6453540038156002c535822b002a00744678a01000e06ec0258a6d004a23643be8a7911ce142c0078083004e02ac0058a6b04560054003801d1402233c46c8a7911ce003c0418003112629dc3be804b14da17fc15783fb00520b3c0f38071048210ac28d85230042048c1f4846704660ebc00b8192804f1bb41ae802f051a09f41d7819300d225444c2898b10ce01b4013402f8156002c535822b002a001c00e8a010376233c46c8a7911ce003c041800314ee1df40258a6d004a07d41fd821f0052091c11c8229004e09f41198451059e119c220843100e2105a013c89314da0ebc0c98069025e26144c5894b083d008620c894b0c71003e2858a77015608ac00a83630d8618d4007401d84ce001a009c8d90156001c0058a73119e29dc361836314d608ac00a8a790c6a0e44285800f811a0a4414686cd011e01ec01981670e31002e53a801d119e29dc00581ed000e012c536881b00fe010c0ea80ab0cba23640078a7311ce0fcc47188e5047e0b2c0878012801f002c53a801d009629b4007881a803b001c535850b015629d40dd800b009629b400e800706fe29ac28580ab14ea06ec00581ed0456012c536807f00861a5427683d503aa158c0df82af0c2e09dc02f8a731402194435f8a1b14f208bc21583930b6609541f4873103b2173402881750a2606142b08516803b195437d8681143e1ad42ef809514e6113c4ff85bf14ee051c138830300be1a7c045400b8ee6002c53a40179296117c3d7400b809629b40058a470045002e53580170df629cc05580070376195434089ff00960d8c2278de109ca33740058d09005638842fe82eb05de0b3c00e806300d6331c204877f0f420af40108d9105ba23646fa8d091cca29dc53c8e77092a0e94017805b02561d642fd8c1109fd00864ff826914ed00761b185fd05de16b200bca75001e29cc500800714d602ac0258a6d0376005c309865d148e233c46c82c914ee29e447386bf092a045c03f8043085609bc39883a7131a1bfc2b080d10785005e0078a73140202ac00381bb009629ac1158a6d06fe1a542bd8563055e19441b683c90ac20f94420883d13561c92007c8cf14ee001c53588d914f218d4285806f09e1001e0258a6d001e29d400e881b0ee6012c536800f0c26001c00b82ed13561c4453a85f914e6280453a82ed05f6051200eca6b000e005c17b82f90d9a08ac3df4017809629b4007800714ea007440d801700b229ca00ec04b14da003c3098a75003a1dcc38889ab0bf20c3c53a401d86c61c84003804b14da003c4d580170c9e18ac50f8312802f233c53b801711b229e2007c0ab009629b400e800f14d608ac30b873b0caa002200ec04b14da26ac00380ab14d608ac00a877313ae003c32a801d0bc6279453a85f90be6078c3a4808511ce015200ec007001e13940258a6d182213fc53580290f22071c6d28281101a323402b8d090156331c1cc850116061c3c38b89ab045600543b9801d074e275c32a8cdd14ea37d406f8313004219540258a6d1356275c53a831313ca0e9c45a89cf0c5e04e40f1803113161b3c2b582410ed214a40e2838502ee210c03040219c42173c6c884c1131226144c581ab18fa29dc7328383084a1ffc1d280410c76148437e8443004e1304330803d1bbe10bc1b1853700ee0082013cdff0db6144402980471d160dd473b88d8803b001c0558a6b029a08dc007822b009629b439d80150caa26ac53a807d143e1b7c2f9862a802b1214032400f8156001c3cc8a6a800f012c53687e30caa29ac11580ab009629b400386170e760f54004c60f0c2a1dcc53a815f0d5e06b430f866b0481001e0038a730df629d2003c3630ee613046848655009629b44d58da5191a29d46fa86fb143e14bc6f08c1109fe015c270857d119e29dc732803b001200ac710801d074e31f44c2898b0ffe022400e80ab14d608ac0258a6d13560d8c53a88cf0056388401d8a77002a39942608da5182213fc270857d191a015c37d8de10ee614bc6fa8d090caa1bbc3ab8695047e01bc2bd81d3037e003c3108cc7004e0bac2f487210eca0f6c02a87a1070220640a780491012024c0f580eb07b210140db80068127287c32a880909ea041402d87e90d6102263bf853906261abc3d083a5101213d439088b30ada18f419986990c8e331c73b807303ee016a024ca6d135601240b9401d80760d8c53a88cf14ee1dcc0258a6d143e19544d58a6b045602ac0a686e3085214e418986af0132202418b85290506024c1b482bb0ada007418183af11c607a4083865903a21684329403b86c629d44678e6514ee13046d2804b182213fc270857d191a015c37d8de1143e37d43b98d090caa139453689ab14d608ac05582490e2e1c3c39d86050076051c0a583a7074a0c0c63e898513161c843ff83830516024471085210112388412486051bea34240078cc70bd21e840a7805b1cee2362044ccdd0efe0c4c3d0862b0cee12943ac81f70c76016c044860d1ced02262608da505ce06ac3308dff0176) (ReplayFast.packedGroup 5 0x367108e6514ee29e44d582d104be14341458521009a1bf431d812b0eb2331c2fd400980ba0362003ca73000e364453580091c420d8c055822b0e86012c5368a790006138c26c84dd14ea233c53b80010c6a142c0058a1f0caa0c4c1eb808709ca323460884ff00f2015c3bf857519ba0e947328df51cee1f8c63e8d090ffe1e8425282dd001e107402284ad0a6e331c393400994ea00aa003c00114e629e400188cf14ee18d41b184d3099202ac139829f14d608ac21b83fd003e0b5c0a3814b0d9a0c0c34f80750926039406240018006136400084dd009629b453584e31356233c7328a770ee613046d28a751bea20042978813102e20646f08e21048207fc27e80e70ed2019c17387a50f4601e423980070066123c004806706de331c2f440098aea15f41458521009a1bf431d814f0f42133c68440078002000c53a8817009629b440c81ff1356138c26e82410ee613f43b487a308e627344f18a6b119e29dc16885290456001c68482150e221b740bc815b0131001e2608da5000613640258a6d0ee613744d584e3000229d440c84fd102e09043b482e7191a019c03c836f119e29dc4008a7303fe239c53582d113c631f460887ff198e17a42ba857d0f4611cc3eb88131c4229e43d0800700e6197c0098014800329d4025800309b2137453684e3143e019c03c836f11c6239c00d8a7306c61bdc22786550ee614bc53588cf14ee29e46fa8001006e00e4019802d001a25440ff856b07c206f401886cf0022002c181826b06460fb2000c04b191a000c26c8a6d18fa02ac27189ab119e29ac1158655003629cc37b844f13f6287c60887ff11c6239c1b18a770ee6134c26487430002185c30981ff030215ac1f08009045629dc53c80ab047e088c0f081df03a6076c29a871908561ab42188259054607b42b8814901c1002600486cf0e2e188c131826c801b1dcc297848f1b22239c00d8de114e626ac4678e6514ee29ac2608da514f20b4404887191c42008c684839b0afa0a2c290804d0dfa18ec0a787a10efe004418182f08003000c27184d9003629cc1b180ab09ba012c5368a6b04561d0c033836f11ce1dcc4d588cf14ee29e41d382d10122097c3ae8e21003200fc0118d09198e1e840068073000e364417384ab000100562cf872e8027012c53687730b4a15542ce8473048100061b189ab119e29dc53587730ed209b4120805103ce05ec05381c9060600041c6839e801f139400184e3009629b43ac80231a11002e0378080800f36943b38a7914ee0e947328de11cee06ac260804e8007012c5368003000e184c04b40078006012c5368710800729d4005800714d6)) (q (ReplayFast.packedGroup 2 0xc27184d909ba29d44678a7714d600045398635000e00b400580371b22323460884ff00f2015c3bf857509ca33740198de11bea239c47188e5004634243d082dd001a030c05f800314f2138c4678a77000229cc50f865500660dfc01c80ab0efa0d1440986c90f5a226c34b85bd0482171c01a80510011) (q (ReplayFast.packedGroup 1 0x29dc0008a7914e618d4003803914d600dc016800b0caa287c00486150c1e0e1c37b895112d209042b586cf0cfa0a5c2d0846d0f65002653c804b14da) (ReplayFast.packedGroup 0 0x14de001446c800309b229d437d804b14da000c26c8a75119e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808080000a000008010006000000000000000084000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808080000a000008010006000000000000000084000000810000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808080000a000008010006000000000000000084000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 86, 91, 157, 158, 172, 183, 205, 207, 227, 235, 243] 0x808080000a000008010006000000000000000084000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
