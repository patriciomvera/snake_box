import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b3)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xea1a432825) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3746688d)) (.fork (leaf 0xf21dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722c454889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19226444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc54831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744d81d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1da2b45282d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d232463889)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219c31847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22844c889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1021e43b859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ae324638c3)) (.fork (leaf 0x10216d) (leaf 0x120810))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a432829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3783f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023fc778df)) (.fork (leaf 0x15e29c4782f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d633c6584b)) (.fork (leaf 0x1e61d439853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x116a2b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd219c32863)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1cc2b837) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1962ac45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12222408809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe21a433849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2844e81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466891)) (.fork (leaf 0x1021f43d85d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1021c43786d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1be35c6789f)) (.fork (leaf 0x16228448889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2e45b897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2b45582d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x19e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61b43584b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1be2844f897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea354698c5)) (.fork (leaf 0x18622c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x4e01c)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10a163) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bb)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ca1a432825) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16e27c4b817) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1dc39857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x102145) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc48831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21a433865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c48851)) (.fork (leaf 0x102a03) (leaf 0x12a824))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2c4578ab) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b234464889)) (.fork (leaf 0x10716f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a224447889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21a432829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2022043f861) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61cc31833) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e634c59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1d639c728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2dc53897) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ae34c63857)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2d459833) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21a433829) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744681d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f42e83d) (leaf 0x12b826))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023f4768bd)) (.fork (leaf 0x17e2bc5588f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021c428831) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d452825) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x13625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722dc53837) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1131c7)) (.fork (leaf 0xde19c2782f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xee19c1b827)) (.fork (leaf 0x1722d452895) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac2582b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d638c5586b)) (.fork (leaf 0x1be27c4d897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a895)) (.fork (leaf 0x13224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3446684d)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x134838))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b7)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd219422825) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3344684d)) (.fork (leaf 0xf21dc33857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x11e23445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c457831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2744d895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c234467891)) (.fork (leaf 0x1f61ec3583b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1da2f45682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b232462889)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x14224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xde1a433847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62d459893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21e434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de3b47586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043f87d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x102159) (leaf 0x2023fc60881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61dc39863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2644a893) (leaf 0x133836))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45a839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c4b857)) (.fork (leaf 0x13a2444688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10615d) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459893) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21c434867) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2544681d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233448851)) (.fork (leaf 0x1021f43a85d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622bc5382f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c437851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2e45b837) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622b45282d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x10d1c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646a859)) (.fork (leaf 0x19e27c4888f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x15a29416825)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d61bc35863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be2844f81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3646a895)) (.fork (leaf 0x18624c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x5a034)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21d439865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bf)) (leaf 0x1f22e45b899)) (.fork (leaf 0xea19422825) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da39452865)) (.fork (leaf 0x110197) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43582d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x105145) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14620c11803)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422744a81d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f43d875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1de2c4578ab) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d236464889)) (.fork (leaf 0x10a16f) (leaf 0x123896))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224446889) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xde19c27847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c63867)) (.fork (leaf 0x1762744d893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c48821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23646a859)) (.fork (leaf 0x13e2444788b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1ac3184b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235469895)) (.fork (leaf 0x12622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a23346288d)) (.fork (leaf 0xe618c29833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722d44c839)) (.fork (leaf 0xde1a433863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22644a889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1aa33462845)) (.fork (leaf 0x1da1b42682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1de2bc5582f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1161a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1121df)) (.fork (leaf 0x16626c49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722dc4b837) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x11219b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e4748b9)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc3382f) (leaf 0x122814))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x131832))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d452895) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19631c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13e26c4781f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c4578a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346284d)) (.fork (leaf 0x10a175) (leaf 0x12689c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b5)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1d434865) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3746684d)) (.fork (leaf 0xf21dc39857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c457891) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec3585b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2b44682d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a232462889)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748d1)) (.fork (leaf 0x14e29451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x12223c46889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xee1bc34867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce324638c3)) (.fork (leaf 0x10716d) (leaf 0x120890))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f899) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc51833) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21c434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635469853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61d439833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10914b) (leaf 0x1e638c698b3)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2023846f8d9)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xda1ac32863)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc33857) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3646b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10215d) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21a433829) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e234466891)) (.fork (leaf 0x1021f43d83d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x110a1f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c668cb)) (.fork (leaf 0x1021c437869) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xee1bc33827) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x112a23)) (.fork (leaf 0x1622b45288d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xde1ac2782f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xda19416825)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61b43582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4b81f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1aa34c62895)) (.fork (leaf 0x14624c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15229c52889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14426))) (.fork (.fork (leaf 0x10c163) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bd)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ca1d436865) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e63ac71863)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc33857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b435865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x103145) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be3646b857)) (.fork (leaf 0x13623c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c457831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c32849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x17a2744d81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0x104a07) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d234464889)) (.fork (leaf 0x108a0f) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x20230440841)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ce1a433847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1c22844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23646a899)) (.fork (leaf 0x10f18d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x14227c4d897) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b2354698c5)) (.fork (leaf 0x2022043f841) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61ec39853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x2023e440879)) (.fork (leaf 0x16e29c4b837) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1942682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4e891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee35c63857)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d63346588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1101df)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2e45b897) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10f19b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc3583b) (leaf 0x129822))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x19e27c4788b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13e26c4b81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15224444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x73066)) (.fork (leaf 0x1622bc56831) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3346288d)) (.fork (leaf 0x102175) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1de33c5788f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b9)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c457891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe21a433865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x13a26c4681d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e234467891)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d232462889)) (.fork (leaf 0x10116f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x16224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xde1a433827) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c71867)) (.fork (leaf 0x13e2744d893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43a839) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x109147) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4c821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744680d) (leaf 0x130830))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a432849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043f879) (leaf 0x12c828))) (.fork (.fork (leaf 0x109159) (leaf 0x2023c470881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61dc39833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2744a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xde1ac33863)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be344678c7)) (.fork (leaf 0xee19c2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21b43282d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be35c69857)) (.fork (leaf 0x19a2444688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10c15d) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21a433849) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021f43685d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2ac5388f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0x1021c437831) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x340580a012223846010) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3343685d09e13826c4501a) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2c45688d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1111c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10aa13) (leaf 0xde19c17827)) (.fork (leaf 0x17a2e45a895) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ec3786b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235462895)) (.fork (leaf 0x18628c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x6d05a)) (.fork (leaf 0x1822c4578ad) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1d439865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 77 [78, 79, 69, 93, 109, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x63e)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x111197) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x109145) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c63857)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x18620c21803)) (.fork (leaf 0x10e1b1) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d21a433865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c64869)) (.fork (leaf 0x1422744681d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43d86d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1622bc5582f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10c16f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x132834))) (.fork (.fork (leaf 0xce19431823) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(finish h)⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xde19c31847) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c53867)) (.fork (leaf 0x1762744d88b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844f821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1422741081d)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61b435863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba35469895)) (.fork (leaf 0x14622c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61cc31833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613424))) (.fork (.fork (leaf 0x107163) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45a839)) (.fork (leaf 0xee1a433863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de3446784f)) (.fork (leaf 0x106a0b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e324638c3)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433829) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239454869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1141df)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x20238440861)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11519b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15a2944682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122894))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x114a27)) (.fork (leaf 0x1822844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19a3144684d)) (.fork (leaf 0x10c175) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110619268))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45b8b5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2944091429182460a3e44a8984813f027c3048b72851b3b9c77d428b8e1e2ac44698272826f3d3409b8f4e85132ac454742819fb20a02143c89b16f10a165bb832f06ed0a0e4538122827b04f47f14281827a3f8213fc7090dd6086a13ecb1f162a2e1a13dca3716f507860f08b7510021fea13cc9d70b7e098a13bc6270bc109d61bc8b7684e72a2461f8a8684e324c45fd892e84df24246178906827b3f7409e8fde84db1bbc519426384c62dca135c8e711e224aa133cb270dde1fc2132cb4716c5098e3458c090d1908fe11f8b7084c32f641bc425f83ae089a12ec70f151d096e05980d90245092e1bb8b76849324dc49c8b86847f197c604865c847b22c45bd423186f62dda112c1110245088e4948c2f124d087e44d8b01142108763d58b270fe1086e09687a10d9a1b1a10cc6ed023d08563758766842704b436687130d8d083e1188bc7045508364088206841724ac616892e8413280c502811e840f24ec49a812282ef14ec0ee8177044d08164708aa9124d080e3318b7083fb26840fe420186720cec08e41ff820e26040fec9a5024507ee3338b7083eb1bac50286c683e71dc4609876a83e30cdc19a811c820f25f4083898083df3ffc807416f82de396a0f6c16f1cb107ae0b78e5683d305bc72a41e782de394a0a1c1431ae507960a18d7083c7050c6b741d1828635b20e7c1431ad5053e0a78d64839b053c6b141bd829e35820d8c14f1abd06be0a78d5c82a305446a341ad82a235120d5c1511a8506a60a88d40834f054469f41a5801634da0b0c16119c9068e0b08ce283430584670419f82c2337a03bc0771989054e0a98cb48337054c659415582aa329a0a4c1551949051664b8145029232220cac1451909064e5b585a883232db4151405596da01520c7cb73013a06361d780e882ff258c5bb83a106ed05e6198811c81d703ac5b941739ce222c4739416f9c9e0004728416b8ffe20044018805024625444a98b8680432dcc074802101d9055e5038a09023d054669d812d1a79053e6ac86f11ab5052e6a48bb51a95051e6ba816b1aed050e6b381351ad105066938d2519f62ebc67e400b99d2002c0a681611a42050466a8ce519ea002c0b080771a4205046918d091a1633ec67e8cf119c605bc66941419a2634446658bab1999002e0b9817902c2339c0a68cd902ae33240a98cbb02a2050c0a3814b029e0504005900d2016312a005c00b18b105060a08c66829f053c638414b829631fa0a3c147191d050e0a18c9e82a30544656417999d233e20b9c161029a01dc6868d0f19f633f46748cf519ca335c0b7ccc5197a2e9465f4145828a31cc0938c74828b051463b416199b604cc66e414d80ee055c663407782c205bc0a68149028a326464d8c93190e32246418c7700ee31d20b7c155195105860a98cb682af055c0aa81511955055e0a98cb882ab32840018ca282a732bc0948cb082a3050c0a68c9c8287051c0a18c8c828f052c0a38c7c8297053c0a58c6e829f053c0a8900b201231220a8c00b18ad053e0a08c64829b050c0a48c8a8287051c0a18c7a828f052c0a38c6c8297052c0a69009200e311a0a6c00b18a9052e0a08c628293050c0a28c788287051c0a18c6a828f051c0a49007200a31120a4c00b18a5051e0a08c60828b050c6348145028e400c8008c40828f002c6274145828231720a1c143028a40148018c42828b002c628414398be05065b68c5a80172da4626400980122fbc005413f80122fb4005413d80122fac005413b80122fa4005413780122f7c005400780122f2c0054005800a2e5c0034135800a2e540034133800a2e4c0034003800a2e44003400180022e3c001412d80022e34001412980022e2c001412780022e24001412396de2dac5c1412196da2da45c0411f96d62dbc5bf411d96d22db45be411b96c2002a08ccb550015045e59c800a822b278c0054111919a001a087c8cb000d042e46480068213231c0034107918a001a082c8c3000d040e460800681ff22fc00340fb917a001a07cc8bb000d03de442800281e721fc00140e590f6000a071c87700150386382800681bf1c0c00340dd8e02001a06dc6ff000d036637e800681af1bec00340d58df2001a069c6f7000d032637a800681871bcc00340bf8d8a000a05cc6c3000502de3118006816b188400340b38c3e001a058c61b000d02be30c8006815b185c00340ab8c2a001a054c613000d029e3088006814b177c00140a38baa001a050c5d3000d02562e880068123173c003408d8b9a001a044c5c9000d021e2e38006810b171400340818b1e000a03bc585000501d60038583000901ce0038581000901c6003857f000901be003857d000901b6003857b000901ae0038579000901a600185770001019e00185730001019600185710001018e001856f00010186001856d0001017e2b0800880bb1484004405b89ae0022029c3c10011013615a8004808f0ab4002404584f60002021c279000101061358008807f05540024039829e0012019c123000100be08d8000805702cc0024029815e0012013c0ad0009009605380048047019c002402180c2001200fc02b000100760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x3f0219ac3351f6a0cf47d5433585363efa194c3291f660cf47d4432985363ef218ec31d067e3d2a18ec1371ead07b60f6833f1e9107b609b8f5483d707ac19f8f4483d704dc7a841e983d207ac0b98e7c83d70d0c74541e986823a620f1c1e303d205cc73d41e986863a220f1c3411d2d07460e881e302e639e20f1c3431d0d07461a08e94837b06f40e881731ced07461a18e84837b0d04749416f82de06f41b88e3e837b001c72641b183da06c41b88e3c8363001c72541a983d606a41b88e3a8353001c724419f83d2067c1b88e38833f001c723419b8336078c0aa8d510379066e0a38d7c832b06540e881b10352353a0cac1471af505260cf8329066a066c0a48195068d0c6e36c8b748623275c1d98b72857f1ffc401880510020c6c45381230b6a24ac188831c857b268c4cf82bd03f905c64da82be824b04b40b8813902490dae7898f1505e60daa18acb7b114e0c521bec16906a50c3e5bb833307420d8a09fc13f16822d6a167c37d07560b3a132c1290c4e0c3a03cc129013601e2004c00904c90fc64eb828484ef04a413b427984f22dca0f0c1d703c107d609681f487df1e040e08d271a4a1a9c3508373021a2dc21f6cb710cc22ffc0fd43e984522efc11643e796ea1f2c60087c884ff281413f43e58f8e2dd21f1c7c516e90f860008886827704ec56343df94262de21eeca3b16f50f5e5198b7a87ab28e45bd43cf827e156a1bfc37f16ed0f361be8b768797197c5b843c98cba2dc21e3c66116e10f1604f8b6f0c150f0e00185d68783104c5bc43bf825a04921dec12900f1033e0678b7081a303445b8402d824e00b21ddc41916f10ee609d84da876f04b436343b5942e2de21d8ca1916f10eb609f8b5a87531f0c5ba40e981d22dca1d3c1290bc10e8e34a8b72873f1a2c5b942db8d262dca0d5c68d16e506863478b7282ab06ac0d08d2f1a62349c692814105b6068469781411a4a349c69886a11a26345c6808ce902a90b6e5b880fd1a22345c6808ce902a906860d082db073e068467481551a0633ac0cf8329066a066c0a48347032a32045ce8c82873f068467e8d0119d2055216dccfb1a0233a40aa42d585aa0b6c08e4395964e1eac17843939b4e1dec6d4421f843e2de21c4c3d5023903b60768b72870b2aac1c0ca8b18622a0a1a3c34719290ad615a8fd286f70ad47e841a18342347219ac33519810ca61948cce86f32dd440187c686ef37e44038dfa86eb3c4c4d38f1486e71e240e48123000a04821b8ce3504b238ca1b7ce071bf22f246fd436d9d8624f4762436b935a2e1a1b4c37716ed0d9e5ba8af10fa61f1a190c2070642048a1b2c53d04650d8e1be8bd106ed0d764d1899f170d0d6646d859d12110d563898719023d096612c886f16e50d4e11c822886a3077c0ee811c86931bbc3b341a58e4e1ca408f4151824e164a0a7c7230e3a047a0a6c8d3152624420a5cb750f96303c3e3414396ea2c0c36887c281e31b9c40087f480ef2dcc0758ba901e1002e0a583490286053c0a98d5702a2002c674807719e206940a08d04801706940a0814d1a12347c0058d388693051c6c0414b9b2636441a4814b1b050d260a98d53039a07940d6c1471afd054e0d683490342347c0a9814d1a150d2669a81a11a3634446898d331a4e2ec469241a182a6341c6748155828a33b20a9c14500ee33ca0a2c1a106920d440a98155068e05121a8c33519850d261948cd0868f32442e08c92800f39040038e42868739fc0028e8086833a3446b8e8e867f0cfc5b98f4307663d0219fcf4113ae3d0a19ecfa515363e9a0d1cfef027e3fc20b0cff700123fe20a6c07719ee0584194814d19a901de0d1833d066a01da19ec32919a50cd665e8b750bea32fa0b9c17316f50cae377885f0ff10ca6665809f19990c9e6928d270d7a1adc09143258dde217c10e432396061e5c5794321912a244218fc8031002081a18ec947170d0c6e49389310b6a0c440918941170d0c66498892b020616d40914311927e0c4218bc7c916e90c565278a3a86273e242318f8a86232514091430f92c217a42f0430d8c4e18a408f430b91a62a4c544430996e617ec34680b30fed0c1e5588215060e22ac182430785a2249a182c215023d0bf6470827481f32dd458287c481a703fc07c82fc81872dd406980c30f890c0e3b580c905ff028c09142fd92f630dc4c140b596e602b405a868c85f30be4409824885f71f045ba41cb83962e12064c76701921daa17cc8171036081a17ac8690dd21d9a131cb7310d21d9c13186e30bf6048a179cf13136a3c52178caeb186e2bca0bcc32d02f10bbe5428c1915190bb659289fd15d5011e1a2804706950bae4fa89f7023d0b9e19e8b7685cb2dcc34780a905c71a6c09142e18cca2dc2168c8dd11be047a167c9d716e502a65b9868f01521a2a164ca1116f10b167c48a471f150b0e4d889b702450afe4d889ad136e048c15ec783170d0aee129815b041d0ae6001810702450ade35f86c1170d0ad67e68b071f9d0ace3b78bf70ed90ac650089ff023d0abe6d68dc284fb1a7434f827c855b2dc433886790cc90aae2fd87f681df03bc5b942a990d218043d78266854f11945c242a3946a30b451c42a18492242a14fc10302450a763758a3285373ee409d8fba852f2f141144225815a089214ac24d04bd0a4e7c48f8b149e) (ReplayFast.packedGroup 6 0xf42df85bd03260ad40f785aa89f72c9c5bd44ed940e12e2138c48d04e213b427d84c3160a2dd2261cb770716270c26984e716ea13fc14784c30fed13fe23c8b7489fb081c09180ff12610b0e78982c31e2913e6475897c816f2c9c5bd40ad815a029c4c040b1816e02c44c044ed964e2dea138cb770716270c1d08b7309da09c45828b7484e313ec5ba84f909861fdc2fd82708987201426144fb955a002227cc47916e909c6103812301fe09c2276cb2716f5122e5bc89f311362a4c24544b9911e0f82246c48d16522ddc18883a116e6181c25c8b74891b0f344e1848d160a2dd2246cb2909a612345ba44eb85b20b4c08e44e983a6075408e44e18b6a24aa26fc23902b608aa145ca990515136e6d387811b51136679a89c31e6d135e72e889d1cbd13564e181fe89a72bc461f8aee89a31bbc5558349010f021c3b744cf955208e41f485b7048a0d22266c3110742082c2da8b728997027c1a244b78ffe12da264c31f040e130626087f6898f0c441d0892b0b7e2dca147c09f09820d2c09189b1051d03fe44a80ff1309131618883a116e616fc49582070be202d44c044c390061ffc0918321112a2a5c548898513522e1a260c5f1015a2602229c80108a512fe2f5811e82272aa421e8444819f17d42f980ce821b349c692810d0226048225ec11f0d960eda25dc5f1016a25fa25cc7f71006200409181fd114a267225bc805170d0c0e7858f1e80f701ec1de408980de01ac044830282eb094c0ba8226887329ac531876a809f013c21c44b596ee0e2c13a82cd058e0d4212fc24f04bd12ce1038123114a24c2258c355150912be5558348857708e415d44ad9006048a255c2d905a60d42254cb77079a2f4c13a44a79bb237b224fc49f18561292251c5a3094512962db8ab11259128e54c84a192163094486449f8b6e2ac4495449390061fda0a6c2070246225c0a6448d83ae123423c81ff03fa30044c188950246200c2ff87f6891b301c56481e103fd122e16480db076112161138bbd045911fe2cb815088f31b8c239c8010ff111be07080d50ff111b6549846591360a464848091122107fe0ff81fd0be20a42231c5a10d360b8222fcb79152627a422b445d91362c444be42458e4a0d4a11bc237048a08b20f0c6e303c1116e5b9824f01d111661d480b1062d115e5bc83d30769076e0ed81d9085d1156593843d063e081c229c6e70ff111460eb8432889f06145d9818a889b2ad41a4444b8b360542224c71f0e36047a151c2a316f503ee493892b01f60c0a223c7150e22047a222c123040e229c49843b596f20ec41da88970daa048a221c6d507c511064f689ef023d10fe2f883e5016e260221ec5fb100610ee3fd8c150fed0f4e5218a4502450e261e98388887300c40ae802c886f218441b413982720efa0c0c1811776060a21ac1b3036e0482219c24d0472056c11944318c620e9a217c2dd05be047207bc0f701e60f5a216cf211e0e3bac77943ff9ed23dfa1fecf691ef507ae7ae8f3903d50fee78b8f2887f33bbc78443f79dde3c0a1facec91dbd0fce74f8eb286833a7c75c41e783ce0d021d9cdff1c250eae6ff8e1886e70cf46f443719baa37a21a3cdd51bdd073e0e78dc2828f051c6cf43439b0e367a0dec1471b31067e6c38d9882e7001c1ff8f18800f001c1fe8f04800f001c1fd8ef0800f001c1fc8ee0800f001c1b88eca800f001c1a18eb4800f05cc0cf81bd000e39920b9c1731d41067e1a3819f07ee38aa1a3c34707ea38521a3c34707e638021a3c33d076637aa19ec33d0756375a19ec1cf068e37120e7c1af039e36ba0d7c147035e366a0a3c1a7028e362215ac31113b10a963c081c106e509a6599860e83df2d4c4ed408b84d2022a0e6c51f0549020e2a48082828b05140e64195828a345c0ca833d1a59069e0a281a703de346214dc29b05690cfe19f82b488070a6c201442b867e100a214cf851f2d109e7c38f94884b3e147ca44239ec63dd2210cf631ee5107e798831c883b3c3c792441b9e223c8a20ccf0f1e45105e7738efc882b3afc76a44139d823b52208cec11dad103e0f48eaa82df387c0b7440d9bee382a205cdf51c1510266fb8e0c880f372c6f0400b801636ea0f2c00b1b71073668b81a6828b07340a28cee839b33ac68141619fca05820d6cfe51fd5054e0a98da28337054c6d0400b82a6002c6d241558336362a0a9c407035a07940e6815502a63552203c19b1b1d10160cd8d8c82c33fa40b0413d9fb604f215acfcb0569100e7e482b486f73f1c1bd44019f8a0dea14dcfa305350cfe7d0829a866b3e7419a43299f360ca218ecf3f063907b679e81ec826f3cec09b833f1e8d04de09b8f5287ff3c041feceed07f73b741fccec706e33ac41a1c1731d3907a673681e883c739a40f141d19cce07421a0ce63037905ce0038341068639840b98e7486870d0c741434186823a420b7ce3102dd06c671781b0835338b40d441e79c52067a003c3f703ce001c71383711c6d001e0038e4487ef38441facdfd07e7379c1d9cdd3075737041a3cdab039f365c0d7c1471b09069e6958194828f0cf40a381cf035e353469481a6828f051c6bc433d9a2a07be6758cfe8293320c0a441a3990205220b0c1ef02c2068c7fa416182c23ff20f7c1ef067a068c7f9433d82c23fea14dc29b1f6e0cf47d6429b8536))) (q (q (ReplayFast.packedGroup 6 0xf8645683e087d32a64547431b84b21fe2148c131030d03ae075802501d104c6098831b16f1042e48882910216048a171cb7301ea024c07641c98a820fa20e0cda71b5207040e48120830b1a641714039830600e40c2436196e6068460182da867f05040d380fd1a21073e09a8122837b141c6ca8b7106c233f40de82af09fe073a0d1c1a3067d107e26c841e83d7142c26c81ea8653068c194413789b204da202c5070809079e26b81e683a3135c0e841e389ae078a207c4d7081d066e283819a82ab141c0aa41478292141c0a341538a0e054a1b9c50702920dca003c14909ae141c003454f8292141c0de454d8a0e05240e741af8a0e05240d741a78a0e05240d341418a0e05240a0433d8a0e052419e8dee880f002c203442b834610aa14dc1a30535100e0d18402866b068c19a44238a16108a210c50b084107b626c81ec863b1364799831c8a97142c7af45498a163d822a2c62d0c5e047a1d6c9c70759150e316862f02ad14be41e852e8047060c01181888a6f047c294888f12f914d6314872308950b965b9806f0b660b92299c81d1032048a298c39d04950ebe5b983af01da03ac04c804b023914be4328721106d12e645584b88a5b25fc61289808a53257c4b0811e8a4f16fc55a89268a4b17d45ba42c7858e0b3408e452382c60d4a290cb270dde1fe21b1c36316ed147e69386a11a491476127822c8a371fcc60e87f08a33234446a811e8a2f1e645ba44b1953212c228ac8030bf61fd2289c5470a7a0bc2287c8d3151114365bb82cb04c30e2c0f2c2610461002e28381e5001605c46ca400b8336002a285cf5914163d6a283cd490a0e35240988d4a8a0f2de418d8d4a83472ac47d8414982920d845b885a7034514164e48b708a03094c26f44ff8726360a10ccb730bf60c243f885bb043113f649680c9040d13ee59389fd15ed03f669380fd1a49123624683d48427047c15886ed042513d659484d281232dc434d809105c113ce5b8869b0b42118c1e3cbfd078d124e2fd849289ab1a7434f8b8688c7118c5b844cf96e61a642fd83a289832dec4fe8aa9164e229c1ee810f1261110e2608bfd0885132e55885bf029e03ea264c39d0622081c266844482272dec4fe8b2715521b9c08983d484ef180413b446d96f2122c549846d035513165b8884b0b4a08fa261c39d1562131a221cb751002110a260cb7510021b5418b425d9532097209fca97027d12fe55885bf124d04164858105121112f608f814f0dbe12f225dc85102b608aa24fc3a901b20f92239cb75018611ca047c0a101220f2203dc08f00f5123608183d688ab140c27a84f287d308e40b4822a85572ddc16b8263873a0da201fc03f024106ae1038123112e24420becb2708a5044e07087f8803f08e400f40b3815602cc0d540d18eea048a057cf931eee3df203ec88b07c1007e5bb807d079a007c1f4824501a1029e05780a70355034655883a116e616fc1a48b7a803f2ddc03e84a9079a0c4413a83a116e6044c5e281d303aa08ac5ba842f003e13a402184df1562131c2df872504e624ec07d8a9b152623ac25d8b13078205f4068419596ea0f8c60683e482272ddc03e84a916ea0f34131811316f50516103831f055505060a281410329098e23c8b2716f503460398b730bf6098c0d586a701a1044e1d08b730622044c22a84cc86c3068c01e814883ef3a8c75b41f594fe29e457641719b4e06ec6d4411b9e260d8478a40dd824210d401bc037089d02de49d849e80fb2ddc05b811b03ee0e74125807d160a2dd203ec9c3091a091406e82d7073a08e4114822d049e2dcc5bd89fd15560e141398b4716822a440b184eb00f2026c03e8981020e05c45ba81f5097d05c626189b702e2130409144c38696144428e84d2898316cc21c44bf857a1daa06ec48d047208a45bd8aab0dca1dbc06e80d702c613ac03c8b750bea03e225ec1570979128e37283d501be1dba0facb250b6616e426a86e50ede037c06e80d7147a03e40fa88ad097d123612684de83ef2ddc0e981d50919046e08d8b0516e9046e05b84a3016e2f145bb89c303ae08e411584d30a3a07dc5ba815b023507de125801f09d201140fb8b290689128e11c83e9045a093c1228b730b7e11345bd42b59ed63df2147cb75016217c407c411b87422dcc3928ab1098a16fc06440b7816e2c145ba40b7816e046c14782b5048a13445bd448d873a13ac125408786921bbc04344879b4e1e246d442b584720fa2147cb77073a092c25584d3164e2dea0f7cdd11bb1064e56b8ad31505046e05b811b016e2ddc1ce824b0956134c5938b7a823707bc11c822916ea2ddc4e1839d0496058c275811b164e2dea08dc28f0246041c2fa83bd013e099c5bd40b7816e2c145ba40ff8dc61fe406e876e816f2ac45ba811b016e133c5bd40b796ee270c0f78b750472046c11484d5098a092c243828b016e1324147812309fa064c07f8107168e24b42f58af70b7a055a147c0b10981046e0f78b771386046c262893b093e129414784d309ce2dec45884cb04cd0a3e5938b7a84e324ec25141ef96ea11e45938b7a8237046c5828b74823713ec13883111386123426984ff0986139c5a3811b16ea2bdc14784c9140e28243fb8803024603fc083892d0bd616f408f419396ee0e2c4e182070246225407f8107130a243c4968655022a) (ReplayFast.packedGroup 6 0x131411f85a70521112e2dd844a886f1e5413b42479286048a11ac235048e08aa162cb7b1eee3df4162440188020a021b3c46b08ea172c21b847b06ce11dc3158b7302fe150c5a684d715da141e3328b7689af20c41b344378aca2c041e0436796ea0d9c41e879f169a1c8441b847b08ee05fc4328b7286cf20f43cf8b4d0be62c14390883716ee11ec23b8367050a10dc32a40558b8201520f5c6570c9105ce32b8ce90add05262e78ce90cae15240f584d70292141c0b98f28837b33a432b81bc87eb173c1fa44178b9e105a146c5cf0519051e674814686e733a432b8372800f173c32b8ce90a92001a2a7cce90a9d153667486570a9906be67481ae828333a40a042af8cae0aba19ec65719d20cf2203c657080d002e32b800b1b96378a09ec65d02790a0632e82808cdf173c771466d8cae3722335c6571b8d19a62e78ee485131c845498b4d13e6234c1444667834a2a3a22ec9c108b909264538249088917765408a7d106d09265fc892c82970afc4538bf9139a24b44a084b6806b052c01a420d85f2083412444ad874a092a1f3c80109590efe09583be806b0f941f385650bb900b601a802c897f274425f466587420a12331c5bf015203ea1c2c9fd070916b62df8ab10ed511fe2d6847e87570dc41d581a88cc327f41ca465f8936060a2b6c56d1d5d19765bd8fd516623f5a32dcb75126a24ec10385ed03f7096c0fd4659969a27f457941fb84062fcc0fd425b8752096c1f24139825604e231ac8950c69195e6de85171b7d19561d08b728ca315547c043b38e420e121d8cb7914860ec20f3c3b303cd07c608e81f100f1192e453892c8c9333a40e0801b0add191e12784848c83093c0b482390a7608ca31fcb7706fe2f541e6433f99d22dcc68980fd035d0b9e173824a834f33a40d3833e8c7716fc4e889328c6f162c75d4635938217cc4bd462591b2236c08f4623823a188604d83448c3f2de454983b08c3b0cbc5bb41a7834e050428f8d128c372aac4f48a888c331c9c1db416d82da059410041cf86b626c40e746178352380c70b46118c222baa30ac6ef147916a61bc85a88c2717cc30941a98a9206a20f3c54903cd06c62a481b082df15240b7458f96f62c9c2c74613960a25f2308cc1f15e9073e0e781208c1f27f45548a8c810b0f941d483c9010a096a2bdcb750be615ea024c24d044d00b6024802c8c1b21a437785fb0a35157e558855e8c17082c2db84448c132c144ac8aee8bfb1b3414845f98c5620f441b45f580d2019c2df85a286270dd477f41ef9c0e0c4c1bb81ee8bcb2dcc0288076863708ac14b831a8a6714cc5ba45e18dca1df43b745df9d86252476242c59f1a3e3c1628f6707f9177609883c0881b16e420645db8f421e9408f45d98dda0eda2ebc79709f517562118aea8ba702741d083448a9338941218e2282a715240a985d11b39054e0a98db48ba3369c6d48bc31b29173e76d84231db11736317844a8b972dd43cf8b050be604c441e83a88b931a9c35681228b8f18c4319811e8b8b06e40da8b848b872e1c4028b0b07c916c65ba8b050f2e0652010cb73074200822bdcb75160a212c3d0857a8b5f360c1a18db11b6605c46ca819e8b5708e414bc297045516a624f81228b4b2c9c3cb8453095a1fe22d1c14f0ecd16662df840c8b27200c40084c88b233c6c78e83751dfe0fda068caab01a21c3c3b9458f96f61bbc55583d688470ccc5bb42a785a20a9a204c40916e110364348348881317bc34c82e0853310342048df91bf637c45e48de4801f003c009817905320e741a2431d9a2233a40a041d1863a108a0d4c1a903a1066e0cd8db48a93054c6db44238a92108a0f4c5491ee1078e0f184d703d23ab22c6c1e31d51162e0f18ea68b130b0c3c3878306d5090e5ba885104862dc21efc06d07bd14be315852e8947128c5bd443f887e2dd22accaaf0ab10b9603682e48973234425c444388862dd225dc83d0975161e41e885102ce08aa276c8d909d9131e1ce84c6899b0e7426644b5978e12d2122c7210489161631588570d3a0682228c53d08a110c63ce85eb086114d646d8534842701a4109433183aa0cc403c45838f361b3438883b680ff14945b4807e868710141a1458184b22184107457f84b2093c28d457d8b42243a2bdc6cd075107b679681ec8af316fc3b34577955603221efc3df16f113d64ac8b050f2e13d21efc3d30daa0f7a2bac6d1076d144e4fe85128a6b16e429a4573891a048a265c4bf1152132a2b8c3d907b6047217dcb7505f60ea2109c06700c61e4c109442196e603b45d080ee883f107c210456f835e153415781711b29152e78d81378a963cac09b410196e2080c5f882e081a31de4068401d90c220da00dc01d0036349c692810d02022dc428f8b72889b11345bd456d9d862f5c76243fb87f607aa2b5c5bf125514fe29f8b768ad31c9c5008a828317062c5cf81888acf1fdc60887f48acb2c4c5ba456396e6093c076456182c6059c08e455f829e2a0a17dcc1d05f515766f283770ab737b4701433f96e233f419f40eb81d610d22acc87100110dbe5538aaf06b90c4e704836f1bca37b2153c5bd0e1a16640a841c79f123e2c18982a68387070c0e38b848aaf02641de45558a923dba2a9c09d0695154641e85f30795142e3cf8b0515ed13663d58b2715ed000e001835b0241)) (q (ReplayFast.packedGroup 6 0x1e1c15e468d855e0d1a345c24f03ae1212342c31106c51a0e29e81d70c8d181e597860710d21bbc28d44f991e213e20c3c1891732061a33fc9cd136a2e1a33ec03d094116be2d7866a8cdf3b3c33745cf8582098a2b7c23d0b9d0ba6197853d0add08c61bb8e0283072dd40838565093e08c2017cb77071600ec0f282e9058e00bc0c1426184c22dda1b0c35f06c10eb65a08a97109e0eb233dc185061a0b8218ec31d034e140467d46758e4a196a1afc86906bd0fbe15783ef1b5113de2f889b70a59126627585908483126427b8240879f094c1194241871a09041e7467387ce1f4c3e7848c8ccb2d3426c40e1887a114c09140db8a8e14f45828aec81872dd458280c307aa036c07080f88cbf0e7425582848cbb300c07845c396ea17cc35f86c10b862dd232dc31b04860f921f7cd8307dd0ade54882b68c372a4c30d4657800a17221eecb7b114e040c1ee46238ac208a2183c5490c460c1a0acccfb16e2360c5b98d110a3e05ca09cc159027119261d083cc8bd318ac32a83628bbf12dc4e682be8adf15bc5bb446b8f2611aa0f5ccfb1b0617a4157800503d5091e7618ec50bbe091a311c14f0a4f22ac29344d594921352310c31d034e0aec67d410f8472043a2faceb70b3d0d7e37485f4868b0e841a2435786ae0d7c5c2410f8076197a081c10f02050fbe157817307de369a30cc14f0701182e70d81b08c0736c433545e999f62dc46c182af02e6136c19345cf82f2188a152c2a51b5116b619b86208b3f3b343374593960a1e945764261858209822c8cb77065e098e1318b7683873c4c78a82f906be0d5c0e1434581320d12020c9c1008115e61578dda8323011c1a2823d032115d643285788ae70abc1b841cf9e263c5408d81ce8adf0e841b142a38dce2944151437b86520a061bd8280839f26dc0e74305829e0c122a4c8dd05a21bac2d143a39d9a19bc77941fb960207ea056cb730d3202b41d144fb9136187a262c087098907066d38da9038204cc09f41a99c2e06a2263c2af1bb637b2262c4a30ae511f604c80e888f727a41854041840e010223bc5a1121507960f28b7688eb3bd47838eeb0b2111ae376857488bf024c21041518b8e047c2dd815088bb0f941f182430a910fa644d8a9307d110fe21f8b7883b31b2c37086188273076409c443f9622117a218cb050bad0fd6301843085932de444d8a9316220b221f6c9fd169a2c9428543e98daa286a1f0c3f307e90ec644783e086eb269429642759bf2201c6fd4231887e048a0a4c27517b208c2003c149000e3bfc1ba83fa86cf167c34d83ec80fb228c03e435b91a60fa2153c7ad04bf1ba41db421986ba2602071c061054d00d601a8b7680b7365410c4035806a2de423a846b08f611f423b8abd13e62c041b3835b084625844af817f0982092c5b983110762038c23b836706b611ec1d8842302fe2dcc02d40e396f62c9c17880e314fa2d1c5a08b750be60afc12f43b188f611dc0bf895f12c22dcc5a68861034a17e45ba435b806a2de41ad8b7486cf1e5c5ba414396ea17cc0a14275939209d210cc54f043108c64e4823086b717cc22e42f982360484148cf1306b63c5213bca9311a62a3a10cc2af09fe05ca071c06f00e6038a001cf131e2a046c00182c2841b17a413b41fb913625f20fac243045d065e5bc88990761040e08184d6827f1e043c48122822f061417285b3180a0e8a071cb7b07a60f7415188a70dce048a01acb770069010625085a1064100d602080e3006a2dd423d847716e605fc22a8b7a81c72c145ba403581c6145c1b3847b08fa11dc55e8197084625844af817f049600d412182970456096408b403591a611ec0cb84770846092c1888275139205fc5ba85f3160a038c28b847508d62af401a849f027e16fc2638207016621c417c419796ea2c14020845516f5045e469831116f6044c59382190991038e020847b08ee2dd4582811709f60d9c23e847704522dd42f98b050486121412c8353008211d42358abd03f6189c314815701c61e5c5ba40e3806a0ea44e084c5027e08fc0cb85a7052216fc071895f0a5202e42d1411796e605fc22a8b7a81c716fc46981f509a62bb42d68117168e038c3c5820d170e273449541fb89f60d9c23e847704522dd42f98b0504860d4c55e856f093e270427988d30cb607ec06984d68adf1e5c5ba453182f2092a27dc47700822dd4582847b16f61154260c4230a6102c608380b1024511563cb8b2709a50d8629a85368203270429b405f82020b842d3818280832ddc1b3847b08ee010428b84f100be016e5bd8b2716ea17cc582847508d611ec23e8477157a016c4b0895f02fe0b9c188839d11a6164c260825e80b72dec5938b750be62c144fe847508d611ec23e8477157a13ec21b8a7d0496141c188839d0b26130401a84b900b5097e01a805b8486016c18d405f8a0e2dca02dc6ed01860c3408f81850b760d82020c32f16f627f41b3846b08fa11dc55e8353090a08a412c805f00822dd4121823b160a17cc4e0856f138211dc23a845516ea17cc582847d0452090c235847b04be2dcc29a823f098a15942d383a90522016c5c28399049515be3cb8b2705f6065c377848d0b4a168404283c9012a1da2124c249024515963d087a50a6d152609881888a87081c30544d7925a2fe449841978452090c0ba819716e6) (ReplayFast.packedGroup 6 0x82014cb7b1062209c0b483910a76036412681d7046610cc11d8b710c562dcc5bb83cf11ae0b7c1658125085e080404b83bd02722ddc5b8862b16e62dd419b85530bc600a4045413996ee2dcc1cd863f00a6158a092c62d0c5e2dd409683eb024a04e42a2813116f222442208b0308b20f7c1d482070c86191448743cf872214ec06c81d708662dc4315850716e50e5e49d820a843b2ddc16b828481b327f459383910a7620d40b48b77065e0f3c1c88b77065e27f4593853b106220b441982ab07ea0e5c5b985c70dda176410e87f90cee19e42fd80d9040e234c10543cf96e218ac31785650bc62dcc28382dd05be2dd41a883650a1608ec294812d0a0a155c029802701150e5e5bb853b0a0e1abc1e7439193fa1952045c39100fe022c1cb4655906a0e521c4c11d07120efa2eac32f0ba9138649d84e08bef27f45548a82864727cc19142158b7e2ad410a45e38c56195431f41b38a061b6a097c12f0366061a1d3c5e30bee0e9a2e4c07300e203f42e48b7289b31364370895f12c22b7c1e88b7916f613bc0c4837c89b30f445bc8b7b09de282c370837d09b213bc3708b4d06f9136658084d88c7b090c41e82288337066c6d3815302aa360c5e08da88723270c1c84151834a05422a6c0630dbd08c62a682308bf314ec31e433997b60ce21f4cb1107d117363cf86a8843f124410f439987322dda25cc71f0b990fb643085f88763255c1d8433792b20fb203dc33703be01ea16cc2590d0d013e16c804e87eb257c25c43ad95fe0eb2167c95b07e9080e1c782ce80bf080c121805e8ccf19ac5b941899552199a011c3bb0046062237dca990e1e09ca177c9f305dd115e5bc89eb1606115a354cb4d0a5d0a762a086a8807f0a745bd4023804600fa37ccb751606110a1bcc37916e91bde5bb854105ae12b22f6c20711a611dc0a643798bda0de225bc4b70f2210ea256c4ad16ed0bbe54982ee8deb13bc1a9429d94022aac14e463b956a18ea370c53916ed08c611881a88ac33c7409b416b8dc2252c0b5402b848608e41e54025805600941a5425f8f26097a0f7cdd91be607ba27dc2390ac105461688150867b13ec5bc4231834e10146ce86031bb60cf41188b74843f2a6c10f457d8a4a14b2282cb73074210bc04c842088bf24ec2be40f596e603d422f43e19d360f821c7c38f0a091a1e04f868701d11bce27480488c1f234c54d84910c1d1bae59385fb0ff91b9e12784e909091b8625b894d02d51b7e10485d886cb094c1b242a191a60a8236ec28d08311b5e25b87f883ff2c140ff45838dda160a367c79f160a1b5a230cb79153e1b3c4fd821e877311841dc46db8a122e122adc55b03511a5634a8f888db3108c13144cd92761332333c8d3152627a433346a39b9e37643518b748973280c25c46d795e230f457642fb85f62dd2311c58b0c4519664148825150515465b8862f0aa10e661c383990c7d127e3d58b270cb10cfe5b88cfd067d0c6e28b848481bb08e41a985170635005e5728adf1505005600b801480330b7c24f4015802a006406e46d59da2105a1b9cb7506e60ddc0f346d396e2090c2f983a88d932dec4fe86c8891b1fc424687f88be3136c24385f08d9b077c24243e19d5e0db41f046c996f62c9c37782670a42021c246c0ab09191b1e37780870b490bae44d89c115262a24484859b05d51b165bb838707360f3231ecb77085e141a134c2690c7909be4e0859b04dd1b0e12c84848abb37642ae4513964e144a1aec8d3008107f60fe878706b91b061d0863e891b0f54246846f02451afe4e0861287df2dcc68883ee8d770d441e7449f85ba1ad20e1c49f16e900de17c81c3006d154e19785528d7301e421746b586a20d4a2e6c5bd0b991ace11e88af0ba517c61038248869f08f44c7834e8aa70e842a943758be20dd2358c0b5014e14b2357c1df03ba10ba08bc06d022d155e2ab842e8d57081c22285b504151aa60b485aa8d4f288c3b446a58b1a3aea24fc5f3107a127a2a9c5110aa50bee2f9883d05f51a8e1a382308693112408f85bd10be0d22077c0ef16e50586377848c827b04f40b045ad8a2216b2350c55d0351172669385c91a491a763be877f170d15465b889c10b3615421e7c23902b60f3a34bc141033d188e75d833b9da2192219cc3390676188a1b2c35106c917e63c885f88cf73a6c33440ef813203ba276c8a909d919b67868f1e8cd7027421041c59b4e07146d4466986820db42cf42a5854a369a2b0c561041d04fe6d3813f1b510a165bb839d0509197e10083628a1b16cc3b5444b96ee2f1c32f41d994021e6c0ec440f91aa18a422541e396ee1504286416f82de078a0d6c16f081d04f609e81ac882f19a420b46578cd23be2324c6691ded066e0cd866c82a7054c33641b19c3a06c2320cdb30cd517a65988b7a80bf017c5b845db8cf62dc20f8c4e903e1159619785e88a932aa42a4449989322dda22ecc1f0ac906560ca845c897b176c25e45cf8b9e2dda2c2c64916ed11f623e8b7286cf0d9c5b840e380c6038a295c1d70c810f7e03883de85d30ba45bb413987b604e2120c52b048111ae4f7846a886f179c21b44ed92be13b20aec58516e504366938d250cae0432016c2cd02ba00b234aca4b1f151a4e5bb832f0c91045e5b9806f022d1a460eb824f06c915462a88b708d1f24144748272857b)))) (q (q (q (ReplayFast.packedGroup 6 0x1364248813f02d22ddc29e8019088e03545ba413f89120d5409f416591a612c2055cae515be2584055413f957a0d6a06fcb770a7a141c11482dd06a103064b7897306b102ae1688ab104b9018e5bb816502da0662014c029169a2aa403188d30ad1018e014806316e618c41fa8432805300a405540b591d602d2055c06316e60fd460586310b8e112410a40a58f6a1fe2031c063169a234c41985f6809b270c34940238dc22d34060847103120eec026802280c72dd45828063014a2d342eb406381560fd4031802901fd02ae5ba83f5023e0f3c0cf8b75034225641fa811f04122de406f8b75160a1eac0e182fb017e1eac55a885f064a00a405586c7010e089431a40df8e4e2dc4370850716ee04b421786ed0412160c3d58b27076e04c436581bd16ee0cbc1d0863f071a1b1424880990a0e057c0978187036e06d40dc81b3008e048409980df0d0204fa0dec32b064a166440183c504d218e20d0cb7504122c14332419f96ee144425a8b2713fa2ad437783d681ff2ad41a4404d809a0f02049cb79160627ac22b8123184e0f7a012cb730126009421040ab956a0c942908b270dde021c05580ff050628f20cec59f0cde15b41f9415d96f62aac36441598da22de20aac7af041905464e0845e827f235c16b810d840e082c55a85b7088904160a9819b080a0c746ca410386220dfa07aca1d0d4d03ae1e382e081cf2dcc1d080ec81bf2dcc1d080f481ab1ba410d40cd80ea14ca065cf13135a3c52060c4810a0d025e377877280b708ac373404f87420cb4125403d82d20a5a01ccd950726142a017c1ef0c1500b606f80d50ed9004e5bb838f0951004602d8370801b1044209856d1d7500065ba80011a2205042d78097066e05646c1802d19fa0fbc0cf8d95002600340278b76801b004c0068351002200bc2758b76805f004c5bb853d0b21004e5e380011a2205042d78337042208840ef81d716ee004c469809716e6360c0ac802d19fa05cc6938d250d5a17244328517065e00bc01e83110ce2080c1e681e1017a043401c8320807b234c55885bf0b921c8443282230ad6081c18f86e308f21dcc56480d7062e19645128b7a80732a6c01c402d8b9a2dca009c0011a2205042d78097066e360c009802d0a722dda016c0011a2205042d7809702b2360c19b8b7316ee16d41978369062200b45b985bf066e219428b862b107a0b940ae81a10ca61934327852f0bba078c5368b45169604142d48b0b054100b667e81730e42349c69286ad0b922ddc197836902be2ac42df886511a6130c10386e30ee606ec0f280bd01822dec227843e802736540cf83ef055e33f4390802d066e2f1c5b9862b10ca00340ef80cb066e2dcc0ef862b1b5200b44328013178e0034300803d0bb2219455880fb05ea1462065c5d9073d00f616a8590805b16fc5b9401396e6145c40184cf0bf61d440eb87fa800b373c0f740018002344c0a085af012e360c0098d830002344c0a085af066e025c0b882af16f62ad45bb833f178e00b467d81731a4e349435e8b7510be1bbc390883d0a2e075c00681df0442084410b856511a612e406589e913fe28041588b790a8a179c19783cd071e0f2c2d3844f033a03ac07480050079032e35e8b7b091a2c6c59585f90a1e2a5c15b40139b2a067c0f58d13012e03f40de83370e42217c5bd84af0b822f1c10b8012807b027c1f3843a805b000468981410b5e025c6c18171055e0cfc00683370a2e00b41d08b76805b00b45bd885f0dde1a4c06680cb018a199c210809f08761fc456481c305f62dd4098880303022a6c1ae400188960002018c8af0c7500060738cfd034e16bc19b81030e4216fc5bd8ab516ea21945b8851716ee075c21e86ef095e1dcc0dd8bc7044208441c8869311a60e3c30d8b79089e00f4018813f06a207840ec80010c020542081c1df001a040a09fcaa9040e0f944858689139a27545488a97096d040e5bb8539085e141a073cbc716ea145c5bd81d70b9a0cdc2d786210b32112c5bd8869087a360c0aa85af0c4236546ce8603027e069c67d82390e4a083c0738da90e96154c3778723020610dc1738b7711ae158a081cb7b114e0ac42a4810304f5166655a85988bb30c4430e819880ef069c0cf40138d26031403b400d801a004c1a841ab90020c7c0d545b585ba0b7c1a8402d96ee00b432f456587422dda23bc207035711dc0d545638b5e05046888d8302aa0c743418d95087a17c4285455d83761dca09dc69d0275154e3ae874d1b2a36a428543379c1e0cdc0d4419996ee10bc1b440eb833203aa285cd9d0c0506c619b81b0812f2dd46e786a303ae025a25ac32f0d65123e16b83b3969a27f41d944598d822dda0bfc54102fd114e6f88e0688833abc1b685f488672d340d283be87d72aac30a433d96f22c0419e43d396f227a41e98123112e187a1f2c8d30d550e5e2da8396879f1c9c23543bf85a217da01ac48f006a12221dac11f0a3212e21d8c23d0b1d0c665b984230ded058624984e1076a11bc0a28318815305845bd40a181520684050812287570ddc0f340b5816a029c4bd43a98ff202ac3f8439b93fe0ec2124c43d08a60514124439196ee0cbc25a401d8f56007219bc1d716ea373c2ae422b82ce16aa09ccb75160a17cc1f2412584b2217c11540d983ba0efa04bcde506ee0eaa010cb730132) (ReplayFast.packedGroup 6 0x3a6c757836d0c4506267518440830f061c1f0411d9dfe10b408e8f0a82573bfc20e8f0b1dd604ca054caab0151047608e81890255032e17980cb03b1078e1d583e0839f081c3258122823729442348002802b005408d829105f2073c21a812f1276113c54d867c83c33e2c34a82931276138426b89cd143e288c36b41d98d3a16220d8c3a10799014e6fd80531bf1001606f8005036107362f5895b0a5906de5928608812706dc04941bd96f607340de8b7a839b2c1424f41c9964e09220acc68d02b106760ce8ef282ab36740aa41c38b3e04aa0dfc95903fd04ce7518132837b2d3400e84308267041409941b996ee14e428341b792c21b3a049c209072901c6036807100ea024a0daca0b0e4a120c54140ad820e02b409141659b2a051c2a7816483670bc400e8af68357008c6e881ee83532dcc12985e4834f3a941a041a584b2218411341a183ea0de20cfcb2704d9066e06a857300360a920c8c1bf0771063e4e081fa831b1b540c48126807302fc01c8d82828f36540a34133867604cc0c4c56d1d6d061e06a81e682e705cc5bb417796e6012c0c7417596ea17cc58285a10b36060a080c59b020105ce16b85410db22dec1428b75160a11520b7c25910ca089a0b6c511065e0d2a0b2c57909fe03320b0cb4d0cc102fe05f86030c82174403b415f84a6089a0accb7506ee185a0aac1710c05054e4d1869d03f90146028818c82a315e42ad40ab8156180c32085d10d2d051e0128d9d0c8200e46c18696828703342bc83931b0500a620380288283200c0d5413f804a051a099ced30c9104ae7698656824f3b4c20b411d9da2195a006c58d001904162c68ebc8207162c00640ff8b163af2078ce05035103b60cd8ddc81d7066c6ef400b8336002a074c1531bb9037e0a98dde81b7054c00540d982e60d1a06ac17306e103360b98dda817f069c1a140bd834e1012055c141068502962628b7a80332f5400c408b914e0812027c04f16ed020e1ed80d880ff0e8413c406392c2055202cc0eb16e1015e46c839a80ab235425c405380da0332026c52901b500f62a38b7680530a64014402f847200f2010c1051c1e00846ef816f0c16373c0f74029805e05ba013cab1061500960a08404804737941bb84528043002c6ef8298803b2ddc00e8b73017e05fc05f8023003a0c6437080a512b22ddc5b983a112c2257c21182dd05be009401089610046257c5bb801d16e6029405f86e1004a112401483a115b22ba442f802716ee02fc16f82dd06a1009e026805316ee0b7c16e83a1013e02643f880630de20e22010cb71076a04b408e802108fa026402a80ed00ae016404181cd0116009c03f408b8aae139c0c8402980522de2029c0e90b821132026c52b16e500a65728adf12c2257c558814f04ed00963668177085d008e211895f12c202ac00e8b73017e0094284850309ca029437080d515be30dc5728b7b05d213740af8b7707422b64574818916f2022c014839908b20b8c1c682390b8a008c029844e805306945bd8aa911a62a3c54d81890dc201340148b710b960f041dd889d05460c540a88123026617bc011805f0486096a045c0bf003a2dcc0bf8b7680a704ac05e402592b200745b980a5017e1b8406a815f16ee0e8421182e902fe18fc01282dd05be2dd435d836506a2154411d8529025a14142ab805301150356366817503ba17e205fc01d16ee2dcc5728adf12c2257c29e850711ae157a05ec0bd0a09029600e8b7315ca2ba456f8b77186e25844af853d0a0e235c052855f02d20b7416f8b7501be1ad41a88b7101e217cc06a80bf0a52020401540d5803a2dcc129824f15d209640ae40a592c200744af8ae916e6094c224824f04b2057200ecb7b01aa2b645748adf12c2257c00e852916ea1ca41df86e115520b440148b7710c203fc1f6821d16e2114423f8248803b2dd44b08adf01aa257c0d2810312c22b7c5748ad901aa257c01481a5003a2ddc22880a482070fb45b840a590ca085200ec861003a1bb4052854c81ab03545728adf12c2257c469855e81e30d4c369822881ab040c0ad8b770a7a2b645748c3701aa235c16f82dd05ae0b2c00c86f306a22dc4242822913822dd412c82430be6124c239823f040e01042d08a650b52034c26b40d58206035456c8ae515d2108c5ba813f16ee14f40ad829516ea092c10e80f109122dec55e86ed0a2a049a09fc21f09220562093c8d309921334089c65d049103c629e80f0820703544b0895f0b7e053c55882f481e32dd40b486f507a213bc5b88b790c7a050a06ac0d515ca2b7c4b0895f05a2157a06ac13f0a522ddc56c8ae515d22b7c61b896112be108c5bd80d516ee14f410e40d581e205a429e8a9b0c1e03545b885190472006455483f116ea16040b040f18b762dec0b4812716ee14f4554811304b2300c0e48b7116ea0c342f980f1020614f416e83510909040e28382d107ba06140b28103071e03ac02f8595026219cc1f14165830a0c3416d411382d22ddc29e8165059600645b8840f1382166c1868409022629bc1ae416596ee14f45bd8aa90b76141c168811316ee14f41f883090a8500ae4e0859b005504fe294813f16ee0a7429a8b70827f2b9456f896112be0b442af40d5892a2a6c307828704dd02ae05580d50af62dc206ac0ab15ca2b7c4b0895f02ca11845bb853d02d2)) (q (ReplayFast.packedGroup 6 0x2dcc5588b710d7e067c4e0888f00e20e9c0478408812b2a444698b71075a1afc2f989c1010a23ac296823f0986135c2b588490cfe0d3a047c14f010b238c47d8272805700ac0cd853f010a2b84242825904a61c940ae408591a62dd40cd853f16e200ac31e848504b22b4c570825308f2066c5bb8ae115be2b2c5ba8b71065e0e840fe86bf02ea17cc09c8895010a02c41e4808f012a10e4250402b83362b845b9802b02b61c9409040a981522dea038cb710d7e17cc4e0889500e100ae5ba819b0a7e2b2c5708ad316e62b7c5b881590d7e17cc4e08895033e118c0158123045e0964239419f96e227042f98c090c7a05d41e44159892609640d040d982b20e4c13a8d8301b1066e5bd8b7513fa05aa0cbc5ff1006159a0c8c9c1037d063e4e0806306c103c654980f108ed00ae12185f313820074582802b0305044e3cb8b270cba05f2036c06d11a61e5c5938aa9022505960d2843c825f17cc097401b99f600dc5b881650af2349c692801b0d6e0a920c0c6ef10d207920a6c80307520cac36141459b52121c3a4848c825f00740c7412190d2057203ec11f05a201f2087c185149a13540c240f1939206c2055c191024101c6231812280a702ac6ec8cfb16e237b430b80f100a601c2028cb7304a60142085c0e9041901960a9876a801f019400741098c4a1bea06ecd9519f6360c03b80ae80073d9c5bc8f7700062dea060cf7716f63bfc7b380c116f102be2b984ff015d033e084897a818304747798f07000501962f4851105e1000e20f81ed0ca210a410e82071f123e2c09e846914a207fc001822080772dec15480c100ca00ea060c5990552053a057ccfb16e215cc26d80d5033601cc19340a19eda07a2040c66316e501c619380d480772dec4558b7b04122dec55a819e80732d341764037817a00e2019cb290c1100560a78384801b2dec4fe816b037a0034126803d09bd003608581bd0f2e00545bd8b27001a2de4581832308aa00f45bb84230a02173c13184df073a07f45b988d704b201c4549843d08ca0f4a006cb7b13fa05ac0858b7b164e27f400a879706ee37940de823902b6383c01e850116ee3c9c5b98d11073a137c012823504c2096412a80db1d363bac21e81ad160a13d406084551dfe360c21180ab03fa12a446982ab01be0e341c38f990366008c01b81c70d42182c0068133051a083c18181ed03a23ddc3cb821b0ca205347b3401582161e5c0de801516f627f455488d3160a05ac22a8b77007a108c26f850106d209640e48b72802b2dec00a89fd02d5005646b810b0f2e06f411c815b1c1e00f45a38b41187e14045bb8b731a22137c1a9825904aa2dec5938aa902fa10f400a8033007602040de8015007a2ddc2808b7302b60d4c26f825916f600cc3cb817d087a2aa446b82cd02f213241b1408183c209240a284c91dd62c1422a8423079a07f41c6846d006e05347b38dcf015d00ee3cb8aa9164e235c01d8797087a05f45548b7711ae0b340bc84c906c500ee1148248802b042c3cb81bd007a14045b98b7709be09645bd817d087a2aa45938d1102b630fc5a08b4711ae08e47078015037a042c01e8b7709be09643cb8b7b02fa14045b98aa9164e30fc5a08b4711ae08e40ad803b05960e2c040810b16ee0e2c01d8aa9037a00f42808b7316822d1c11c8b05019e115409784230d09020658280cf08aa108c1b18311057e03e406e81310172043c0c08529093a16ec0cb827304160204050401584b6078412481451dd62c141148455084607ac1018015029a3d9c6e780af955205c477f82471d5e0ddc6f2802501b63a6c0d68415051a1064793841f0452360c05580df0046182c0ec830303da0854582845512c2135c4558dd90d420624779825d0a963dac0f480af040a04f40ff83351f3229b4485808d012d06ce2808d111b0602ac0d941eb96f230fc16486d115260cf4582848b16ee00f43cb801f15a214a424981450b7611b425082030b2e0a7c49741b39b9e37620a6ca9308ca053423783e882e327440f5416b960a1e5c59381b28183042c4fe8b051532115459382130a520bc4469859d01822d1c5a084a102d616c2060ca99018104d65908558825f0afc2d8410b837a042c0ad8b7709de08ea04bcaa90b7e053c4348096821705c429e8b76806f3c4c78a8037136e25ac09a812f1536042a0b8c8d3037a08e40ad8171003a1e5c5bb832f0b02007a12ecf070c0e3bfa12dc39702261aaa0e4c4cd0391036606c8616849f3e6419a423b8a7a0d4a114c8d304e1089e1c582c7070505c60de82bb16e504fe0b8813e83b7076c35c421b8852086a112c1ff0279088e2148f768443152c19a8f6b015d08467b58210843f3abc1b68414843b107c0f684250ca2086e1038f91027a0cd40ff421787fa3e3a0f4c1e91f0508562aa8426842315547c1420f9e16107206dc0db0815002e005840a841b036c14c42079f8610aa102cfc3080507fe7e1840083fb0e3c2a383cc83c310f40f04153933e054a0bacbf302e907ee29d821c836306c45bb419f833e2dea0c8c4970321036606680d88107058c04140cd817e03320facaa90a1d04fe09f860283133a6c0c441eb89c212ca028c09900a104de3da82a682373ddc5bd8eff08ea0fdc09b8f6b1efa02bc19a829b027a0a041948f8d058a3e247c5811b07f507961f386ea83b3) (ReplayFast.packedGroup 6 0x8c30586370daa0ddc6f28bc70a2e2dc402081b11392006c5bc8f670516360c0008ea3031204ac08e85f3083e07b47bb804d0186194468982231dd6041c08d8327030d01360078aa911a600ac00181d7178e2dd428b8b71022600ec1ee825309760de41f281230d0213ca00dc6ef1552234c549801b028211ec5fe867480832dec001800f00562dd40eb8b7100da2dca019c00316f60fd4013802b16ea2dc456f8add15a6075c0ee81df0a2e29fc2fc8b73022610dc207811f0dda1454020402796ea2dec4fe816a80372c0c00d400380062dd45bd803d13fa05aa001c00309ea2dd2001c02b16ea2ddc0298b7300062dec5828455084600ca001cb7116ea014c5b98d13001e0db47578e0f1d3633ec05e804d0516360c05f80df041a06b420a8f991562234c1d68eff160a37940d583770c1618dc36a8b7b07ea27f422a816b1e4e25845a3814f004e2a245488dcf1bb21a847518189025604740018dcf1b062dd4015851719f62dc406e80d504a6349c69284bb0b85014e007804d16ea2dc4015851716f627f41fa85350b7e2ac446983ad160a17cc43480630dde2c9c0b58305029e2d1c0ad8a890cb62a442ef400383ce0f8477a8f07000501360b48b710056145c5ba8b050be62dec4fe86ef164e05ac32d8a6d100620041ae403396f627f40fc86b30b1d006e37c837901e1003e5ba81bd0056006c5ba81d7160a145c00789591652134a007c02b003607540e9851716ee13ac5e2839d16f627f4007802b003607540e98b7116ea2ddc2758bc50be62704026805316e200ac5ba801b03aa074c5bb84eb009a14d45e28b050be62704260808f0b0e060a007cb73013a116c0bb803309d200f400740538b4208fc2c3808e809b2dc45ba8b77010a019a00dc01b16ea13d40158b7709562f1c142404b874a0b6200dc02b08962dec015851716ee144c5ba8b050056145c5bd8b2713fa2bbc4af8961084605ac7938b771c1e3a6c6f28cfb017a0ddc06d81ad16e20eb455580a9168e053c775801b16f62c9c3778aab07aa2dd40b58b4701522dc41d68b050be6270401585170a6a21a4025810f0a6e14842d081370791006e5b98d130dee12b44698f9900de09cc1758d83152202fc0268dcf01be06ac0ae801b01ba014c305808710b2079c751810306d619ec0c6841b01810146065836b10b21dba026cb7316ea2c145b885f3138200ac28b805104a606a427584bb025a170c08083c8803733ec05e803701be06ac3058d9516ea3a6c07f8ea305161a846c180770035012e434804d00c900ce025808e805700cc5a6803316e201545ba802b01262dea019c03316e9023e5bb839d0a61021e1b6833a806700cc4fe8b7a810b27f45bd404d8f2e14d40ab84370c022b543f8403396e22ddc0198541007a2ac41c0871d0e460132036c86900d901ce0668dec809b17cc4e0845d0099019e29a85f3138211742a0803d009a019c0348ab10c310106469816b14da0102024cab10be62c140c7403380662ac44698b71010a00cc5b88b7b00e62ac42f98b050092063a042cb730c8e12143cb86c304a62dec0be8b270dde14840a687ff100a04343cb817d11a60eb4582816b00822d1c5488a6b170e021c08a86350b4901ce361806c8093056c024406d8f2e16fc55888d3075a01b41338521087a04340e7831f13aa19c42d083c30f0e177a037caab04fe0422019c06f00561e5c019403f96f62aac59380a90dde134401f406f80560214037864716e62dc45828b7b0d861bbc593806301522aac03985a3029e16cc01fc03f014902167078e9b19f602f4037803701be08340d68d9516ee02140158b711bca008c3cb86c30c16040c5bd86ef164e05f40ae8aab015202543878145064e2dcc6898d8306e608c47518105031a19a40478f9914fe175437b409596f60aa459386ef0f2e163c0ae8aab00ca1c740a783d50b4216cc31280f701ca03d430880a314d62432037c15b0092383c74d8cfb017a2dc45bb815b02be2dcc28f8d11027e037c10681ad073a02140158de500460ddc3cb86c30c16040c5bd80650dde059403785b301a2360c0d780cd0d423a8c082818d012a3444707867b03ce373c0574095811e3e6416b89c109e6092c211819e811f04ac75181051dfe3c9c08e80031e0e3bac779408596ee021401e854111a60bba042cb711382023c5b881690f2e2c0c549863d0109023e3cb8b711606009c54987250c7a02161bc84430bd901ce5bd858f01e61152032c79716f62c9c05480e080bf01cc01fc797030100ae0158b4d033500ae01f8b7116ea066c29f802b0c8e2dcc56f86bf111e14d421b84bc807f00fc015819b15c22b7c565853f16ea01942488169010a2dc435f8895138217cc0cf818500e2017c098828e810b1a2c5b9406596f22dc40978b74807f2dd40cd8adf007e00ac29f864716e602145658b4702b61c945b883ad032217cc4e085a10b6614b411f8485109209641b78064810b00ac0cd853f0c8e2dcc5ba803f15be05bc5b98b710322067c08b403f83362ddc197802b0a222d1c5698add15c22b7c565853f16ea191c5b9809516ee191c5b9832f0a222dc41ce86bf0be6270444a888f16f6023c392816702c62aac04285db049600fc169856e811f2dc435f888f1382191c5b9819f00e20e9c2048aab011d025605887251562025428740b18c8e))) (q (q (ReplayFast.packedGroup 6 0x2dcc01d402196ee003c0eb852304560804469800d0d162dcc03685bf048a00bc5588273002e00845658ae1003e00d40068ab1001e075c03682450b7e032403e403580de01fc5bc831107b215c42d681f1047a149427c892c80432ac400b85ab036a2a0c573801e801f003c0b08b7a801f003c391871d00d22dea007cb77160a003c199845516f5003e00688d31562023437d8d83009209cc5498f6716f22a5c5488e0f16ee08e404384f5008a365401b80eb0046182c1b68eaf004210546f28f2707423bfc775879706ee0d8c74d81d900a6107c0078f891f16119c5bd8f7702ba1bbc527886b00a2070401a8066801f234c0068ab1011a09cc5498f671e4e13d477f836d1d5e021c01b8021082a3bac7078b77047201146ca80eb0046182c1d0836303b2014c20f8e9b0b0a0e3c37d8d8300922a5c5488de5160a03f43cb8377011e2d1c03b806b06063de40f686ef164e16640428d130a963c1c1d181f70c2e131c02f848719fa03142f9800f0b4a0f9c12c808b0acd023e2fb8b7a8117027c073407780a2304404540499b2a01dc0248696811b00345bb8239010e13d4022879702d204940ae4037806e051c024ccfd0092344a022c51d00b607e4027832d008a174a045c05101961b8c3b585b70585021e0068239010e1c9414b8b730075021e0068b730b322dea03fc5bf0ad609ac05a80fa80e32c142ba85bf0f3e03ec04086b10c66209c29480b900e101be144806f0e4a16aa037c9f315620a24017830a80d71b74035406184262ddc0348b0500c2115403782d7098101f61ba817080cb0194189854a80e7004c0df40718166029c3e640658ac2078c1fb40638d9a13ea02fc07309fe131a01ac15103ed00263038b73165e1bbc2ff81970afe0c6a000c05f006a2dd4582800916f600045bb82cb02fe115202fc03500fa00f45ba8b0500122dec0008b770596017c260845480bf2dc45b98b750002002401a807d168e2d0453f8a7d16f605a458285f3092a018c22a895f16ea1e5c55485bf10d2017c377809700e20654400814b00ca177a03ecb7516f627f40b54075811e03aa01ac07516f200045b8800916ee14e4165816907a200d444e8b75003a1afa03acb75025e2dc2004cb75001201d40b08b7a80eb00245b8800105d217345b9406b883e01aa034cb050a521152032c787024501560d3819c809b0134189805480b30284111807d010e01947bb8216801301645828b7b13fa00245b9800108aa05ac01e830e80b300245b982e9000101060558356801f2c9c4fe80d307d604440674009801e2dec5bb80090a8e257c4b08014801f2ddc004854700822dec4fe8593011500265b889c100822c145bd8aab0002003c4388b1f001201a4188842306c5003e5b8807f001e257c4b085350979003e03f8b710082184c03a8b0516f62aac2f98001075a14d4007808b11fe23bc22e862700b2134c34f810f162a04ec13e407f96e201fc3138b7716f627f45558001011a257c211814f06c6234c28788f9098502365b8807f0c4e022e5bd89fd001e0fd40a781f480ff2dc44e0807f00022ddc04582c10981019e18181ed1dd60db432883a304463c1c033854b027a0ad404381fe811701fc4b0895f029e2dec55585bf16f6000427988d30d1e10240e7407f96e2270403f40858422088c033813d012a07fa035c303084a07b4033865100d501fe5b88613000217cc5828107030a23fc02c40718aba1d9a035c085044901a64fe8b47163e2bd2020c07100d200745bd8b770a7a02bc197821316e210dc045811316e210dc5bd821300d6048c03f804081172ddc5bd800116e218a41b18311073a024a03fc0e316e101a600e8b7b00e2044c034853d16ed01a65b8843716f621a455585f300022ddc197808d0c520ac41b18311073a01fc04986770bf601a438e835f08d6097c04b81bb02b62de4098818b0936090c2fe85a7047e270c0a482fd01160bfc2b5408d96e227045b88b7b00020ba443485bf013a10dc37785f3015a2ddc5bd8aab16e217cc048808d0146053c53d80a8815b2c1405640af964e1832054c8ab094902762188b7a812b021c7bb82b480e301c429e8b76811b2dc434d85b300b202343b9407180e2075c5bd800116e2189c3148b77065e0d8c188839d012901c65bb807100020b04142407196e20074000807116e216fc00e85f316f600043d282650d7e270447288ef11fe0ab4105407180e21a6435f89c1013901c65b88b7b0a6a0fd425e8070814700041608284813b23fc02c40938126047a04ac5bf155601b4242824d060d024e168852680db0964432848480d72dc4425836680cb0194036813c80bf01ac02f408f828e00940aa40879f26093a042cf91049d01f67b583fe80db3e641bd40679f32081a032cf9903450156093820e80a70a34107404d824e106a001c00301b10106158807c80670cbc0ed402b90be1b0a013c9d30269000e00181428037369c6d481c50395003e0008b7111fa1afa001c13f006d00060008b75037900065b8802b16ea000c000800f03ae2ca428b8801178e2ac437184790ace096430285f3027213b407c84bb029e12f406b85bd0ed9003e000800f16ea2dc446980b70321000601380331e4e2dec0078aa91f32000c56f8acb15ba2b4c01584f106da3abc7078e9b19f602f46e7810b035a10545ba81d701d2) (ReplayFast.packedGroup 5 0x2c140018239001a075c345802f048a08b45b98259004e2dec55586e500ae15dc1c282b30bc216e45a08153039a12f2001c00d0006001c37188010f2e001411c8b7700162dcc5bd8aab02fa27f459381250fea0f54392804b0b8200b2005c003000e044c5bd4007800a001c3908b4d02e60e145bd400796ee0014006823904560a5c392816302f2001c13182d309d201b45bd89fd007d001e5b9805b05a6013a001c8d3001a000c3cb80070e42217c0ae4007800e00340018797047225844af814f0016058c092815c8017001c5bb800512be00344b0814f1b2a000c1bb8de50016383c27a82611d3606b4211826305a612a41c3838d1dd60aac793839d1dfe13ac00780230c16040c008800712be00344b0814f00061e5c090401196e6344c07e8099028e373c25386170266014c5bd8aab0c3627f400a86ef00c209cc7b383b116822d1c6c18a91083e0d141a6869700a2017418181ed010a152c783805503ce00442b98cfd0036031412b83ae801f373c0764007960a11545bd4003800a2ddc00180070982123c5bd400780062d343678b7a8007003c77f8eeb000e3a6c002823916ee00346ca8e0f005e16ac115872502c605e400c84c105a613ac79384a900b613a403c838d070e2dcc688822d00da08dc5bd8f771b9e031c05d814700ea094455583850c3600a40f78cfd1a4a2d045a38b791ece182c2a78003002d0066582845516f5005e0e38103026601ac16185890a19003e4ac800f0f3e00e45bd400f96ee16ac115816302f200145bb800f095a0b4c02d400f800a01cc00685ab0e4a2dcc5bd8aab13fa06dc28b806d011200c2003c261000b2ddc007832f001a001c002885f0f221c840ae4007800a1c8400b800d16ee08e4007800511a605a40038721156214ac5b985750de216fc0eb823304b20a240388b05003a2de418883f101060664019809b0b5a15f40b6823d136e13f200bcb4d070a2dea003c7211562075c348823316e609642df857513a212fc16784cb0102029c45480b31062209c2e380b9160a1f32002c00f04722ddc3cb803711a600143928245024a13bc00e801e800b00843cb800d02ba00345588b77001e08e401b88d3003209cc54d8017006a03f401083771bca383c7578d9504b221a4015886b10b2304409280630d9a344c0ee84e309de373c012814700ea00a40028337043e1a941d082271d360db437d8a9315222a5c0fb8d831ece070c34b8f270d26141c1c780431dd60f045828051009a0e8c0bd841f0cda369c0f6857303ce0f841fc806500b20fec00383f719fa3bfc2f98218803300d45bb800f02d200640dc403789e20ce201ac00d0042)) (q (ReplayFast.packedGroup 3 0xc1978005073a08e400682450a4608b412c8007095212640948b7b15562c9c25786ef0b82146c04f83bd017603bc057840d05620292003c00716ee08e411682590a460df400682450006002c120832f000a234c1ce8511046e094400e8b0504c6004c24c8b7b00f6026c19885ad155627f40b680470a4a15f418082f70326128c27b82b90081001e11c822d04b20034122800716f62aac0048b250dde27f4052400796ee08e411682590a460df4006824500060cbc00288d30d1625645b98007160a009c03985b309322dec1988aab070a07cc2be827302320af2005c003000a112c5bc88d3048a0df430d8b7a800f) (ReplayFast.packedGroup 1 0x5ba8001000600f45bd89fd02d5000e0038003000a2dec0fd83b2800f000c002844b16ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000420a000008080000000000000000040009000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000420a000008080000000000000000040009000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000420a000008080000000000000000040009000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 84, 87, 102, 175, 183, 205, 207, 213, 218, 235, 243] 0x808000420a000008080000000000000000040009000000810200004000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
