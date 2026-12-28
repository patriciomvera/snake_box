import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be33c4784f)) (.fork (leaf 0x1da1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c48821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e639c728e3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x72064)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc05792f0)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc31853) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744a815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1da3ac728e3)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x18628c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xcf597242)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c48851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16625c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1f22e45a839) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23646b859)) (.fork (leaf 0x1021f43a86d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc758730c)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1762b4558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11b806)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x132834))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc53837) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x102169) (leaf 0xd65a5348)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227448821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc3d802fe)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb355f2bc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x13623445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xd2d9e33a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x16a2744a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1de39c678c7)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043f87d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x420740c815)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744681d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xcb58f240)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x87)) (.fork (leaf 0x1d62ec5582b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023846f8a1)) (.fork (leaf 0x10f18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12581a)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3582f) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14224447889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e42c839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11e88c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc29833) (leaf 0x129822))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1131a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xb155b2b4)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd159b244)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d2394718a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459833) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x107163) (leaf 0x120890)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023fc7c881)) (.fork (leaf 0x1762b45582b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb956b236)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2dc53897) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141852))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd85a9248)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d639c71863)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da394568a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23646b859)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1101b1) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11f88e)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ba3646a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722c454889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb5563234)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd4da2246)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1f63ac6d8cb)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcd593242)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5702e)) (.fork (leaf 0x1da2b44682d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239454869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11d80a)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2023846c8d1)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x11018f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43a859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x79072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276))) (.fork (.fork (leaf 0x10815f) (leaf 0xc157b2f4)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635c69853)) (.fork (leaf 0xf61cc31833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10d1a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de3ac738e3)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1161ed)) (.fork (leaf 0x17e2844f897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122894)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1101d1)) (.fork (leaf 0x10716f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1a626c49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2ec5a8b3)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc8589310)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb8569236)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x124898)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x16228448889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822e45a899) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x3603c0600b115c2b054030) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc4d82302)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a452889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb4561234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13623c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x114a27)) (.fork (leaf 0x13e25c4781f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x123896)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 120, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f636c6985b)) (.fork (leaf 0x2022043e841) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x121812)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4f01e)) (.fork (leaf 0x1da2c45688d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbd5732e4)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023846e8d1)) (.fork (leaf 0x11718d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xdb5af24a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc357f23c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61ec39833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1d239c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb255d2b8)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde19c17827)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd1d9c336)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2644a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3946a8c5)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2544681d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xca58d240)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x103175) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x85)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xba56d236)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xba16c2a853)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xd95ab248)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c629c51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c718a3)) (.fork (leaf 0x13625449883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c64859)) (.fork (leaf 0x104a07) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc6d8623e)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x10ea1b)) (.fork (leaf 0x1d22e454889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13225c4a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6565234)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba15426845)) (.fork (leaf 0x17e2e45b837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xd5da4246)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635c69893)) (.fork (leaf 0xf61dc39833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14624c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2d459895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xce595242)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5b036)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b62744d893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xbf57723a)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x202384688a1)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ce394718c3)) (.fork (leaf 0x10d18f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43a869) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1762744d81b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc0d7a2f2)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14227c4d88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x122814)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x10116f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102139) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e63ac71863)) (.fork (leaf 0x16626c49883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a85d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744a81d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc7d8830e)) (leaf 0x1181c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb7d68236)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc4b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x124818)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a224446889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11620c05803)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x10d19b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc4581300)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea35469895)) (.fork (leaf 0x1e61cc29833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622a452889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11a804)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1141dd)) (.fork (leaf 0x19623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x123816)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0xf61d439833) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043e871) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xcbd9031e)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4e01c)) (.fork (leaf 0x1622b45288d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbcd722e2)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023846e8d9)) (.fork (leaf 0x11318d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x16e29c4b837) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12589a)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744c821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc2d7e23c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e61ec39853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3a473867)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23746a89d)) (.fork (leaf 0x19226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd1d9c244)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13a2644a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc9d8c240)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x102175) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5)) (.fork (leaf 0x1d62b45588b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c72869)) (.fork (leaf 0x1722844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc53837) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd8daa248)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639c718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722d454839) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102a03) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12222408809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc658523e)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b235462855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109145) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d22c454889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb5d64234)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6789f)) (.fork (leaf 0x19626c45883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd55a3246)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722d4598a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xcdd94242)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1762744d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11d88a)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846c8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce39471863)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43a839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1101a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3a473867)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd0d9a244)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x120810)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0x107147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb8d6a236)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2cc53837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xd7da8248)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x10e1b1) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2744d895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11f80e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0x102145) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd45a1246)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a25449815) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1de3ac678cb)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x121892)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5602c)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4e89b) (leaf 0x125643274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbdd742e6)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023846e8a1)) (.fork (leaf 0x13e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc35863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f899) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdbdb024a)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc35867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc54839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b448831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc357f2fc)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe618c29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb2d5e2ba)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x11e23445883) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xd259d338)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 5 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae35469853)) (.fork (leaf 0xee1d439863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2644a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1be35c678c7)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xcad8e240)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x108175) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbbd702de)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x116a2b)) (.fork (leaf 0x10e18d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x107151) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2dc4b837) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4e891) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xd9dac248)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e234467851)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722d44c839) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d875) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744a88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xc758723e)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x110a1f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb6d66234)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd5da4346)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1d239c728e3)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xced96242)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbfd782ee)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f891) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21a41f4c89104890f9e2de8a7287c30a2411f408181021b2a1efca7d08f2024410243c988f211ec37e405994fa2a1422a805904090f0608b811904850efe50f8a0f08b90ef6414882d04810b3e29f82cf06ca29ca100ca7f10ca080443443bb88ce1b2a1dcca73075e0dbc11f824f05490bd61d482f185ea0bc411f43af94e60dbc1d6c07f01b50ea614582d0874f29cc1b7808501b50e9617d82f9047d0e667898f2285970b2c6b74397859635b21cac2cb1ad50e461658d68871f0b2c6b3427984f232021c6c27918fd0e2e13c8c7c871309e463d438784f231e2157c2af18e50e161578c7087070abc637437d855e31b21bcc2af18d50ace1598c5486eb0acc629436d856631421acc2b3189d0d1e1598c4c867f002c622433785822fb219ac2c117d50cc61608be8865f0b045f3432385622f2a15bc2b717750c1e15b8bb885730ae45d642c385722eaa150cb9d05860a845c742ef85862e2a176ca710a010b7653684ec85b329b4275426394de098a12aca6b04a9053e535814e829b29ac0a6408794d6021a167c5430a7e0b3a16bc79915010b461af834c859f29cc01f80da859b096429a88330a510b2e6b180011ac9071e0e38a78859301fc03c402b854a00ac15642c794ee1a0c580868085772f0c5e282b58a8229ea159cc4904b6312a157cc6718d205a653c8169150509ee62b8ac918b109e663a826b18ed09d661a8c33180e2b1460440e981d2307a005c00b185e307c13b800b057e0b04617827517ba2fb45ff800b05820ac461782751862305460b8c0718122fec5f582c717b509de5f88ac317e509d660f8bd315722f52005c2c904f20b045f782bf17c20aec5e882b717820ad413b827b055e0acc13a800b1e423c7c5a8400b80162d7a13ac27516d90ace1598b76855f0abc5c2427b84f62e5213bc27717490ad615a8bb284f30b0415f82b1056e0ae46018c0517e22fcc5f68bdd17be2f4c5e68bbb175a0b2c1508279171a2e3c5c48b7d02e22dea165cb9d172e03ea164c2c1057e0ac460c8c1b180e30241628bff17da2f7c163cbcb17862ad45e242c59812301c5f88abf17e50b0e1618b79048e2dea161c27916f90b065f1826917c90afe15882bb179d0ac615f82c105620a8413c8b9f17422e645c68b8f17122df40b78b7a85830ae45d742bf856e2ef215dc2bb05720ad45d842bb856e2efa15ccba700062ea215bcbb504b22eda15ac27705622e8a13bc27b04ee2e4a13dc2af04f62e0a157c2b3055e2dd2159c2b3056a3c7c78e8b4e856b002c5ae42b384ea2daa158c27705422e4213bc27b04ee2e0213dc2af04f62dca157c2af05623c7478d8b4c8563002c5ad42af84ea2da2150c27704f22dfa13bc27b04ee2dc213dc27b05423c6c78c8b4a8543002c5ac427b84ea2d9a13cc27716de09e413d8f171e2a2d1a13dc00b16a909e613a8b6284ef09dc13c8f191e2e2d2213cc00b16ad09de5b2827594de2d82005ca6b16a500260048aff001509ce0048afd001509c60048afb001509be0048af9001509b60048af30015001e0048adb001500160028aa1000d09ae0028a9f000d09a60028a9d000d000e0028a9b000d00060008a990005096e0008a97000509660008a950005091e0008a93000509165388a6d1519090e5378a6b151509065368a71151108fe5358a6f150d08f60058a69001108ee532800a847328f4005423793c6002a11ac9d9001508964eb800a844723e4005422191ea002a10dc7cb000d083e3e4800684071f1c00342018f8a001a0ffc7c3000d07f63e0800683f71efc00341f78f7a001a0fac785001507ce3bf800a83e31df400541ef8cba001a0f6c65b000d079632c800683c7195c00341df8caa001a0ddc64f000d06e63258006836f187400141b58ad6001a0d2c567000d068628e80028337145c00341898a26001a0c3c511000d05ee287800682f3142c00341778a12001a0bac507000d05ce26b800282e31344001416f899e000a0b6c007099a00120b5c007099600120b3c007099200120a9c007098a00120a2c007098600120a1c003098200020a0c003097e000209fc003097a000209ec0030976000209dc0030972000209cc003096e000209bc009096a002a09ac0090966002a099c0090962002a098c4ad001104be25480088253129400441258942002208ac48900110416243800881fb120c00440e58852002206bc38d0011035613d800481a709e400240d184ee0012067c275000903261398004818f09c400240c584de0012061c26d000903061358004817f091c00040a7848a0002052c2430001028e11f8000814308f4000409f846e002204ec17b0009026e0bc8004813305dc002409782ea001204ac171000901de0a0800080eb04f4000407382720002038c0a7000901be052800480db028c002406981420012033c09f0009019604e800480c7026c00240618132001202fc0970009017604a800480b701dc000405980ea000202bc071000101560368000808f01a4002404380ce0012017c065000900ae031800480530184002402780be0012012c05d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1b4222cca8508ba2bc422c447d88fa0442054c269015116a622e8a8488ab1154542445f88be2a121e1c3c31505169e3678a7a8b4b1b3453d45a38da629ea2d0c6fd14f9001e00387868b3f1a1453b4313862629fa2cdc0010f1d166649c8a8084e309c451f44a7800a1f3a139c273094d037e06f8a728b2f16d4539457184d215c22cac86714fd164e00082488b2321a453f457984b6051a18ac31514fd0c5e18b8a7e86370c6c53f4319863229fa2bac25900f1036606c8a7281c7038c539457381b629ca2b7c0dd14e503860708a728adb091c01641cd839a29e213ec00504f90f161e28a8287970f2c541417d84d605f20e4c1c914f106be0d78a7680d7000c03541ab835629da0d8c1b114ed06ce0d98a768ad705a453886408ad3096c30f4209841229f2105c20b14f9081e1038a7c841b083453e456792762a022b2c93d1501158e3418a768ac319f453b455f927e2a022aec27314c5156e5008a848a5f0024533452993f22a1222bc6cb14f50f5649a8a80879f27fc542436d93f62a12198c45715090ae612c852884ef0f3c1ea8a8e81630db40588c3d186a30cc13b80b1187a09d46198c35187e17d460f8c23181a0ae45f8858317e509de539811e816314bc1988c1f04ee156c29780b10572303c5fa832f09d60aec18382c30a1e0bbc5c38aa71711156e2978a731812303405882b884ef301c6068277057102c65f880b117e5124e71284931c4d06b60d68a768ab302ec05c823e8a9b29cc3a9853f07f9151653c818b02be071a2a1ca7902b207540e8454194e602bc08e80dc8a1f143c5cd43318662309a25dc4bb1dcd14de25d8ee48a5f0cc461442bb85762f1a275c4eb17ad14ae01d8047054d149e53d853d0a4b29ec38486ce8a4734343868d0e8a4329ec383862d0da5147e71288931c4d032615280c9054d147600282428a3735241198d468a33346c68e8d0d1a1e340456c8cf88a2f1bdc53e451586962af41aa451394e6036c55d80d88a23162c39f44ef8ea21d0226ec16507950fe64dc84d8839f073c53c43c7846629e420c8051038d0cfe0b08a78866b0d44571834a864f223c4458a90864720ac41782c587f22a12160c41503060fda15fca5d09dd08ce1198a7885670c9c4498a7e856319b43378240855f0f1c541427b848e137213cca7b0da62c6c36740e995060f2c1e180c70f76098a073ca7b141a02f631586ca801709ec2888279055e0adc63282b3066a0c8c00582b1057e0b046228c33188e2fc416280e717e62fc461a8c3317862f1405e859514e5039e5e58bdf01d22fc46198bd301cd03a65f68bdb17d6300460a80e918550c8e1918bfb067e09d46084335867e09d419a8c15185a002c62345118a02323a13dcca319421444648827b1925144615b8c61070a0e341bac50119190ade1ba8511066230b415b8335182d14466218331184e307c6208c35158e30ca198c2b71826304416282b985422fda15bc2a106462ff2150c3310a22144c15b82b90a1e0a82289c2bb179114462758bd88a1f2e5c0298b988a1b35540038d568a17363c0028d908a1336741478d9e870339541c08e568a0f141c5408eb713823ae2283ca771d6e101c75c44bb95023b8c25d8ee08a073c0c1398f04866f3c2c0048f0c866b0c8c600833709d60afc5ee4323866a140c15d83228a0713ac5ed42bb978629ec5e282bb010a29ca280cc830ce2321227fcd810f76360a102c20514f913de53d8a0d09eb18cc36544f382b607540e744ed94f2076402281ca89d72f4c0498bd489d337346f08de31ba637546e38aeb1b7d138612282690485136e4e489b5135513664d68b37134d135e29c86d489ab1b4453d44d38c661b42268c8190489133e4dc89aa899b0d9426444cb906e14cc29444c98faa1f6c1a643d39d360f4c74e44c7950224ec596893c898b218c53f44c38d9229ea10bc2eb05c2090a109c21704262a3a260c4bb1501116e22d8a84897f242c4868240897b19fc53b44bb943a29ea25cc3c10072037225bca0b150112d6061824289671d4c3a8875714e629dc01e80dc896300f453b44af82c60812256c7d30fb20902029c05314f112ae1d183a1047d12a64328a7e894b24dc54043cd879a2b341e344a394fa057410c8206888729f4229844304091286686821f1a1d127e29985b4893b1d643a0449391462274122448f95960732245ccbf19a912264368a7e890f221c5868884890b29e40e88acd039509be765826f1d99120e314824088ff08bc089447d956e043223dc34f15da0d2a23bcdf71c1911c6730826d1cc51146776845088db0e4c22a442795de1172133c42704cd119e2c08a570e8910be2178ef688a310bc77a44418cce29544d6443f8ae614a221cca25152110c644f8a90885f3bc41388ef2885b1ae435b8240884b210c212442b9496299a214c74316561d22212c841048107460e88a78836b06d40ef8244884728845138a9088431ec4402441f910a2cf443f441d9a1a085468743ed87da29fa209c2710915024e049855b14f9104622c8a84850b0a1413f823e881f1eac4064085810a150c53f440994f2059420681c687c30a441f041fb90fa07ec441440182ca0f0a0e5c1cb14f10ff62dc8a7287f70e4c1fcc47908a90fd646a88df15210fa644683e887e7230c45f8a9087e30d941a683ef85fa0bfc11f43ed8402) (ReplayFast.packedGroup 6 0x78e0f184d48d871c2c54846c19c3a38c203dc07b0ae91af66b882531ae5013e02786468d7719e41f488828cf32c342a786788d730d841a646b78e1216920c3c561030e158a356ce830d573a4c751469986f61452159c2b304851a5e760841b1d851a5628784eb085e17241ba845107191a4e38482448d0b1c242b8468386a22b9c1a6468199d6340233fc535057119f638485a08cf71c242a785a08cf30fa412287ab110d19d629882b885af154c15c41ff848a086c0ff83d4834b115c0d284d4816b207c40d8a90816702cc05a823e84a70b5c1298a7e89a3134438d871f0ce9134638b871f0e421c6c2688a908ceb2074122467380da019c0704671939226cc4d7420b84122b2c1054663816602d431a452f93a214ba32fca77019218a40d7465d8f221e942cd465b8cca198412046598ce619d4252439f92462a141cf8a828caf05842bc465582fe15e2101c56504061292329c6310b4919463a886670e95193e0c18a770ea219a43a4464d856a29ca247c2330e89072e53c848f0395192e33389b9136108b61168231151d192612785928c8f00c405a81810ad919163ab875314e602cc1d7464383d607a411f464184661cfa31fc7670e9a1d1231ec1850e7d18ee11587448c73057c2bc4635873a0e6c11f41ab83562b440d6462983aa076412143cd879a2a0a1fcc66707f1188e5428a0b12120db2310c033031a15b214dc58505710a6614c829b047d187e487891104811876487861b8f62166a071ca7301c62acc2b746199cfa3a3a1c8ce711c9a0e4230bce291c75185627f8e1a8c27380470d460f9c0238522e3cdd91bdd0c1e1838dc28b8b36bc6e1450d9b5e3722284c50d0a11170e6898d268b83344c69645bd89c233f22ddcce719f916e66738d02897312e466a4347868e32c22dbcc97196116d61a38caa8b67325c655451b8a16171c715450b89fe171470b44ff89fe170c70144ff871e17046f8438f86fa146c6ed437d860e142c6e2430789fe0c1c1be838f1af113fe27f8db0860f16cc18385bd1a7d16ce28085bb1a51140627785b91a2913be27085b719fd138627085b519d1138625c85b319ad12e61c3850119810e1e1a3838719590b2612c8013074a0b221a3c379068e3262142c183031e13bc53b404d803a006c53980af097100b6007800d048e0134142802c85c30bac40b882105c213822e8ca5f0eed141e52f87248a0b297c34c450394be191a25dca5f0a09126e52f882488d7126c23542578936095a0a8c49b02a1022624d808885430a842e842c38542308c161850718750de615083790a063092137c26f0975172e13785ca8a1f143c2e5460d9d323aa2304ce971d51181e74c8ea68c0b3a5c75346039cee3a22300ce771d0d17fe72283968bfb388c71b45fb9c4238da2fcce231c6917de7108e348be737dc70745f19bf238322f7cdcf1bc917b66e88de48bd3373c6f345e79ba2379a2f2c38b1b750b2e69982ca8bc734d416545e19a16347a2efcd091a3d17766858d208bb33374679400b801633322e9c00b199517466118378854317441508bf88ba32fd460743379df60cda1c6cef9066d0e1677d8efe86eb3be477f40b1816232d2177c0b11965002e058800b196d0ade1778c9a816317441ba838d070a02c415b8c628ba30bbc64f45cd85de327219bcefd066d10be777842e89773b7c25d45cb9dba12ea29bcedb0a6d172676c853684df3ad4137450f9d6609ba275ceaf0a1d11c675684ea872f394c1cb43959ca20e521c0ce4f08e20e0472d447188e2399a2e3ce130b8b37fc2e1cded0b83375c28dcdc10a1713fc6d6438b9afe0e2a1c4cd7d07110e0e6bd83828a1335dc1be44ff871e14242858d7509fe3612285c50b1b2514262848da08597351416543599a860d62197cd41065d143669e8306871f16f41c7850d1a76146c6a5450d8a1a35622decd250b7734442dcccfb0b6f33942daccd30b6732f4280cca9070f0d1c64a437998720b0a1a3c5070a020e1c1bc8c5b186e0d1a280c501190d141e610850397ea302a15dcb8905750e665c382ba866f0e6419b85031e110cde19b8f1087330e6428385031e0d141e19b8f0e84df09bc76485071d7d09be1378ed28a1f143c76385071d79143e1378ed089d713ac76285071d7513ae1378ece872f0e5c1c08e5e872f11c47354395872a0e0472e439588e239a21c8c391070239621c8c4711cc90e2e1c5839109fe36321c8c50b1b350e2e2848da887130e241c584ff1b150e2e2858d98871314246d3438387060e2427f8d888713142c6cb43838a1236921bec37d070613fc6c343838a1636521bec5091b450b2e165837d0a36354a1bec50d1ac10d661cb83590a3635421acc50d1abd0cbe1ca832f0a36353a197c50d1ab90c1e1c883070a363532183c50d1ab50bbe177838b0162317c1c142ef8a02322a161c2c307120df41ac8c5c8587140464442bb865e13ac15d830705860bbc28744e78c6a29ea25ac4e7007e29ca124c9110c561aac2b440dd9c960d9c724402b80020ab401584b50491036e539803d01ba036c1518ab1042d051e12d818b02be051a03cc2590156024403c44cb84b2132a25bc24f14fe0b5c25b88668857237447480af06a50026004842a893f29cc2bd849e887f096421f45ab84661dca1fdc3fb15090b362c686a50599117653d86d31612))) (q (ReplayFast.packedGroup 6 0x1cf6025888a823b0e6c08e42d7907a0b5a2a3c817042e208439e43d99d363a741e983d88a5b1a7c29685470571002647280088cc31a8c31386610ad122be24b84c113d6116a12ac25304a9021e04280868b6f17342db45838d3e160a456c7df0fba09021e7ca0f079d22ae51683ce91531a9c1b648a79c820e52271ca7709c61e8a452c62b0ad1228e50c855c913b283c3fdc6a10ff5215e53d885708ad216e42d8a809137137c13d45838a6a09fa088c37b06ad02de05b858314e5043e0878aab0221224e06e8600911f36ac6d9488b815a060401842e985ca0ba45474889870e12e424581dd19490cb6196851f14fd21ee4628a7e90eb38b4439c79b1c7a0e02438c75910cd082e1058a7c90db1ac4357824090d707b4122432d9c4a0cb4713477d986a30cc09047399cf239fc74a860d0a1e10bc39c84510b921df42754869942a1572433c74316521d02174cdd305d23752432c4bf0f26166a172cdd505ca374a431cdd315d6375230bc6170721217e39f8b110e8d182e08f860b14e5217634f85550ce915f62be85310d3e09fa06fc0df14e5216e31989b9094921661de867e90af2c8c261485381a2090a428ca7d19ee148c3d0cd011a2d1ab65398c090f4113ce3cc86ac894313cc53c441d8942107454740a9878202a219fc3c3018e0f2a17cc839107a090213fc83d0aaa0ae213bc33f078d047617c824f04fe1c5208dc11b023a09dc1e045199a3a146467b8d008dff138c13d46ed8dfe1bb412243d987b22a3a154cd0d0e36343a153c2a915ba0a9a055c0ab015a08fa295c0c90a56090a426ce311d463904749839510971e64741484795ba0c5a29dc53b048920d6541840d078520ce042814a90630f6c54148258b1e1634120481d812621f2408c58f0c9920063a884568fff1acc3fdca2d14091f6e53f831b15660c52326c13d02721f6a28bc7690a2d0216042864c8fe729dc1ff81ac8fdb1cc400182428fb71d4432d87408f9f1a9c5078a048f831f0453c41ad807a06b23e6ca0f08ad1f2e04b82ae8f932834502420994fa083455b82088f8f29e40e68aab039d1f161298793062500e6539803906de03823e1c96d094d13de27b8a7a8f8301143dfc22f038d1ee651687b88f7b1d1411981d08f732a0c3c88a7c829729ec0a587b88eaf29cc3a8875714ee00dc2b747b988ae283454047b789ce06c23dac7510eae06ba27bc6a709ed1ece127823e8f5f043402f810889cf139c54047ad9b7e377c6d585c48b0f00f420182a485af161c16b47a9950a1b2441d83ce80cb15cc032856e8f4f283454047a58236047454747a394ee18cc4dc85608f430de4393473d84d6091234ac4970e8d1a163428244891329fc244859487330e6474a860d0efa1a5215bc697194e29e453b8c9303ba0adc6578cc28bff0e6434a40dd81ba17fa1c8c73d01ba0e42238c39908e10e0606e83808b9b1a5c2e645098d7a14221c1c6bd0705140634b82bb0a0234b21c4c6bd0711179635e85e485df1a5c177479f8d2e0ada1a3c2bb0d2e0d1a058c697016113fe15d86bd0d2e13fc70a437d8d2e1af415d837c860f0aec34b86bd060d16f634b82bb0b7913be34b82bb09dd142e15d86bd0d2e142a1c7c2bb0d2e1af41c78dee8b6b0aec34b85b48f3b0aec34b85011a4d12e634b82bb09710e1e34b82bb070d0de634b82bb06f109d634b82bb04e9138634b82bb09c2340a2ecc00b0bb1185634b86bd05761852287c3990a1d09be1cc826e8b970e642e544eb873213aa301c73d0c05180639e8600872b03741ca439781ba391c1cb479b8e7a39ca3ccc73d1ce91e562bd857f04811e460b185788f1f2a0c3c6c16504191e2e28c8ce119d51e264d989b715211c6e38f871b04891e1e53d869b0f0b1c2413c40df81c22a8c06f459f881a05840e344bd94ee167c58c84bc8f07374c1708dd4810b021453d4781850e0a3411f477f950a1acc51685288beb30d42fa8c328efb3a947468e908ef729dc271875d0ac11de674d87311d391dde15d8697194e12e23b9c8dd11791dc621785c908a21ce23b7c49714aa2a1239bc3dd1505174e3a88a7a80171a5c2e9876f194a1d8439b800a8edf0bbc005476183ba324239ece6d073e39ba34bcc571502139c62c439995061a5c53c42bb8e7a0aec25a83988e7b29dc1cc804105751cee1b88a728e733c0419b4737856e02c20fbc1f7041e2212398c97912ee091220dc41b081a26a2394c41b081a26ba393cc35023e30ca392c36106ad06860d08171048119ee33d8a7c8cfb294c4848a04806300c42b642b5856a14fc18c4599950229ec31885a503de16622a5ca7d0a9619f2244cb0709111c8638e8b050ca5154620683f6887f154421f465394f61c1c329471d94f61c1c31884d48e2f29e40b2880d101e014c20d81c683bf115c0ef85a68e2b09842c9437186e2233c53f4711806a15b2387c53508ad023623c846080f7023403d4009944e0022381c2eb05451c0665c81e719751bfe686870f1a1d0b0e65385b2854329ec2d28b170b4d09d6150827505851a3665c868d19751bf674d89791d39077665c81dd19751bee53b862d0d1a158a37cce7f1d211bde6718cea8ddb34343888d0e8dcf16840dd85168013274400446d3883629e2054c08f01511b464048b2f10151b3e6fe8e048d9b01140e446c989022a0a361c7050d85) (q (ReplayFast.packedGroup 6 0x260653d8a1b12ff18cc42b430386060c244a243fd919e1d020bdc17b07f925f61bb835b069d25ee53d853f01cd25e61f488848d0b14fc05eca1b017919e6446867907d21a124a8c4ad0c35253e2aa88c692871abc35884ad10da12fc48c493d86e223141a7461b8f26242c30d49198f26186a299c94b04850e3e413838e887f14cc21f48f18f26187246dca83081a29e244dc4f90562226c120488986c624f240ac26904891c1e18385c68d7b202c581880e8d5b205c12246978e121c1c3618815048917262e484508a37246435644f3929e2544279439992a20e2c47883988723250c48c88888577253c48c894311b60e4435e82bb0d2e146c71d42cb929e2544165473992a21ce24bac95107311dde4a189190eed17fe4a885fe8b8f253c2e345019232250c28045f3929e17ca23bc94f08ed0d1e48c834689ff253c48c894311b613fa183c91912860c1a2dec919128616f2277c919128613ba285c94f1286246446d850a8b6b24642da479d9232250c3ce44b99232250c25c438792320e1a13ac91904e9122e4a1848a89c3250c48c84e08bb3250c2ec400b9286002c66e8cf48c2b253c4a1891911b61852217c951085d11464a8845092e7253c6f949719286336a4b7c94319b125ae4a78df492d3023c103438f8faa0e3a4b3c8e709fa20124a2ca8508be2b5c1984201840225121aac34d15820d52349c2010369042e38386928177023c0854035806a02ec0164965806a15b24b1c71b12c3139c26147738ab20d2a1c7c8c514b216043b9437d9286253c48c837d0b8e254c1c7477192a2172c3b8495f91f209a4398495d9372199c4d341ad91d626e40d68a7692b7250c48c85b509161d8425c45c18b820cba4acc8eb134d22a65428a0d1151255e57082a292ab027412146518ed21a6c328415780de010c429414982ae05242bc495390c636fa4a8ca831dd21204775494f9bd2253c6f4882f1bd5253e53f82f71bd52536683851888f702dc1bd847a83c707bc0f1494b8e1a087453e41b58d8a15342cb817b0369252624b8740928f061453c494588ae06d42d34943999e233c668478b94fa33e4682878a927f0d9449547d790963a4a3e8c7d10fae090249ec041054924ee2e289398b861422020c4b5008229da49bcd0d0432343a49aca7301060dbc06f493186a62ba41a8492d86f602bc1a7492b86f602bc1a949239232307c39383869243090417c859a923f12b4368491d86020d2a48dc09302110de648c83790d5924665f880b717e523ce6768d0111e5245e3af8dca922b0d8405783508beb1a8c352824086f30de413a85f5183d244e29c84c28ad319b42b44911831606341f7436386b60d8a487ca73023217c2483cdd3042e375245ccde109d2374c6ea88f51b66205c154889d865e345c69545259ba6151c6ea40998132090a1acc525113901a6189806906350cbe46d832e8597236c2ee8d070596346c2f28d2f0bde0d6423b875f0bee372c4498de10c0a37d445c85fe8a13236c284490591b60d622f1c8db0bc5240e46d82ca86fb236c1be430791b60c1a1c7c8db071d24061b78a7e91ff0bcc1af84c88adb02ec025856c91fb118c23288cc84e7119413945f194e600dc07144f39b66373427485e71bea17c470485f71c3a224c7188605114e13cc2ff48a5921a229237bcd1b0a32148c37b48fb921a0fe247cc8310e6e090a47bc71b14f51a3e65c868f197522363d5888d090d23d66e988211ba923ce68c8ce10b7523c673c8e7e8a771cdc29d486b830e21ac2b147ed843e08321f6c3ed14fd14ee41887ec87db14ec1f6448994fe223424448359506059441a48ef8da610023e5ca8302ba1f2a476c8ed15050f8e36983e3135923b620c840091d7101c54089b914ed238e52a885e91b734e41158d36816302c46538cae8da71b4c54148d994f6283422b46a985e61ae22c9c9091501031606080c50631035606a80cf06310eb6539823f01660eb212ec25d0b2511b634d86a70d5229f4542847905e6125423648d594ee1d443d148d38f7609844024401950611e420048d194e60dbc01e8512919f1aa453d45898b0a162412048cd83b6075c547442d921210b450248c78a660ae20b1ca910e16284c2d3402f90fa2cec43f40138026003c541863508f2058c1574025804a00bc0e448b99c123a8c70e8e931c62229c42548b3992616dc53b8cc3198a077465285b28b230d9c2c8484f8502213a44ec1df0489225e28f8e2c897b29dc27284bc8863225c21844898f2e122225ec17909790d8e1b18a8e909f0d7c1aa479b909e12922f0c7690e7d09c650882708bbb17842ee8d0d1a1e341467c8ad919ed1e663ef89a6885310a43a184971509180e50d8a7a8c0302dc3a040dd81ba180a1cbc3970c050e0e1cb8600865f0cbc1c142ef85de331a058c0b11991180e3cc860287171e647424381870238a471f438987121af41c58dbc8ec70e246dc475f871236da1c0c3810f350e567218394890328dc2408a7c84571d7c53d8763045629ca3afca770ebe29ea445c6a90cce1d443a048658282219242cc13f10b102a601080a8907b29cc08c80ab01c11ea6415889c8eaf1d4c3ab478f88f21ea2364ca2d14fa1b243c7459f8316167a390c72114f51876420861c8c431a9429a829a89bb0a4431042c9950611e426e400d801a0b22234c4c108d1) (ReplayFast.packedGroup 6 0x29cc3938c090a3e324c2918a6b1dae338427789390b8a086474641a394fa33e423c822f083a16f449c8ce10b8a0df44b98e0714ca387c70c8e311c5a229c439884b0e723b5c226820501da03fc2b781a3090903ee54080e514e61c9c0578a77150629ec07d8dbf1a460d94578848d192630241bc85b7007a36ac28f86d31d5604bc24b879f0162002c4d489fd10da0a3c3ec8e3906b624242c382ad097e38447468ed71cf2154c60f8923072225bc6768cf11a0e14642ee85e513ca1d7c6e585e719c216e445c85f30bee224c2228ce11d1a384453987271b7e348c6048497192629dc2918d17138236cc6e382190b8a218c49c4445945e29f467c89c1083a16ec6d9893905d50cce4d4886d0fb212fa175cdc70b8a086673c897314ca387471888a710963a4c39c860d10e6143c71683851c320cdc70385c90b8e13ac6ea88f51d460bac4dd40fb883229e2072ca83025e125c53b8a6f016e29ec2468af106860ccc1568a7514f22a2453e847901f6233c22281e914a61d4c53c8a7d091e2b34072853f00020974158867f1502024c13c8a37040e0864171821c94a7294c4a88a8081f729bc5418a7b14ea29dc53c8acd151229f423c894706860ccc15680e5091a04bc24b822f040a03ec04784850c520b7c51b8a80843b08741214a898d6225445404a758ea602dc36984970e821a8c35284ad13522a02537ca8314ee29bc53e8a7b0ea614fc53a89471512213c5404a8994ee2a0c5378a7b14ea29e42058acd071e29f423c8af1091a04bc24b835b146e2a02427ca5b051a286c4a882590d4a1e0431a884f08ad28de29f875314fa2544352857b0cfe024c51b49518cda25441584a7594f61b4c53a8a80950f29f411783de94eb14fc3a9849713521f643e985f514e302f450f435b86b60d4c06b82ac94df1b4c24b8a7b13df1a6c29f87530d622a0450d89ef0fa612b4158862b114a217c536c6d70da91ac62bd86b093df27bc336861b05621e543584a6b941628b4216453b9d3614ec74e4a69945a19f2533c38b0e7125ae1bd889b87de0cd238ac2fd0e291a4e53f86bf0d25178e2bf813911350e262f183889207240c1c445e58bc61792217c9030bc90e16217838486eb10bc1ba45f392d617ca532c96b1c1525c64b58e0885df0bbc4b840b1816225c2482cd31120925be662896e836b1afc0da442d94aa10b248cc8cf0e812196414891888f7160423d4859827a2192056c13910b102a600f80a8805b02b401643e391d60f8a2cfc59f14f1053e273814e829b139c0a642638f76098a427c4e70f2100de01b811903b201140354509909e1422531c78107e12456179891494c30bcc1b086828a2f29f42ab851694bf0244042857494bb08ac3a04121851a048205ec0bd14f5296e0f481eb0f011c0e2aa867e807700ec3814a5384b208fc0904965830205fc11f479d8f3a142249fc28106ca24fc578892c824306044b240bb824202ea528c327119621ba526ca590faa2692525cd231381291634d874a94870814030820c8a93152433f4a419a2e1702514c2f3145128be51788f2947f384470c484d9c222132168c2f305a1140650d8488865f14041974a138d36284a4e9ce3113a51aae30286aa810f0194043448b891616e2427cce10f3906ce179884e836306cc55181b0856f0adc4b748b3916625ba51ec695162625224b9cddf12e528ee2bb876913c528e61138a8e946f123c13c8207043e08545474a3599c229ec2e3837d1ba6375447a8817055128ce6d989f0945f280c68b4a2b94f2329c0ee837c94530d7c1a94a238f021c42510c0e50545048e61a812318651d9e3b38a06943b1a6c50e4a1f8ea61e544a44a1d8b12178250cc11903b201aa50ac5811425281e503874494271d4c4f18a0796421d220b1c16314f5280e2918cf8940334346878533843214ca4dfc605137d27fe02b857290db26b443689a893fb29643ea89a88a231da428849b583ae26d24fdc38b1d250bb602982ec93f312b44d4481b9ba6206c6ea46ad9ba6375447a86ac82f705ec2cb486394f2329c0ee84ee8a37324c53b8a79194e077428d47ad92e6218c3d649f19b8e276a4f7c9a9150127b605b873e93d738c470288a713d338641cb89e790ea0e624f2cd2f120923e674d88f91d39278e34d87530e89278601e899290a70ac425f89ac808f011c42949df998625ba4d4c9a9168226922c9c8eb0b2626b24eec28f1325276e6ee897290db0a3c4758992887f1e7c058897119e21e2c4a6886d19da10fc28dc5b3091510fe13a851b087e307a4ecce051c31275e4d58b21135d238e35988e293ab17f4718889313a7229c4de49cf9bc217dc4b588931c1221363028e1d109927362458cec939718a40e84537891616ea228c53708a124ee49d85c6938f171429285c6909b21342ff49c590963b5c4df49c3941628124e0cd2b065d26fe7498ea309d61dc2156c2ad15520aaa4dec60510961aae35585fe93773a6c4af8e9c936b089c0d744dd809602b426e49b18b12090427e827a89771cf41f74033897613c2016c0330059268e3a88a7a933b28645098a908c4309042a9c5530c41266e2e285c6932b15840d0885693270d9415244f594f6286c27a45c38a12170c4c5cd0d1296343a4c4ca550cce1a9c3a0494f9ba602d46ea46b18d62253a4c3c0930cfd260e52c86670e81)))) (q (q (ReplayFast.packedGroup 6 0x286c29f875304dd0e46179836386be0d5215ecdb31d1a3b5c6e585e708f2115470882f307de37ec0bf81491cf213cc15e86fd0f050d6e1f782c485d704c45418a7705d60e6c1db839d06b60e7c53986d314f6286c29f8a4f148e1ac43a9869b08e212b442b827913ae1c1438589b3126629443c4435b834629e2175c2eb14e604c43698a8301ca29dc1ad8a730262293c52386b114f6286c29f87530d3609ba1adca7d08f2180c5278a55148e0b1417982fd091229ec29f875308e229e4566820903460c0e0bf863909ce115c26186a509a223dc256891f0c3613e42fa426f8e3a11c42d384ad0e0a186c12085e306b20fa43d5879710de232c0b186970f8508667408e911d4a13ac137837504320e32175ca83083229e215ecdcb1bc217cc2fb835a843f02bc25d834c842b00f41b28572826308543698a8301ca29dc01e830306ca04c450589090ffe29f4297821f10da096409c8947085a29e45668a7b015e08bc09084450c6a278447589d70faa13241a783f108a6110c3dc80ed035215ba098cc93060630241bc85b714ee085401e8dab0a3e1b4c5418eab01ca1e7c058800b1dae0af46df821f04b20bac369821514ee00f415e821f027236fc76b8c93060630241bc85b71b56147c75580e50f3e02c400589430aaa29ec50d85230aa614d433f82cd183e248c71c872712de0e447088cf119da177468385190bca04c43958a79194e348c0ee89e509c21d7c68b8ce10ca6149c6e589c109de1ab42f388b91b6624e42f98dc70b8a17dc4ed85c714ca381c70e8e191c6238b44538873072e0e62098ca770606302464986d3042a00f415e821f01ca2a0c28f81391286155453d8553183e1c9c1c883790b6e248c4b78ced0f3e02c467882cd06ca384471c867f016e14d42918a1b1b7e3b5c6d58eab001626a414789dd11fe0d3c4be84051bf63a340988e790ca60d8c4748e110a46324c3cf80b10016045c08f81190cf223e447a8d2305950d8e2b784b3044e149c69183d90d5a0b2a175ca7d19f211e453d8ce10aa633bc60f89230bba1c9c057896f072233b43c588f30b7634042f289050ebe372c2f382eb14f2329c0ee840b082e2b341178121065e348c22286351b6622e43ce89e11b8e17cc2e284051c2225cc51a8e790bee29947038e1d1c3238c47168383072a212c39c83810c1e37ec17981bf08bd0bae6e580af1dae0d9401e8dab0da63aac4d489fd051e277447f8e39069e161c156897d080a37ec70881311d1a107473c84770bee348c2e08893127222e46d982ea857b08541b28a7705020af4156430394ee085454180e514f600f436983eb043e15ec35280af14fa11e41c78a7b0a7e1d4c3a08a79128e213c2058417159a27844be8405146d087e4a88332842b29cc3698a8301ca29dc1818a0b12121ffc53e8479071e14bc53d87530a7e1a9c3e788d912f609e43ca8547128e0ac44278a790996102c20b8acd091e024c1038443042a087c1b14547944e242450589ad0e9626dc4d9893303e22944211436386c60d52297c7d311e111c653d86a30179114648686af0c4a18dc2b4443d93b625cc47a85c5055224e2209c395072d0c0e53d8a8306060e741db839b14e61b4c53b8a7913de068a181ca730da62a0c0728a77071e29ec50d87530a7e0fac53e8a7902422b3420988cf14b607a405e84570b4e0fbc0d1835500020d9c18187950d25104e50d82c507de096c0bf863909ce115c352895113f10fae53d853f0ea61ac434d8951017a27e21adcdc712e2276c70e89ea81bb229c71680dd062321cc1cc40e587d60392184ce811d223a94275826f070a0cdc10cc45108e23a8473c8618838314f435b41bf94e60c2418884630f4a037a0d1ca7d024208fc097c1eb150d04364a5896914f903ee518852e81cb2a040728a73092e04bc54186d301f619b453c841908161c9c6d58c930f3e02c460483790b6e29dc0ee89df19e2146c6768d070a32348c4f2875f001617742f28dbf1b96179c1b28acd194e251c3378a7b0a3e3aac4a88553183e138451788b9138217cc6d98dc7034608640978eab1506039453d80fb0cde29dc4a38a79159a102c20c8dbf092e25440d18dab1a46324c60483790b6e07744ef851b19da29cc3938ca70aa6307c2708a2f138236cc6e3879f016233c4683851913ca1d7c00585dd0bca372c2f388b90be6096429a86a50282286c28f85230aaa29ac166867f1dae38e43958ce10ca61e1c42b827909de1ab4386893913b6171453285c70bf2381c70f8e31114e037408688eb0e5239e4494884b1d1a0d6a086c4e714ee048431a80af06ca12342058acd007a04bc4f082a30f6e0ce43c081d5037e07042bc810d087a10cc3d281570236104a10cca7d19f208bc22289e1055a23ac67087291cf21e7448485c51d1a3b5c4b98a3514ca381c2fc8e1f1c620e0c10c86a50aa60504057833d104a0b342a48093021e042408b80530a8e1b4210cce391c220862222ca7d08f2254429a86a5128e296c42782050e56261a1adce9d137d068e6d58d23192630241bc85b714ee29e40ee89df0a3633b45398727194e154c60f84e1145e27046d98dc70f3e02c46788d070a3227943af800b0bba17946e585e7117217cc057836515e2123401e851f092e0a3c3ea89dd055a38e41ad83531c2239e42fb8893034638442a98c1f0282) (q (ReplayFast.packedGroup 6 0x14f439841f5904e158c11b818714f6286c0d284d510d61cc411c81f503fa0b2453e848711be0fd41f98a4911451f0e0c687c28137025404d87c690cb05a40e3486394fa08bc42742c385861d844ef46998eca1d1a198c2950d3104b652c88ad117901ae096806a861b0c341828330909f29f423c881382ca08123c6ca7d08f21e323e7c7510bea1d023d0cceb0f422702160c3ff05810b0e2db82c312dd1dce1bd877282cf2a040b3816d0c5e21ac1ea47c3831608fa3dcc9090ffd1ede35387510dd90dd66708ceb06ea29ea38ac49714aa2a12385ca1b0c5614fc3a986ca8ddb1d0458987468d6f0d943c0842a8d2f1d4c2c08740871b0e3453d45e99b7e17bc2f48dd31baa23d46e588170ebe1bb4342cd17120919e650d862b14da229226bc70909ad110e13a8379183e28ec60442ed8ebe110a019c03305d9194e0a986310605058e4b681628c6f15dc5094625856227f22b7c03d06ca15ba30cca731812248a301c9f513e626922e3cde10be509be70c826e8b8324e42918a7a8b7b09d428d454994f616f429189388a8f204c34b452f962a1d1a28cc36506a9144e3ca8a128a030014085435d86ba0ddc1a8438599d621421b1c2f106c50a4e1498714810f021c2b94337870a0cda279c883165e2202274c8cf0d4e11520efc1df14f5134626e83f0865f1704501832e89771d4c13c4111815e0442247c7631b95114e7178394889f07ac03c41df8a7e1d4c0ef4273845209ca21bc58d097d100e2ac811080af236c02b43b18d36042c22e438d8a7e1d4c42b43758b7228ba18ec71d0ca608ac0428512862307a41fd43038d36042c36a42eb86ea0e3201ac559006a25aa15ec7b708ad09be71882159c5a229c18841bf9b66055e42889c082632bd4198411594f61a8c3a9868481e3191c1f840db9216219202bca7705d60d940988a5901ca036c0df80db02622964175836501ca29dc02b81e914b6087c53c405781b6233c072813114b20bac1b28e11015e29dc01e840314aa3b5c71c8a47149e36ac28f86d315063aac649879f0162002c67b8a7903ba105c566812114f63384137852319de30242ef8d0506f2346c2db85e513be33ac42889050ebe0af41cf83ab086e113c31a8e8d1cf23a6c266835100ae348c4eb821501be27042038229022e1e9407880f509e60a8c6fd831d01a2055c08a8629032205f215ecdab01ca2a0c0988a5501b629dc53c8a7b0a4633dc649879f016233846778d051a3607744678a4f148e0bac52c893f04de30241bc85b713be33ac42889050ebe002c2ef85e51b7e372c2f3841706ca3844057803d08063b5c71c851f1d56329c28d85bb0b8236cc2748dc70be617dc15e82f31bf625c46918e1d127238c42e288a712e60e5c7028e191c5a21cc1cc42bd8a3e38442918cf719261e7c0588cef1a0a346c60483790b6e277c6758851120a1d7c00585df0bca24fc6df8dcb0bce17046d984e90be617dc6e388cf0e4e3b5c71c8eab14ee0d4469188e9127222342e2843d14ca387471888a7072e0e644398e2d1c3238147038dfb06fa171c0d48c1f11ea117c2ab876902160f220dfca7d03d2296c10f8a788323064424240db81ca04c452c82eb127e36fc53b8e3914aa36ac28f8a831d56324c3cf80b100160c0c60483790b6e036c53e8cf914f20774566812113be2a1c6918cf10f1618d44f285dd0bca1d7c28d88f313820af206dcc93060630241bc85b701ca04c452c82eb06ca38440578a77007a100c52a8ed71c7236ac28f8a831d561e7c058800b14f633842918cef0bba29e40ee84170242277c6758d070a32179406d8af507560e747468e791d360fbc22d81a91bf6348c4f2875f09e6270468b851b0b71036e6d58c930f3e02c40058ce119de17741818c0906f216dc53b8a7903ba277c6758d070a3217940908a8314f603940988a5905d624fc6df8e3914aa147c75580db1a4627943af851b0b7228bc4e082bc833f047c25940db9b56324c3cf80b10016338467785dd060630241bc85b714ee29e40ee89df19d6341c28c85e502422a0c5668a7b0a461a6c50d80e50262296417583651c2224fc6df80af14aa3b5c71c851f1d5633dc42889050ebe372c2f3819f0a3616ec2e08db309d2371c2f985f7037e0bcc1f78dfb02fe05244b88e791c3a224c71888a7109625d473f88731c5a386470289db1ba637543c1829f0e3a08ac06d41bf94f6148c6708c93060630241bc85b714ee29e40ee89df19d6214467b80e51d562a0c09882eb007a0d942018a590a3e295476b851b0b7617046d5879f016233bc6838519120a1d7c20b8e11015e38e422a833107623a6c0d48dfb1d1a36ac649879f0162002c6708cef0bba30241bc85b714ee07744ef8ceb1a0e14642f28e7909e506a623281be833f29dc1b280af007a27841a7821f02fe15e40cf81a90ade03c407a81d08807100c510430385d604c452c893f148e295452786d31506039453b8a7b14361d4c29f845314fa11e453c8acd02422a1c10484710c6a0b1417983ef0a020c0a229ca47149e1a6c137444584ea16ca221cdcb076f37844b842eb82622a0c0728a7714e60bac4678a59076e29f40f48a5b14f6286c29f875308e2169c22b8a79159a29cc29f81210722068c1f7800106aa1e541b3869287d7384430743b78262291c52782eb119e29cc137c6b114f6) (ReplayFast.packedGroup 6 0x29ec29c878692630bcc24a88f084072a0431989b90405249627c827a923b21243c145ff9c0a387c2fe88930c0a24742ff420b80be082a21ec9db087a205c6e948db9c0a247a436c87307d70fac7174847945a211a06dc7d301b504c6542813108b5211e415890913851c2e1938899108d1afe35f82028d8f29dc32d85608a9b0bcc380417b94fe29cc2c088c50ea614fc0bd854c8d6b29cc1e0886d048515460c1855089031d043a28a79046601440e38669030a29da177c4811505053e0a8814e85b30bbc65c80b10f3e324c6488ad51975010602082d885bb29cc01f82dc8d3b1a8c38546798d3a19e221fc139087d1a4e36386928a8b1da42a2432f865e29ea16ac28105a90c76390831c8cbf0ac432f44e18d6a260225cc4b909c11c0e25c88da8c5b18b453b465382da194a1d8c3b114f5178e41d8a688adf04f42f1437391ba24c2160c56f14e50a0e14182c084e70dcc1394593905a1c0a2adc3ff0b25109e1ce81e90f210db6542842708a90bee542855b167a0db214bc2fb124904261198108809f0a5c02749ef8e2a1802358c82d0d61154e416855285670acc71243bb8cde29ec15885f50a620eea4dfc49505160e42454c01d003214ba424c023003e14ba1e1c03d035502fe4248674814b029405f83c284032424454417b82f608020d5c1ab14ed1ace3598a7e936b11e454149b18cce1f3a4cfc26b092502660e780270131261e32d87ce80bb019c02e820680c701c40318206926323a405789308567389c19682b28d67093c18945e194aa0ac435980b70bc1260653d8a0d049218ac36b84d492ff130426a47af86f601443d7497d8a9e10c420f497b94fe0d8403f8312849b093412e496d848618a40f382c692d71d4c2fa86ec84bf097c541430d86f60c32013c1cf004e071a3a1c743164a1cfa149c29312d32b440e4495f816e16041a9492b86c224aa1e7c3cf1509250e4dc803d14ed24f608f85ea808f01a4023831a8eff2a1452b883b079f0f3c5a1877e924b01fc2274923950618d412fc25f11d9247e70f85fd1126181428783370b9213ac48ecea31d26212c45388f3947e38ca1a5c34b14f523c62608a0d1289226644c88a115210aee27f86170576147c6fe48df8496097246dc4e11381236646e84869187021422b442191ba108245cc1e70391174e04285d308ad00e6539824f04a202ac12183c100711f2635387c88f9b1f3453d48ab94f218a4121815b0f8d228e0b2822f0421220e0298804910329cc0ea8629078221b604180de8c3f283430f8a0490d31d343b2874483c706940f18244898f131c542486584561d443a988d114ed216e4a580a8824f29cc041836b024e0362423ca7f108e0c52161c5cd14f2329c65782c28f3b33ac3c58d070ded1e6e53d875d12fd1e4e0f08a788ef708ac46787408cbf12b44d8406594ee29cc01e80650cbd1dce3b98a8e89c30de42e68caf13be33b42708a2f14f51dce4da8a768ee33a8c2b6c4eb0ad91cee52a82b110cd1c061b0811085731a9415c465994f2073c19f86288c7b26e44d3432f89de0cba30dccf90f3906c60d88a768baf307c39385b48adb172c3b885c90e2a0baa1b4c3690e75151634d86510c7a29da297ccb9197629e4380852e8213024c2eb8108812b027404a820689ef230c4344035852a00d2263c479082110561b88354852708cc4324059814e1f0a01aca8113722a0453d8059150a1a9c3a884f7143618cc01a89090f360db202cc66700b20e4c5414059950226e453d80590d4e1514149405980b20e4c5414059950226e424a8a7b098e151434d8a7d045e233c0288a810c661d44160856314fa105454182c908021e3423c8165109e027412f826100b201843e1824303ce074a2a2ca8114f61d4401a84f50a6a151440884be8a8b29ec3a88a8109ea14fc539893e898f2a044dc8293950229ec50d8633094a1e4c10184c700a21d4420a849505820a4c4358a7d034a08bc2fa82470ef629cc2a282d4896b1da4522449f8b161942241ca8110da131a1e3c7930cb1059e74e892502cd0b561b283ef02210b4e12f82d505a50e8e0c183a18c52074a1a6c0b306990d2e29a84f486631d443198562862314f41814293950229ec4c08633143614f4263820310d5059e74e89bb1252061a01ac03514aa2a1201aca5914aa0dec14a871502ce0e841d18a810ab21dcc48e891107de26e4123856d096a24fc5398759127a127c01a8667133e186c241856082cf059c49f8a8114e60a5438a899f0602199c160861b10b5059e5418715066229cc14a837b069602e405b816705261dcc3e1831102c229f41e38a1314f518b653d862d0ac6079422e486d830e257a42dca7b0a7e1d4427a84e30be9193e29f84f48c471dec120462190d615921fac7590b050f3e54286b31155059e0b383cf07e9160e3ca87408a5f078412143f5950a2a0441586230d4e29ea1e7c16714aa2a12186c55906a508e654286a7079d059e14a8166846f14bc327416794f6094c0b3839f1502286c42d4167892a059a0fec58d0b0507d61de862082cf29ec3a88253082a2a044dc8a1b0c660f5425286670582059c0c383e9046e209c0fa88cf13ee1a6c1868a7d0b2a07f4164423784a62a044dc8a7b0c66286c54186670ea20b040b3818707d208dc08a853f0ef613d41de846d0b2908de539893e83fb))) (q (ReplayFast.packedGroup 6 0x2a242ec84310b9179e2ee85e6954f279448145e78bce240a37bc6f713c92a96678878a9317262c65382d8954709d42e64aa1897e0fe254fccf119da253254dca5512120fe24c5cd23153610ba454c3930aa11a3e53e8cf70a46294228ec98b11521a3c28e4a9d84a20c4a24fca59093d2a6e00585dd19c233ba54cc00b19e2177237bccf11a0a1bda1a3cc1f0e4e0d1a31bc7690c6d2a5e67b8a7d0016177c2ee852319c633ba54ace9b05952a4e541825b02c205fc1ce84ad145e19624c4c22b0dd92126146898882bf05fc0af81d08f9b276c2e28783109214222e0ca7b0a7e1f32277c4ef0b8129266df8dc7008526261b08287007a0eb2487c7511311064653c86b5110208bc4878045032124b614a892c852729e41198169052523be1408a288c370d94145834e8b83170430d489786a6112c1a746778c26225a23fc04508fd0f0e11584e70cee0f0a366c8ef14f1079e53c81e70d9925a63338a550f6d23b653c841902ca23b4117805112d11b3653c822f0d9921f601f803d0ac1181e3038a8490f7155c470887c8f5b1d1c58a874887d737f430983ea8e131a6c3a68a488ae314f438488910ae111f674d8e9d12ee20c42978a7703ba29e2021c7ad13b500a6014804308f920fe3ea883f05e621ec45e4a8f921629ec25f85f5069517164ed897312a61712546c36502210aee15d83089203240435948ed94f2014420c87be84c32a0c13088ec90e3199c43849759d1a38742fe8e331126229c1cc884b10e61aac71686fd0925207605c881d0ae9249650681308e7339e473f87390e2a25d2192c325063e23321fbc28b092a0fda26fc4df124921c62c0887087870f0c53b44ab852e12aa531ca7914fa2a0c20680c68c1730d4619877d0c161492525c16d11ed134e53d875d09a528be369840d135108e6542882b0471267e53b89b9058d22ce5418a7d0da629e4117886302ca04043d0c969038d181e1c98a3680e3212c303406780e2019c18c44af94fa11e4257474586ca0a0449645ed921213622f3c79d13c916f632182c48b671b0c3c780fa8a37267c15940c794f22a0c1648401018e009a1baca2f1c4901de2f385ed12a6372a018cce10f3900465418a77119e00c40088a7d03d629ec53c82b7030206141ba851b04ea0de460f8c09180e29d403b41db86f216ca008c03114ee076c53c818114960adc1ba851b04ea307c1bc8c09180e004400a8a7b00ef02bc0188a77128e01dc4678753147a298a0edca77119e251c28882b7183e16f41ba403194f600c45468a7d03d222cc1bc8c0904ea307c53b88cf0fbe29e40b28a750562041e00081a280632a3c459837918122a3453e875304ea307c2bb81e9180e29dc05783650062112424684910e8a0d4c1198a79056e0ddc08387a1090a076c20e403186ca02bc1f8834f020e00c2547ca8d14b629f2546c8b306f2302413a8c1f119e2a342bb8a52951b22cc1bc875318112a2e3a9853f1436194a459c8b30a360dd23a2c8cf092e1d12544c48d09222a3a44dc121113529d652c869686d716044f1432194fe020c190836b06311efe53c81650f7d273e3af85ef1b9611dc4e747a199f2338469187a094970adc1c2ca4b0c860e12537ccaf13bd29b63c08a6b86ca0d32534cd2313c9157e2af8a8090a307ac4288a4a86eb0dd469189c08f1f1dac36145f1941a1e3c54143b98236043a032ca7700ca05fc0c083b88257089c09585f091871d5c46180de94a71da45034789897e080a38cc11d047d1c4e46e87b110f907be540863103de1c6438987890ac929466828d1a81bb387470c88f301b929263b2874a8a5f1a3c297415582aa07422dfc53f0b7d0e36273838c897729ec35384ba84fb094413e4441937211024abc4e7035502663198c9280c3250c4758956804f29f40b280270f1a213c03080988a5329f40b2884f040a0bbc294456782ca014c2b3840913511ee652a87b8948b155c47081fa94771d4c4c046e794fa1da42ab86e6941329e40288a7902c210640e3495792ae1d6a364ca7905de1b245048204946f2a1423c836c946b29ec35384d49413018432c435b86b62a124acc8ad0bea1f7a1f2c39f07ca25623adc8eb12860a922aeca57136e1d6c4648a090ab9159e02986d3038d157e2af8b1b0acd1a1e3198686865f3384197404791fa011a518c25105590bee17d8a84945f2264713451d926e147415447df8a620b5a13dc7df04f50d2e53d8751069515ce708851f1c3238c41ebce2d07a3229c43981bb872e299a08dc11b07a20f5c3d241b9837206ea24ec667093906ee0dd84d4896329cc1158751096215ca0aec15d079528866e3843d93b610f46ea45b999c229ec68085b919f21dc6221851a8007262c00146079d26181c3b84235900a08d440640038a460aa453e8003126e090a4d1ca79039e2abc0e84815919e268c376405f80be01b4103452f8d1a2054297451194b214421c2ca7b19c20e12490c2410f622482505c8cf0d4e0b12325c4bf0c950bee48482fa940729cc08b893493f31eac01749f78926000c159458394aa160a04fc09f020a04a454740998132056c12149f587d21eac41388d88fff10943ff49f385de28b41b642fb941a0bea045c3610d6901f603e808b0ae919864e489d10d85189e33086270dbe11724e1c70d13850f861ff83e10aa1270e04282789303) (q (ReplayFast.packedGroup 6 0x1e0414380810ede123453c8a8302ca11e412c8a81019a29fc08280cd14fe2a043c082591056254453d86a705020a2c040876f15020fe453b803d001a0a3c52d8781051a0fbc14380b30922123419c8a7900f22a0c0b28479145e13644c4833f0592100447581ab04c6025c0a78264820b116406d82b1145e0b2407e846908de099c07440cd8f020a5a065ce791c3a17f44498a811d1a032a006c28b01021dbc52d8781051a0fbc14380b314f2003404840cb9c3223cc48f88a71d363a7437e8a670e6e1b22006ca8315020fe41478a7702ca09642ba800d010a29fc0668a7b15062a0453f8a77007a059423c828f0196041434d884f038a070c0de87c6820b29ec50d8a8302ca04140e181bd05790416108820514f6286c38682790b4a08ac27381ab07ca036c15840cd819a2a0412c8a2f01b60ac2066c571045d032e53f8a81051e0f9406d82b080f329ec541847904b20a5c03c80911146218c53f8085021e0ee434d870d019a032c082839f15020fe450d85a509ce06ac1f280db05610416541886308f2228c164840b0f4a04142638847150115c63d08a78878733843628a7a81031ed414683ef150611e452d83c306ca0a1c05988af0f020244040819f0a5229e2040ca5b051a0fbc3c08079010a0244541847907862a041b28287016629641a88a7b14f2228c431869b0e1a09e4259808101f2307a0cfca7b0d36149c0cf857088fb17dc4498e8d076e38744ba8e311c32229c702884b13b61aac6e3847d1b6614dc520408199c20204649827519d6384452d828d07de1e0404887b50a3e0a2c1408a830786295454088371bf60a1c0598a591cf238e476b879f016229ec3138e8d00f63aac6df85250a7629e44318d230a4636ac165486f8e5a11c42c448378f020a5a362c89d0d8a148c67c85368f6b1e0453f8296857b1ed415e43c387861e0412c82b1150220da1e2c0d5018a0f1241bc29711c10f0e53d8a8308f21e0452d828d07de0a2c14783c314f62a0c3c08287051a0a5c0488a7f1056283c53c85290f722a021e1c45515020e7c1f284d914f220dc34d80790122228c38683c2906f2a0c0b28a86889f08ac4ab40818516020454d8a80810329ec14683ef150611e452d8a7908b61e042608a810c661d44541816501021a6c54340818102113a267c45515020e7c26748018982283422d43c394f6021403f827914fe0f0c50d85a48f37199c46a46c990e627dc71645bb93be1d8413a45918a6e1d842dd454794fe286c2ca452994fa190c43144af83d212ba265c45f14f61304319880086630cc453b44b78d261e2a258c0850985101e45383eb080d11060ed8536885b151c0854407909621cc39c430f94f614fc50d879a860b34043424201851e0d943ea835481eb29e40908a7d045e20dc1008259150618d429481e914c6031c36985351086050409c8259027e283435382010f7211042168a8314fa29dc07a87530af6132c43c89ff128e29e418284a3024212dc02b43059086283410087b914fa1a9c4da844114ee2a0c29a82590af6132c0498a79045e04840b28635040e252c32c40f59086080450687b914fa1a9c52a89b5088229dc541890902720504216853504b229cc07a8947060a19fc166830f00ae12c439584a281eb29cc09c8843028228342168a2704021ee453e86a714aa26d42208a771506242429a89ad134a101c4db89b312860a3c1b28993019203d4193874d0e8e07c413c452994f2048441b820107de09643c08a7d15061a9c5068a55136a242409c8141085a14d429488370af6132c1c7809310f2218c226835507221642294ca73060a0c3c16684b100ad12de25b823e896329e40908365015e29f40b2822f0f0208fc10f8897049611342948a4301fe272a251c14b084d0c3e541825914f229f4090863502ca08bc5258a5b0d910c1653b8a79150629f40908843012621e44318a5b0c86292c25b805681eb094c53980af06ca0a3c2ca886f060a0c3c458835301c212c413c83c101da03d42514a4b94e629f4541825914f208bc0b2873d0c6a19641b280af022e017406f494b929612ea4ffc7530d4e160a02dc05b13fd09d613a896f194e11124facaa30b9a179e60f8637181117662ec85e69383189c34985dd0d1e2a9a4b9c6270d2617743c58aa69187230c53d46c9945a1b224b8cde312e124866f18a648be7378c2f947639bc22992183c30712e501de3b18076920b1d8c6e6475f8ebe01da3bbcd1912091b1668c89c085b30b6467746af85b233c2005c2d9001502c60588cee8d2702c467846278162002a2ddc7770b7516de3bb8cec86f30de42db45cd86f2173213ac2750b6d159e2b38a7889731abc31340c7818e29f2013c02714f10cbe25c832e846f063c11b443f828210fa2dec6c50d2505762de8a84812b29f4541809502b905ee0bd8a7a8fa31f44490464f8c9e29ea41cc28115191c4e41c871289631d4c25844419212110234fc16d13e915be09d856e8403080454245718a9e15c22c9c69f0b25262e0a98a4a9207040c43148e181b629fa37bc8e105f222f2161cd2306f2173405882c31532240c4f286f7153d1346145849509a1256e6d5898a8def329c53c8c1f0e4e256a221cd23194e0b6453e8cf7152e110c48182c30ded080652a82008ee3329c16c82b71532348c48189e5154a1dc454f40a980c6) (ReplayFast.packedGroup 6 0x20dc3f68a211d363a7437e8e1d1c0a1cdc4fb85fd11e63864449821482830a3c52d84ce814729f405f8a81115208cc0298141097629fc29f8a1b01b62a0c0b2857104761cd40b98667014508ee11988a9150229f40a08053150605942b886d3108e36fc25d8a7f01b6147c29f8dfb03ba329c00588af154632bc2dd86af0bba36ac25b85e5017e38e47558e110ea626a43f08dd50bde11dc2fb836914fe286c4848a9b1056281426c8057047626cc4db82530a8e0c9c0f8827886d33b5c1b488fb07e90da66498445139a0ba448b83b71c3a15cc70289db1b8e082c6d940a38cda0ac41de867500ae024c129812110c614a41b48a5b01460d5225dc23311522a0453e81410ea6014c25d8a8302ca15c42b3873502e619b406a8053046629f44548a8102822a0c4238dbf1b56329c45784bb1926111467c81dd154632bc2dd89cd017e082c6d98dc700161abc2ee84b70bca0ba43af891704ce348c71c8eab1c2237f43f685b300a608cc54188a9150229f40a08753017e05942b88567030a121453e8a8308f20594179835f07220a1c52d81a31486128c00986288b673b5c0658ce1106a381206ac0db077a015c3b3824f0242031604985288027021406a80c50025159e517860111fd12ee33383f911f6242c1fa414194ee0fb409c81410af626c2174ccf91a02204c3bb40d38d16124a05fca811152160452c80bf0ed21d943b5857d05d20e3c3ea88dd0e9e12ec0b986670cda0ac425f82f90fa201043d8867106be22f446c82531192230444c85b301a512ee52c8696887728342f143ed94ee26e431983f911f6242c31142e98b0229fc50d8827118a2a2c24485bf07d902fe53e82e9017e10ec541816507360e740d1443b8b021d4c4c18a7685d30e3c53f40bf994e002c4578aa3195e16ec35785dd1b5612dc2f28cf914fa296454088a91d5638441198053071e1f546fe88e103ba1e9c2a180bf046629f44708053108e2a0a05fcdbf1cf22474649844515063a340b28567090a15c40b9866d03ae076420b8d2304160be415989e500ee36cc1af84770fda17dc70e8ce11c6214dc1c18a211c0a38647168395109612ec232846305d2170c2c08a590faa237417c88bd11822324119875312121f2421d86710e52108c42781f101261e8405f89330fa1170e76b81bb0d56183c2e188f88977160452c87d511ba22f446088c914fa05943a7838f128a17c448487c903d219c421181f1123e12ea2e1c5c31335247e0d180850d6524763ea8a590cce159c54148e18b021d4c4c18a768be325142f884608d0333e43408a7c918f0edc3b18dfb13b60e446e382811b7d1a366d5868c903736cc3f64597882a165a386cdd31baa206c47a8817103e1c341ac468d916228843468536916336ac6e38a2113b6247429b41f589fa07d21f8c08107e122a624a828b11620ffc4548a8291632a044588a590516231c53f8390918f1f9c53b48b1916229fc4df88c707262a0a463c28b118e29dc1ff85511505231e2c0849c916322c41c98a82916322c453b83ff0516154454148b195021d4c327406994fe374c1728907053a23f403445f3939a17ca32dc64f14fd188e53b865b0c451a2e3458374915f307c2ed4879830a1bb242cc66d0d620ef44a8484782ca10642b8483f9b7e27c241bcdfd078636cc3f68a210bfd101e73c84451b7e37f4670848b078636cc3f685f91126051c29b8a211c0a387c47984068e771d4c506885d0f72210439d404182de010241ac53708791fb648282048d03338434087ec82ab07540aa451d99f2340453e86850eee1474409cce10a6d1fb61e1851d11391f9e3a9853f09e917fe6fe85fe8fb71d4c670898119d61ab43e6c157146516fe0bb81750b7d01060ba80408f6b1fd4176cdd51b7e0bb23d3c1850d2d010601980408f4b061424247a18f4e28d2069c75301a60ad426085a68ecf0ac439788c68e1b1dac3b2899c88ff023c08b8112889f29ec34d870d08b90f963ea885915061eec1c98834854329ec50d82790542113c2d2401d803a006c1e080af08fd0f461f283d08e9f237441f473f83562a0a364ca7d045e204a209ce110a3e38647188e2d08251b16001893a8cef1b2473f45f39a020f0a2dcce1d0bf238c444988a700e10dc630983e51c660e541c18070837738cc7168381072a06ea18ace1d1c0e15ca105cd2314f229dc0ee82b7139a16e41e140d386361f6c18a8a73010a0dc43a985968187275c475894304a20dbc15180d301860aba036c06d0415170633689a68b7f1d4c2df44a9947629ea237ca7d08e61fb2215ca7b0d4e17020a3c1db0a6e24e46df899b0c160df2007c00f0c86051a1fbc9390a3a14221b4c36906be12a2197cdab19f229dc64981dd0a121f341978db50a190f9633b83ea85e3130449242d3883201441bd82d284bb08fc178825c86f30a2c28c43419a46279219cc3ff07ed099e2e381c50be5098e2bb874f0ecd08161db8971038b254c6e341c38fce37520dec4ef133506ae3698a79045e05940228570829f19a43df410f919e08cc39f410586f225bc65381da819b23a42158af1069d02ce1a1834102b901e61458287051a296c147878107de02cc54180810ede1244246833914f629e40b28079019a0414540890d12162874543410584b219bc25f8a8080d718a40358242819b00341478a5b0502))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c46488c1087105f60298753046601a438a802b150622a45408113042636ac653800b115e2a8c65785bb0d5e1774691842f03ba05046498445139a25344f2875f1bfa11dc5788eab1c2227bc34b886701aa38e42bf857b1b7e12fc26c89b3136e05f43b587650e2a014c5068435145a1f24212862b114a1b5c37482930daa28bc04287ef0fe21c2c43f417d9dae05f43f084ad0326375445280cb0dd608520bec9a9145e1fac0be85711baa032c0b2821486d333dc203431b89ce25fa176c28105a6047450482a58c5215643d742158f9a3812109c7530a7e1ac406d82b10cf2287a0c9c7e10f6905f63f5880305d903561bd88ee80bf0a1c324402b80d21c5445482330ea6014c53e8a811506059423c8af102260da4029823314fa2a0c45480690e2a2a040b28113108e36fc6d58ca7115e05046498445154632bc2dd820b1b66371c00586af0bba12dc2f28d2313ca1d7c48b82670ae21b4c248848d15e211e4755875306be00ac39a81730cda06142a1848503b20acc02f8349067a0be406a8215097d035638a81130faa0d141a4833d05f21c4410a88dd14fa18943e880010f62094c321880f055a290c10b405f9c7203540eb8a7d150611e40b287151c2237f416387ed1dae0c6a015c35f150629f40b2857108161b4c248848d15e211e438a89ef13fa1d0437689a900be15fc2bd828f0fa62a4c4298a29034623ac1bb839b049e192446f802b054a0ecc31485430326084c0be436994fe14fc06d83250e6a0614158848504b202b40ec8093024212bc29482070c6a1e0446f853304f10c9608a8a1e8637387471882499c2238742fe8e7907063a34453884b1d2618345418e11019615b47028ea30492276a163c44d086a290c3148251064a0c6a124c2e507b1085629887df12360ae20a0c3f911f612744858794822729dc1f6857b093903760b9866d084902fe6d9868c80bf29f4047805f0225028e6ea883e80d322a475588af194e1d4c54080bf014601a453f8dfb0a7e286c3588e8d0282036c15886790f2a09040b784f90e82295469180dd105e12241ac40dd9dae077428f853f0a4638e46d58e11154632bc2dd86af00161d4c06e82811b7e0c3c6498445139a12a438687791cf20b2a0a0c7530cb629da06ec5190b2d01a6051876b0eca148c05f8e39150222a47558dab1c22329c00588af154632bc2dd86af0bba1d4c1c882811b7e01a467b868f0bca050452a8a4716423b5c6918ce109522794675875f122e055c6d982671b8e03740ee84bb042a12a476b8e8d1d5638441878dfd0fda38742fe8e0511e638644538397073221cc716832d0a7639e42ff42159242324c70e84450bfa14dc49c84cf0a7e147c3868e311336229c70389e881bb36ac6d98ce11c2229dc64884bd137218cc1878445058e37f434680d30fda38142fb80dc82832a0c653800b115e2a8c65785bb0d5e17746d580690d1e179467b80bf01460e441408dbf0a4638e454088a91d563844119875300a605040ee821511522a0405180bf07222a0c0a0828f0ea6014c50687b9108621041588a2f052609242c142159dae33846758d010bd21a1448b821507220a3c333895d11f6242c1fa42159926111429b8a411b66099c10a8173030a216469184851bfa28840ea81d90fda381415983d6842b0e441408dbf1b8e0a3c71c8eab13521ff43f587f71baa231c4ed82150a7e09e436d8368899f36ac6fe8e0511e638644538397073221cc71683eb065a271a25dcce119d6055c6d98dc70ea61f6c4ed871d1422253a1ebce1d11e638642fb83d686d31b6401742159dae38446fe8e05019505063a98a7707da199c2bd886680d302fc0518391050236fc1468287051e0bcc1af8e39150222a47558dab115e329c5518caf0b7608cc3a980530dba296c5418e8d02ca11e4178821503ba15c43698141192611144e68369046605940298571082e148c7088ca7115e2a8c65785bb0d5e002c39a8173030a2164691873b0a8612146fe80691dae05740ec83ab1cf20acc54a4369935229540ae839d0c6a09e42ac8a5e8283199c54d8140842b134c53b40a39c22085453f851f194e002c4578aa3195e16ec35785dd1b5612dc2f280a31a4627943af8dfb08ee17dc53e823311522a041b481dd0976324c2228cf9139a34041e18db30fda387471880bf1c72229c1cb8a1b14aa3b5c75580531506211c6df8ce103be22c47028e191c5a21cc1c5873889771d4c32743698fce29da10acca7001622bc5518caf0b761abc2ee8dab096e17940518d2313ca1d7c52a8ed71642291c5278cf914fa02fc71c8a8111523aac70882330ea6014c5418e8d02ca33846758e791a020da40ee88470ae236fc3698917042a147c50d864f03be324c22283c30a6e36cc1338dc7144217dc49088931c3a38c44538399109621cc3558e2d1d363a7470c8737106225dc11d8e0686d3338453e8a8302ca3a34653800b115e2a8c65785bb0d5e17746d584b70bca27943af8cf90466014c53b8c91097a26e4319864f088a0b1c6fe868103e6034c23b8db30bee1fb44498e1d12ea38c470c88a71c0a212c34686ab1b7e26ec20c88b884771e0c362421599f233846758d011cf23a3400586af0bba2a8c25b85e513ca1d7c76b8e391d5638446fe8477042a0bcc5418a7d08f205041c84215992611141e185371b66) (q (ReplayFast.packedGroup 6 0x329c65781dd13be33dc0ed89cd1a02173c6fe8a7d181217340308ca7195e07744ef86930d1e256c6d585e908ee36fc2918685122e155c3b4869b150600140068eab14fe0bcc1788e391cf23a3402982af13e6152c37385a10ef2124c12286ad076e17e444983ab12121afc06e406594fa1da434d852319ee0bbc2a586e71c22124c356847c801b10340f0400580a629fc54187d504a229dc03288eb001a29cc53b803d0b1629645418a7d0d361da42ab843b035e001408583c9055e0db2032c7d514b22a0c53f805300ca1a6c21d81cb0faa162c52c84fd00a606dc2e089af055e0be43fb89f310f5019653e847902ca0d8c3948571045d00363ea805304a229dc1df8a7302ca11e44758273136626dc01e858b14b213f417982f104da0bcc0b28b4111d629cc53b803d0b1629641b7839b073a003433186470eb60324032823f04a608ac12c807b0fa218a435188790f7909b61b684e908c220ec33e863f08c6108c136822f038e15c44fe8417081606143b943bf881a0782128ca59093e29f423c8363077e25720f0c39305a1072e2ab8769093e1a6c539803d07260ffc1b681af0a020f22030ca73127e2a0c20c8a7314fe0dbc0298a590b160f1c47589b900c2250c53b8251035e29f423c8847046607840e58629010601b407080d907ae18ea1ecc79b14ed0f5e179866309d106be53b858b14b229cc34d87690a8a18ec0d78629010623421e3c4fd14fe2a0c1e387f51006275c0dbc36305de11e40db8a7c878f0e4c1418a77093e29f41dfc9690c0d0ed667084ee876733dc29b8ca70b690cf617c833c800f1d343b28705000d0eae76b884c8747338438343a18ea2199c34341b78d361da437385170cf609140db82f914890d8e1cf890906d90ce652a89090f510cd670c8e8d0c1e0dc40dd8e9b1d3a1bf439b89f6863f33dc6538548863729dc3a88633034a0da217ac2950e0107d606d81f485a3060c19c42af94e600f43b4869b0cc60e742a2863b075e0c6a095ca73137604ac1ec4017950200ac3a982af15022a0c00b869b0ea60c7c05b82d1045e2a042bd857f097e160405b8a8302ca005c52a8a0d0ff61ea419a8845084a29fc0e3812104b619b41af82f5099226a2168c2d102420d8c53f80db022a1e521b1c47905e628dc31a834d8122228c4e18574866b1a6c3a98a7706d218cc26b431f802e00ac509431b944618d2168ca81002e1a6c541875314ee196c23c875305e628dc400839f13020da206ec69b14aa28b450689090e96037450242af94b60abc05b858105a229fc06d81150f2909f61d18393067d071e02986d30ae1005e00b81c714fe2a0406d81150f29071e5418a7d002e02dc2c0816500a611e4117857b0afe0bcc1c88335050e0a3452d837706fe0f7c1048635150223c404684bf08ca118c18d88cd12ca121200bc363150629f40b2801704fa0e6c1ce8a811436071c0d1427d84fa005c29f83630d4a1a9c3a9802b14fa0abc541816508f20efc22a82ff05fa0c0454080db12a212242fa824709f2138c1f789650412258c21342df9baa23d43f287e912f109f61b180170d4e1d4c0158a7d055e2a0c0b2847905e60db40988a8107360e7426081c7034509ae52183a0838f1a94351875314ee199c4dc86330f46138c1988623097e0f1a00bca7d14fe005c1178a830ea600ac53e82af06c61a9c1798131098211e41b6839f02ca014c106831b0262119453e847906da059452181c7090a105c1d583b504d618a416f831f04f9005e53e822f00562a0c53e836314fe11e435382f30ea60abc1b6839f03c204c4260839d02ca083418d8016810302041a64369950229dc33389b90c66080c310431b95021d4c53b8667137218cc10184bd0aca23dc489886a83c329640f0831b14ed0d8e3a9802b140d0d0e140847a867b14b4120433b89160f0a17dca5505f50c6e0c2874285db33e42f942e9954612dc0c681dd14ee32442db851c856712dc4b989e5139d0abe4678a0685271c7c261426b91fa2334239845a8493204c49c41b98372069412240a38fd6200c051421589ea0042109c4dd0955081638d84b083c329643338742831b2734174402b80a608cc01588cf0d361a9c53e81d71506167c204818d150a0e4c24a835a83af2a04029823300561a8c35287330e5e1a6c53e8a8302ca12b41f68193945e15c20bec0af08fd05ce13581e10d21044e2bf857b097d042653e81f10a661c8a060c0c1055d02ee3bc82ca80df37f418c83b700de387429d89d2802f29f40b281a30242005600b80150f020d8a034c8a1110d010605b8740805700ac5428a5505f62a02015c06900562a041098a7f1b56329c00588af154632bc2dd86af0bba01a4691842f11521c54540811303ba05046498445139a25344f2875f0056084c6fe84770ed201040908a8315e2148c75582330ea6014c0be873502e6061439d84851dae07540eb81d905660bb46df891702120d2419d8343015e02e471c8c070c6a064c00088df056218a429883e701760da20c9c121017218d40578c071dae36ac0058aa3195e16ec35785dd085e077422289cd129a27943af8dfd08ee148c2ac840719ee1b7423c8643084e0c6c20841098e6a1cec76b866d092212343b587650e2a3aac708820b1b6608146e38e1d1c62092471c87d50afa0ac425f867111ba0cf417c8109117a) (ReplayFast.packedGroup 6 0x18d40068ed70a461a4c708893f1b7e38e450d8dab04a202ec0028a730066147c7088dab127e36fc6918c090b9a0d1c60f85bb0d26077439381b7129a279448b895b0ebe2a0c00682510b8e17dc0ab8db314e624fc6df8dc71506003475581dd1c221c9c60f8e391812231c4ed8e1d0ae6381c18f899a81772a0c0068eab14e6348c76b8e8d0a3e02bc1b28c090b9a189c51b8dfb033e39e405d42518aaa20b42c985351436375416f87eb0ca61cac3f089a8839b2a0c0068eab1c2224fc6df8e3911d21fa448a8dd51bf6338473c847c806700cc0bc8175150609b40e68a83001a09420e6ca7d10c6023c0028093059a059411781c708f2014c0e6426d827e29da128c03302f205dc003800503fa08c64138a5909f21f5406d8951097e189426c86710fee27444db81cb864e2362019c005143629640e58a770ea218cc33387a3150605bc019858b093e29f423c81d3097e0fe44c3882707c9074e3a886a50a6a1b2a0e5c00500a62a0c0e58a7d10c608bc23c81650126023c0e382cd039b209c5418a590faa036c4a88625145e09f20e5ca83001a29cc1b2869b007a001450d882703fa036c31287f711b20c741f441b7939a329c2da41af806615820c1c62b0ad1050e127875a827f26e41d0412785e620e2030ca570f6d0016002817507b200140bc8cbb02ee30d40a981450d5a3a345418a7314fe0dbc6fe895b1b5630242e6805300c2307c1a385bb19c2348c349879d19d627943af8477027e01845398a8314fe014c093847902ca08bc1b181c700d9049e0308e7914b237f4539895b1b56348c60485cd068e307c2dd869319c21e744f2875f08ee33ac0028179197605dc61a8153028a1ab453e8cf702ae0ecc291869b087636cc40d89391dae14342e28e051c3e17f40a187d514b229fc6708e8d150637f46d58c0914e6200c0938eab1352199c6498a2b015e0dc4501853a828736fc4cd8143150610340f041439d56384419a413f9c7224fc4df8391122a0bcc05782871b7e38441bb837f1406245c29d8ca7076e175c70e848b0bfa0f0c6d98dc713b6381447988a7072e18140988165045e0a5c0648965011a23f40e841319bfa381447988a71d563a346d58a7d19ee148c29b89391336133c1f58ed710e6295454d838b19263a4c15d412787260a0a030c4fb000b00140938dfd14e6256c6d58c090b9a00141a38c1f0b761a4c53f8ce10f3a348c4f2875f08ee33ac01e81dd15060dbc0298e79027e30242e68a73000a0d1c60f85bb0d2629fc670879d1a4627946758a831b56014c030847902ca08bc1b181c700d9018652c8e791bfa29cc4ad875f08ee348c67081dd0e4e302453e8cf702ae0ecc291869b087636cc40d89390a1a17147028e1f0bfa3b5c34d852314e6348c53f8ce1007a1c9c541836f1bfa3024179800d107202bc17881311d5636fc18e8465092601841cf83f919263844515833480c329fc47983831dae3a345418dfd06da384423a8e19066a38b44cd839505ca018209fce39127e26fc1c8891505e602bc6df82871c220ddc1bf813f08f208bc14b80c908c2259447e8484827f2a0c1788eab19c229cc3938e8d1bfa29fc6048a7d19ee055c291869b063a36cc40d84931b8e38742fc8e311126229c4258e930c1a037476b81310d561194095412794ee1d4433387a3006705bc01982dc81bb3aac6fe8a9b1926329c51583071c0e183c1f583810c2e2954184407b80f61e944d4407b881a060c0e9406d94fe0a5c117816508f20bcc006812102fa18d41008a4d030a1214032c0c30c510186425812b0d55001653f800505e601846538a8314e60dbc6d58c090b9a03745418a7f000a0bcc17884fd14e60dbc0368b4100ca032451b807b14aa0bcc3ff813f0286096c2f080790d7101ee481891480cb30242e68061194e32bc0ee89df0d2601b44dc8c9303b627344a68a83000a00347558e391b7e39e46fe895b1b5629f467b85231a021a142f4847700ca295476b8ce10a6e29046d9881b1c22348c03d897480cb29f434d806d16822a0c53f800505e60bc427e8a7300ca1ffc12d866d015e262442486b880cb37f453e8c090b9a01846538caf03ba277c349806d1372324c0ed89cd129a256c6d58cf71a0217a423b8dbf0a461a1448b8a83000a00347558a7f1c7239e40298ed719c201941b682af0b9d037653b8c9112d204140ed8ed70d2633843ce8ceb01ba33845418a7f05e60bc471c8dbf1cf237f44ad8a7d19ee148c34d80af1a020c6c1d486850bd20d8c755891708ee019206ec0c9146d02de32081c7134901ee51089d880db29fc00282f3150629cc1b7807b08f2032451b8a5509d229cc03d8a8314fe00141b782f30192023451b847906c60594006803d05e213f402984d90cda06143ff806d14e60802036c72901ba0cfc0e680b70c5201b449a40dd9506059423c8a7300a626bc39481c7067e073411982310c5218ec09388fc81930e6c1ce808080f72a0c53f82f305e213f453e869b00f6324c3a8863309aa294c08585850f1101ee53e869b0a4630242e68061194e32bc0ee89df0d261a3c67b8a83000a00347558a73007a29fc17982f11c7236fc73c836f1bfa256c6d581db139a340434285e9122e11dc03d8a551dae3384032836306da0e6c1ce866314da132432289d70e3a1fac70884931baa11f203dcc090b9a))) (q (ReplayFast.packedGroup 6 0x26f202dc50b0375001e539800714fe0dbc01e8a591506001446780530faa01b42c5888b00ea061403983ff0726154414482910c8629f43b4863b00b602dc3f94073800e001403684fd0faa29fc336818500e501d62c58a59119e28bc087857102ca144453e407385e6162c539836f007a296446785d50bb602bc31d82f901c60e9c02d829b01f203dc25f83570f0201d403981c7035a275a036ca73000e29fc1b78a83000a014c036839f024e01b4486890b104a0e7c3ea8a73000e29fc1b7803d14b22a0c002805302420bcc05780a3000e29640368909000a014c333818501e9028e517810f0ef615c4071815b02c20f0442480a2824f29f40f581e902ca08bc1f081c713fa06140e88121034602bc52d813f1101028e46f83ac80db001c5418a7300a601b40028c0914e617341a38c1f0b761a4c0038a7f19c21e7453487270faa256c6fe8a5915060774467800d024e3aac4ae8dbf194e324c0088077091e11dc05187d514b22a0c006895d000e0014029818514b2233c21d80f4814709f44d28dd51b560edc6d980a31c0a387c2fe843b1dae384469184ef133639e419a406d94fa059411781c700da29f207aca7314fe049c6918ed71c2200446048a730b9a0d1c60f85bb0d2629fc670879d14d237f46d5881b12b601dc23b8e1d0bfa36cc3938c93194e02bc5018dbf15060034755852303ba13bc5248e0501ea39e419a413f849e097207acca709de0df44cd8cf7120e07e42a140b780e60f82003c00514e6001c53e80f51506233c00680b7121a07d205bc7d50b162a0c0b28a59016e19b40fa40f5950629f40b2822f038e07a40f580530faa29f41178a8302ca296403d81d503b204840be83ef00f2068c31a88df0485027e4128742805b060401640079506003404f817702f2001c0fe8230817729643aa89b709ed027e0028a73007a286c4678365015e0c7434f819f04890206115852680671d4405d83b080530d941f78080800b29cc00280330052027a05dc4b913f1027e2ed85cf01b613f42a981f50bea0ac412d809f015e0d9444d8091140d027e53b87510e91024607c84b2805329cc0d78d2303ba0014019851f127e036c7088dbf181217341a38c1f0b7602bc3938e3912b636ac0298a831d1a003405d8eab14fa33e425b8863045e05944f2808f038e1d7c48b802902a605140bc817511ea14ec09f85c7194e324c2fb832f0a121d8c4cd8e1d1c0e38c470c8413114e38b4302887307160e647498ed70432295430b81bf0c1e03d46fd88ff135100a65418033035e048405d8a7d10c6024431a822f0f1a023c23c800d1d563a345398d23007a00141b2851f1c2224fc6df8c090b9a0d1c60f85bb015e38e46d58053039a295476b836d06b616a46fd817f029239e448382b307a626ec0268a1900520b8c1bf809e839b00145398033150606bc05d8a7d0242218c0488635064608bc0b281c70f1a023c0498479001a3aac7468d230a3e24fc06d8e111b7e30242e68347183e16ec0578e39143636ac02981bf0d4a14d40e68a83001a2a6c48486a714fa08bc0b281c7007a286c29a80f51352156c3f887ef13ba2214129859907d1073676b836d06b637ec0bf81490f2239e448384e70566169438f8778837f0ac44d4828f095a096c07840f5830a03d20d7ca770ea218cc4dc8667030e06ba05dca7300660d9400283391dae148c541851f127e036c60485cd068e307c2dd86931c2236fc4ad8dab03ba00346918eab04a2329c2eb89cd129a27943af8917017623d427c85c7048217dc12d81bf00f2087a05dcc0914e617341a38c1f0b7607740198365000a036c1288ca70bae273415883390a4602bc50d8dab00a60a0c5238a4f039a08bc05d817d033e14920e6cdab006629cc49f8dbf1a4630242e68347183e16ec34981dd139a25344f2891712b61d7c541800d1d563b5c34d8523000a147c7088a1b039a055c6498db30ea218cc13385f7037e374c6ea842d102e09b436a41cd9b5600cc539893f1b7e307c60485cd068e16ec349868f0a4633dc1a0891712b61d7c541800d1d56348c01e81dd1dae1a6c002851f1c221c9c30c85b702ae34046d982670bee07341578dd31baa1f94216881f102e09b414f8a1b07d20c9c3a68652853f121c4178519053e0a82141c033150600347558a731a46077476b8523181217341a38c1f0b761a4c49f8dbf0e4e001450d895b1b5606dc4a689e50ebe245c13e8dd501760a0c65385b4850729cc28f8e11127e36fc71c8cf702ae36cc1338dc70bee231c4ed8e1d050615ca0dfccf7139a06fc157ca73127e36fc6e38e111c72231c4ed8e1d1c62229c1cb839910e638b41418e18817704845418c090b9a29cc1a38c1f0b761a4c1b28e11127e36fc71c80bb01920bfc31a42839c0e09244cd427d8fc21fac4d4426d94e600f41b28a1b0a7a0c74122425180662a0c0068eab14e6348c0ee800506723b5c28f8e11127e36fc60485cd068e307c2dd87271c72256c6d5882d04a205e40ba88f5027e17bc6538c930e0610fc6d989e5120a099c6e388c70bee276c70e8e31114e0e5c1cc88731c5a386470383b513350946541812104b218d42aa8005105a164c29a869b14360944396865307d213cc4f985470f2e0d62128cc0914e617341a38c1f0b761c9c002803304a21a6c1a54251992616dc541812104b2) (q (ReplayFast.packedGroup 6 0x26a40e384790da6257440a817d073e131c521878d032e0664164833f04620274121802500760c2c06c407f86de0a5c11f80a5028500e653e822f006611e40b28a5913521b4c53b875113722574198839f121624340f382c9067e20941fe820914862552016c41900a205fc0c0803d14fe0dbc08e802d015601fc1d78865107a06543d680390466056c2b840c794ee1a6c0404039807a29fc1b78a03074a01fc35a80390546034418c404182a629fc1b78a770ea2199c31989b9030e0cc446a803f14b201043ea8a751022038432584bf05ba045c4e4831b09e21304282831302e600e204dca830726103420082c908f2059419f80a7045e29dc319875109ba031c46784490866190c04d805d00c6216c22e890081371f0404d8242818f2a0c2068393045e031a053c8dd0f7608bc23c816514ee18cc3a884dd081a1f543e0809b123a090c4028269011e26440f98a770ea20e4c32180a711e20da20f9c8a310c6113c34d843b0c0e29fa017c6f10dde2a0c1c9840d08021eec017829a821329fc6fd8e050ae501665418a770ea20e4c20684010cd20a142c0858d0b1e11e40b2833f059218cc02c86a7141a20ec11b861f144e0a7c3218a35000226e40f886c7030e16ac16e82bf0ee9016653b8669150610341c9847902ca0cfc20086330ea201644dc88cf0c860cc42b08187046e029c0f382dd03e623c427881a509aa141c2e881e5021208f42d54285850a0ff43538058853f29dc334822f08f205942068209148602744dc824303ce0cc2030c49514ee19a4030858b15060e4c20684010ea20164467898280b305941fd8a8700b10a6e26e8a7f074a084c36e88f109a902d631989b910fa15942af8a11142e094c05a82aa852338440bc4289808a0742004c76b001109be53e8cf70a460c12056c57704de1bda02ac57b0159009e53e847902ca190c42780c7004e18d402a83c485070d7c518427d994e28ac2848d0d1a1e04c44cd871f0d5909ce6df8eab1baa266c746837084df1f744ac426d8aa6036c158896b0fb226a212ec165050e296c0d1817f073a1e42128c7530a7e036c08a82790dba144a124c7530a7e1ac406d82b10e82217c33c879483670d7c1798753050204741bd841905a6257c0d9848102ca058453e830d0afa09220d9c71514b206ca124c41900a21d4c5098867090208cc0c282b102c2121400082a484631b4440687bb0d9908ae54188ec83df18c40f784d480cf019c10341f98cca1bfa0fac1c51271073650082e3083907163938c1f0bae16420e0c69b0ed218ea0dfc01b13b504f63cb84c481170e1c2c840218ec60714490401f827604f43378a1c8033008400f801914e602bc04541af986a1844619415582fe055201bc2db006d06b616988aa82fb199c54183f9145e0e7c19f802682f301dc08784770b7105de1ce814882eb1a8c3368a7482df162452940818ea229644c18811086e0fe2026c8f90a76020402641598a760dc2011c02302b2081c29985a6805b00b438c416d981204140ed89cd02ae29cc53e852319ee307c39380070a922922021cdb51b8e010a0a9c74d0d3104fe12c8535047e052c32b41319a1e262c686412b828a054c356412782d605b4356401b8032006c483410f9b56206a07aca7d000a1dfa048c00500672a1435382fa800f09246da4005800a001c019809114ee199c40a8a5914e623540b789b90ea218cc0c388cf05ba296c278850301ea29dc33389b90ea218cc0fa862d08ba2294370856a81eb29fc17986b9015d024600381ae806729f400380f5000a043c53b8667137229cc3a888d502de18cc0c388cf006629fc048410f800e06ba019c557160618cc0fa8a8f006503d60038a77093e06ba05bca7f119a23f4314808306520c5a03ac58b14a500c6349803114d1001e5398007000a014c03a80b7015d037652a85ec80eb001406e800700ea29cc53f88cf14fa02461b085cf015e24540488a5281bb29cc03a8a7f000e02bc5308dbf181217341a38c1f0b761a4c48a837f06c23844179835d06aa38e45418005001a296c09082870d1e3384691838514d239e40788dfd14e6256c03b847714fa148c67b8a7f015e280c3938c1f1d1a2a0c0ee8c0900a636ac6d9881b1b8e38742fe889301ba051447a853b13b6329c30285d702610376539803d015e1c9c53f836103ba302409580dd1c4a389c28d832b009a28641738a3881bb18147558e31114e212c74986ab01ba3b5a078c40504e501d60028075000e29cc02980af016f07a452d80f080eb29f40038e39150607740028c0912b6003403a84fb09fa2c0c0fa85530aae12fc6538d231c22173465789df14fa148c349803114d218ac75583391dae33dc28f8a1b1d1a233c6708033192600440ed80770a6e24e46da890504ce17dc05b8e79112636ac28689211c3a38c4453884b0d5607043bc4075800e2a0c0068eab14e60d9401e895b14fa0ce476b85230a3e286c71c8e8d03ba00144678c090b9a307c1a380af063a24fc2dd8e1119c2067c6df8d230d2600c467586ad0bde29a40ab848f0b8e17dc03a89391b6a29244638e1d1c62229c1cb839910e638b470c8e051bf6280c29d86ab1cf2212a071ce110fda381470e841304dd02de0218dab0a19028e6048a7314561c9a03acce114e633dc6048537194e175a039ca0d084a1ee2036c8a71dae) (ReplayFast.packedGroup 6 0xcc446a875114fe37f41798097019a0fe447d890b016a042c46786a50bea12b40b8841b08520b2419f82330f1a290c04e824303cd042e00280331a4629dc1fc890b11f633e46708a9b1dae199c46a86330ea232447558a3d1292287c0408c1f0c3206846048e390e4e09d404582e90d02115c1618ca707ee01dc08789271b6a11dc73c8e9d1492236a05ac751141602d2066c03305e629dc4dc866706621d4431981870ede005c4788a0b0636069426a898d132e07940ff86d0812f2a0c53b8005153600bc01982f308f2199c46a87510d36025c1fc88fb121602d44a4869503421b7413c40b588f228dc26581a107f900be53b8751000a199c53e802f11f60fe448580cd016a03860028a7707f223ec50d890b0d3629dc4dc87510c66199c54789950c9903362c484b4816b37f4648879f183e09d4349868f000a00cc05a8d2313ca29dc3a8802f14fa1a6c221872711f6199c1fc890b143e30242db815700ee11dc0878ca7010238e446a89490342148c67b8e8d15363b5c6df89b90c663aac6fe818719c21e1c0e28779127239e406640d38a360a42066c04311b502d6002802f14fa1a6c53b8141181200bc648879f183e09d4349868f19ee189c53e85230bbe00141a083890e4e16dc53b87510d36329c6fe83f9121623ec54d89b90c66199c0c388d51d56348c04087410342384405a8521092500be53e869b14ee26e43a886330cce061c3b78a47149e033450d80db01a6154c4738557005e14fc27186230daa0c0c25f812f0ad100be473855314ee1d444dc86330cce061c50d8143012200bc256810a81a7033450d8a7d14ee26e43a886330cce061c46a80d301c214fc2d88a8b027a0c0a070cca701c104be36f89f8805f239c4868451048a1e5c3d58941043600bc59b880682171a6c1d8845d0f5610b440640e194fa1dbc06680d31bf629dc4dc87510c66199c0c38331148e293c0538a591c72001453e852319221e7c60f82750d261a3c67b8c090682189c2ef83890e4e16dc691815700ee11dc08785f914ee2a6c76b8dbf1d56384470e8e31114e0e5c1cc88731c5a38647028043127233840e240d394b21dbc53b87510d3626e43198667030e00cc04b891505de23a453b862d09ea215435d40cd94b2293c523876f14ee1d4453e869b015e2a0c4dc86330cce061c0198a7f06c20bcc47f835111d2025c17780cd0aae1da41e4810b085a1eac35e887f112a1982066c00514b21dbc53f836114ee1d4453e869b015e00cc179835111d223fc5278a47137218cc333818711aa03342ce85ad130209e42908a13048a10b40eb840e819b329c648879f183e09d4349868f19ee189c53e85230bbe1dbc0028c0906820e2439385b71c22296453b87511bfa26e43198667030e0cc45238a4f014e2a6c7558d23016b38e453e852319ee3b5c0ab8077021e026c23b8e1d0bf227aa053c4930d12034a04dcdbf008633840fa4097800a29643b7836114ee1d4434d80af00660bcc1a888e911fe293c5238a9b137218cc333818711aa117c26584c10b5a0c6c26a8091131a10b44044005800a1254019406181fe0d4a02cc27d06e101064308dfa806b1e5c4bb83d4805f239c4064017802e0242002c00501362a0a002c0050065003e0c381a50c5a0912002c4dd008229dc01a8005150610340b2839308f20b2401782fd07de03a40078265012e05440a6402f800a2a0c1c9840d080229dc3a8863302ca11e419f82c909ba0d94020803514160dcc1bc80a7031608dc017806114b20162020ca830082026e0068032808300cc05a8a7f05e60bd40208005137e026a05aca770c6629fc2368751000a0bcc1c9893109aa174c22b8479052e0594206804106c208bc057818f03161f0c14c824d13721c94198856103ce00fc2d6853301c203b4103404194fe00cc54182f3000a084c49889bf06c20dcc34d800d14ee1d44319866713721c7426a81a5030e1b7437186e5048a05ac45a81fa800b001424a8032800b29f4097800500822a14516823880832a0c0068a770c661d44541840d015e001450d8a7d06ca0a2c33389b9030e050c0208a7d0ea218cc34f83b080830de406684d1105e24440b0888d048a1bec3e3400594fa29fc002829506c224b42a6877e800b29fc1b0812f14fa02bc002828b06aa1aa417b83ce800b2a0c2068a7d0efe04bc0f08a7702d601040158004808329f40978a830efe10340f08a7702d61f541458a8314fa1dfc20681e114ee26e43a886670c6629fc3b2876b025e15842b1818711ba0d840be858f0b1a160445b82dd09e2126c28284bf0c9627240b980b50b1a29dc319875114fe1dfc179869b0f561ec408588250b46096c0428a590d36010205ac8d9101a083c11180b5104607b4170417d94fa1dfc20681e114ee1d44333812f10cd05ae33387510d361d1a09ec3e9027905166fe8e0502d638640a2897482d738742fe88931bfa3a3470285ff11e6386429d88a7065a279a0a1c16b062104be0578a8314b2126453e83790c3623a401989bf001a0c044c28a7f14ee26844cc8a1b111a1d44319818706220da2038ce7900e1045e6048dbf074503666918156814b014453e822f15060294068ca7d02ca04ba052c92314fa2a0c052816508f210640bf81e904d502ae3e381d10da6220a052ca830c6a098411f403b852e1eca012ca7d02ca)))) (q (q (ReplayFast.packedGroup 6 0x3a340ee8eab051e01243018e0519c20c7470f88f30a6e229c49c884b1d26183404340898eb638441278e1d1c62338418e88a70a6e22c442589391c0a3a4c70c860d1c5a021c43989a5061212b430b825b0c5615a4307823f1336191409581270371021e1ba8e111c3238b443983090c2e183c4cd8dd50d5a070c3f1897c80e700140198039092e0fe46d58d2319261e7c53e82b70d261a3c4f289c11dae39e46fe875f08ee36fc0028c931c723a347558ca7007e082c0878db31b8e01bc4ed801b025626ec069406f9c7237f47028e110195012621e8ce10a6d00e653f8a830072003e01982f306c2032400180af045e0a5c48a835d06aa0804090837f0f020a1c52d825b0082023452a88fd02be003c07f8a2f0a5219bc0394039800a3aac0198e390072256c53f836105e629f40578351009223a4266869b19ee000c01e8dab19261e7c6fe8e8d03ba384469182b70d261a3c4f2875f08ee00d452a87b90012329c338884310820ac406e89a902a626dc1ba85f71cf2224c01f820b1b66043c70e8e31114e212c749860d1c22148c6d58dbf1d1a338418e8537116224e47028e191c5a21cc10c86170c1e266c6ea894f0d5a1f8c44f854f083d00d64ad8dab000a3aac76b8ce11cf233ac06c8dfd0ebe11dc6df8db31b8e00d2024cdab19261e7c6df8a7f05e62a0c50682f11dae00446918ce11cf236cc0588dc70d1e279448b875f04ce384401acdfd021e051401a812b13b501061798361051a03240ae403f888a179c0ed4039800a00cc53f82f306c22a0c00187510c6626e454d803d01e200fc00b847902ca032447884e9128a0b141018565094a118c0f581e914b6078c12986b714d60ab428a89930b0e017c06b88210332069c11687bb0072201a01fc95b1b5600141fc8a4f148e2a6c76b8667137218cc3a88dbf1c7200cc53f82f306c237f400181dd1d5629f434d80af099a136c6538ce105b21a3c01f8005006629fc17980af0d720a1c541828d194e256c6d58ed71b7e38e46fe800303ba3aac1788d2313ea2794657875f13be11dc1c2810f1b66371c73c80410256276c7088144808336fc6d98dc71bfa256c3af84771c2200d201fc71d0ba613540d287050d5a39e425283750bde094c23b8e110bee224c67082d90d1e29f46fe8e8d1a4627d44f28caf122e277c1db806f028a1f6c06f40398da6073a01acdfd021e3a340a289db003600be28d89bb02f1003e0bf81610f8d000e0078a1b00062a0c20c800514ee199c4dc87510c66061c019802f007e01041cf890d0592074c4568035076200e2020c005007e296453b866713721e6431e88bb0fba1f3a01fc033000624fa017c00514fa031c0018033127d003e0018a830832001453b89b90cce0cc40198a7f001e125c0178a7d08f205940208031119e1a8c35288ad12ba0e7c48582c904be209401f8742808302bc53f80330006035201fc23314861e3404e8243009222e2018c4970cce1d444a488111176163425f895c805f001401982f300060a04063892a801f00cc179836100060a040884003800a29dc001839f07f229643b789b90ea218cc333818700662a0c1cd839d001e286c06d83690a7a050c53e8029048e17d4365400f800a00cc0018a8314ee0e7c1fc8a590ede29fc1b082f3019229f4001839f0d360c6c002803314fe2a0c53b8003073e0fe43b78c9114b2198c4dc8ca70d5239e41ce87510c66199c0c38331149e291c0538a9b1dae36fc7558ce1005e32443cf80b10d1e00cc53e8e3914ee26e43a886330cce061c4ad8d230c6e2794604810503b63844675800e805f1e7c058868f14fe33dc3138a7d0a46177c3548e39183e09d42228e11006233ac1c4800f99ee340453f82f315060bc42608a7d0a4637f43c0897b10a20a7403b848f1b56374c23b847c800729dc0028a9b1b7e199c46a803f13721d44319818719221e7c0198eab150600bc0b28479012e286c06d800f11f6000c00780e1012d000e67c808b0d4a17d41f684ad048e05c41b28c09083636ac0828ca705920cfc4ad86930f16076c01a852f139a0634680875f122e286c31982c9006a2a0c0b28479067e14bc00188cf08b203f473c8dab19f2147c7468ed71b7e1d446708537148236cc13380870852348c11989390d1a1e3452180210e3602742fc84c3120e384429e899b1c3a1de43988e0706e201041ea4087950611e419f88cf08b2282c1b682ff05fa03a41328257011211ac12a8469026a04cc09b8125025222240598086811729dc00288fb07f2036c33388d50ea213d454781a10c99003e002803314ee1d44319866713720cc46df8a9b1dae00bc04b876f002e296471c8a83019a37ec05a800f1a461a8c35284ad1c22036c2fa8dab1922188c60481050216263428f895b0f3e1a4c3c589e50ebe11dc2fb8cf91d1a061c7558ce119d6340404589670f560aa444e8e791b66038c0bc8dc7037e059a045cce119221e7c60481050d261e2c4f28cf914ee307c30c872701161a046d98a2101c5042e541816514ee26e44d586d30592120c0f3400f805e025c019876f002e042c4c689970da229dc4dc866714361d44319800f0f2e086c1ea410b94360c6a05aca4f148e286c53b866713721d4431981870d36050c1b48633131a265c368842d08b9025e0028033150600bc23c81651d1a29dc54d89b90cce) (q (ReplayFast.packedGroup 6 0x32bc4ef86931812175c4e6894d13ca0b0c53f8019052e08bc0578a8302ca11e43ea88dd1b7e0d846fe8e8d0242338431a833b021e01dc23b80470012005c485890d104a000c53f83610d3602bc00c8017005e0014486890b0016348c60f8aa303ba002452c8ca7195e277c3498c090bae27344a689e51bfa338419d810f058601dc23b8dbf0e4e020464984ef0086381470f85fd08763b5c46e8e8d1d5621a46d58e7906e209cc4cd8dd30a4a207c2a7833d027219bc31288670e8627443f187550de210c443f404799f2071401f890b1cf201246d58db31442381470f85fd008d012654188cf0d4a083431286d303560cfc1e5809d0d69011e4848ed718121c9c6918eab010200bc6498058807f29fc14b8a830c6a08bc0b2847907f200d436980870e52030c4758881036202ac0c887bb0f9500d614b8a830c6a08bc0b2847900e6196200bc0050066000c00580090d36020453f82971506048431a80af02ca11e452c87d506c2005c2468491068a012436980870e52030c475875b110200ec0d881e90292064200bc0090d3610ec53f803300160a5c5418003024218d40578a590faa237417982c5002e05740788a5b00be1c94469837f0da60122005ca7d001618dc0048a83001602bc53e869b0a2219b452c801f00ea162c2a280030382155c3b488dd006629fc1798361007a12cc2a083a701e603dc49e82d7090a03d425f87d103aa2204248834504a6011c141400b94fa002400580258afa16043a9869b000a1f5446e8a5914ea05d450a866f0562075c17c84bf0f6222f4338880d044216bc464878f04f1002e60f8aa300060774004800514b2329c65789df0d261a3c60485d7139a09bc6fe8d2302ae043c0058cf714fa148c2ef838900ee11dc34d8081192605b47028e1f0bfa1c9c21d8ed71b7e3aac73c8dab004900be74e88f9124e24a408c88c2804b30246538dfd1d1a2a0c0ee8ce101460dc43098e9b1d3a1bf41ee89f70f06016a004c0af006629fc06a8003007a256c004839f000a242453f8a83007e29f46708033005e00d4486890b0b12329c16c8d2302ca11e476b8b411c720bcc1b08eab045e3844012875300de0adc3c589e51b5602340088411109e040c08083530ae20a3c12e841b09ce0eea012ca7d045e329c16c88e71a4633e476b803314fe0bcc54181dd1d5630242e68caf13be1e2c67589e51a0236ac04683c303b6324c33387cf0fb20092017c009000a242401f8ce1183e2a8c05880031a4633e401a8ed7121a242c71c81dd1d56256c7088dab005e1e540378c9304ea1e2c67589e51a0202341e18ca7088900be53e8ce1183e2a8c0588d2319f23b5c6fe8eab18120d1c4ef878b13ca1d7c23b8ca7005d01be33387cf0e861f640eb81f8805f307c5518caf13be33ac73c8dbf1bfa29fc7468c090032175c19d802f1b8e001c6868d0f026224dc38f89f70a7605e201fc03500122424486890b1b5601bc2c48651007d01be0028009121236ac34d803500de050401f406f981200140018d2313ea00244848ce1016207741a389df0f3a2794675895b1b5600d476b8e391d56329c2eb833b1c220232035c2f30d7200540204035801224241cf803314fe0bcc541876f0d720224653852314fe00cc179876f0d720024486890b12122a0c143804119c233dc16c8a5100de00cc53f82f30ede1ae4541800912120a1c020806b1c72000c0ee8c1f154638446918caf13ca277c01a408994fa296c162406f8aae1da42c4869b06c200cc179835111d218dc0b78091127a12ca004c009006629fc05780d480d700cc53f82f306c21dbc34180ae80730f6c4bb87370475002653f80050066002414b8a830006048431a822f015e059423c80390922123424b82f306c20224045808700d61a9c21a844d058e218c521848501fe03ac0228897096601e42518149010a025a035c00500662a0c53f8361001202bc0448e11000600e424b812105e61234248808b08161b4c6fe895b1b56348c1fc8c930f3e0adc349878b13ca1d7c23b8cf9194e0a5c31a822f02ca11e471c8eab1dae33846758d0100de111460f808d002222744318a430202040c0358353051e030a035c41d126e00f40e6806a80df36fc67c8dfd03ba0bb429b810f1b6628840374097953a090a046cdfd0ebe11dc6df8db31b8e00ba045ca7f052e2a0c31a822f02ca11e419f80730f8e009c32c80b7049e0c82039ca8302ca11e403940898006048401e8005006600e42468491092e0fe46d5800914fe2a0c02486d3007e28343dc884310820ac45178333095a096c01d403f9bfa256c6918c930f3e0adc349800303ba0014653803f139a25344f2875f08ee36fc71c8eab1dae082c6d98dc71c2200be6fe810f1cf23a340658e0513b6006c095802e810f00f44a3817f145e0f8c01d89dc8093000c0908a8302ca0014019847914fe0124039c94702fe01fc26c404995060594019847914fe0bcc1b08003015e08bc14b87bf0f8e012c31a82c9067e196444080b706ee023c31b83b8801338e40028033000600e424b83f91cf229f434d8073141a1ee442188410562054c00480dd136626dc1ba8dfd19261e7c69182b713821a4c34789e51b561d7c23b81dd194e00fc4e68157021e17e44498dbf1b66371c01e852319ee29fc1b08e8d1d5604840448a0d007a148c53f83611bfa) (ReplayFast.packedGroup 6 0x15a41478169032500b604885eb0b16162412d889a801733dc53e85231812173400181dd068e277c3498a51194e175c4e6826f12b60014019800b1a46055c03b8dbf091e36ac6d98267007a0d940578727183e002419c8ed70d36001c28f8a1b1d1a3aac670819f063a071445886ad127200844cd85f91c0e387c718802d1c7200c464986151c5a06ec1ca850b072e37ec00c8024805b29f419c8ed71d5615ca012c04d00e1002e6538005001229f406d802503fa18940028b37001229f401281fd1b7e000c60485d703ba17341a389df001636ac6d98dc719ee148c3498a51139a09bc4ad8077091e099c048803d06ca02bc3938c1f06721a6c003851f14363aac670819f063a071435689db004217e401484bf12ba324c6918ce11dae302449c899b1c0e387c30a81bb1c2213fa014c9c913a207f4413895111ba02ec34d8a1b0276163c13d812d0e12297445f83f3064e0b3c3308a2504e21694494892f09b1009667b8a7d0a4630242e6800303ba0d1c4ef869314a2175c4e6826f12b6001400580771b7e123c6d58db304ce00f41b280af00120ce476b869b000e147c50d8eab1c72348c670819f063a38440e288b10d5a17dc49c802113360c5200dc6a9050e0102003c3650036239c00485531506001c53e8165006611e43b7809114b2036c50d8003015e034411781210c6a0fc412d817f03d2109c257865f095a082419184e7012603bc11881f70966037c0c48204803700140198003000e29f46918c090b9a07741a389df045e2a0c06880af02ca11e452c8e3914aa3b5c3b78dbf0012147c50d8e8d1d560d940908e110c6a01ac6fd83f102fe07a421381490412290c73c84e7120e36ac15988f90a7604643ab853d0525001e0048007003637ec001803d12b60d9400280251a4630242e681dd194e32bc4ef86930ede02bc34d8a591c72295476b80db1b7e147c50d8eab19c2067c18e8e110f3a33ac35689e50bde11dc2fb8dab122e0edc70e8e31114e0e5c1cc88731c5a386470289db1b8e36cc19d81db19261d44319816f09aa24343708568804f0e6c1ce8028804b329c0038009003637ec001803d12b60d9460485cd03ba32bc4ef86930d1e1dbc057869b000a296471c8a551dae36fc004851f14363aac69189e519c2067c18e8ceb0d5a36ac0ab85ef002e043c23b85f8803702bc3b4869b01b6000c1b0876f14b200cc179835101f2037c259808510de281a003cca7000d005e6df851f19c2067c67586ad02ae36cc6e389db01c5001e1b2800514b21dbc7088c090b9a000c0ee834713be1a4c2eb89cd129a189c2ee8d2313ca0e240038dfb015e1a6c71c8a551dae36fc004851f14363aac01e8ce1033e0c7419d86ad00ee043c23b8e1d0bf238c44538397073221cc7168e191c0a276c6e38dab1b65002e0ee89cd1a46055a003c76f015e29640018a55150600cc0058c090b9a000c0ee834713be1a4c65385d7139a253431385dd1a4627941c4876f015e001452c8e1106c2148c71c8a551dae36fc004851f14363a347558cf702ae026c03b848f000e008413385f91c3a38c44538397073221cc7168e191c0e005c3938c1f0d36148c00d8119022e0264461401780323b5c28f88f91cf22752005c12100d500265418003006629fc005804f0012029400186370d3606cc01940098066000c005804f014a1a6c53f80191506002400b80030066251c016401788320a0401b81ac8017002400b80050066000c01286370016242c01f88cf0d4a1894459400b8066000c0058025002e18dc5418165004e0e6c1ce81a2804f009c46780330016005c01286371506059423c822f148600240138005006629fc1798a830016282c1a28a590006059423c87d5006a014c0e3806500f500d6541816508f21f5452c8a7f006a06044a3817f09b228bc03f403f94ea1f7c1584027800a002452c87d50ce200cc001800b004a05d400b86370ea6162c54188dd14fe0bcc1b087a704c629d43ef822f140e19bc158876d03ae02b43e880010f62108446088c904a61c5c3698a910942009c50881ef051a0b84156403591ba1f541188a5907f200f4541816508f229fc32c86d30e52030c40288eb0c521eec15381b10f96085a012c003007a002400b858b1506002c0b28005006611e452c87d511ba29fc1b080af045e0a5c09080190c6a00fc48580250092011401e84fd0bb600d2022c0450da6105c312880505ae1eec04283a7079a037c114811a808b15c419f80450202025435a4035897e18ec1d382d6804b00f42c58a590d36007c0e084bf074e09fa00bca8300160594002803308f2000c00487d514b229fc1178297002e00940908635006a2d044858047119e1a941068a430562189420d81ab067e25541e5404782ea16043a98a75140e19bc4c781d705f2011a01aca7f000a00cc00582971506000c00487d514b2005c090863502ea0094117816508f20bcc1b0804b119e1a945058a43068a00d4017875b145e094c33787d08097001401980030012002c5418165045e1f5452c801714fe0a5c09086350b0205d4012875308f2237453a8a070cde075c17c88bd0b5e09e402386d3006a020c031885a808f16043ea88dd05e6108440282b10f7619d402f80c4805f2a0c26c8729030a15c432c804b0c69005e00280330006002c6918c1f154607740048a59194e))) (q (q (ReplayFast.packedGroup 6 0xac448c88b2801700cc0078af1092e2a0c005816508f2000c00480070a7e1d4c50d822f01b6005c0688019051e1f6439e85f50c6a0c94158805501260074103801b0a5100660198a830012001c001800b001e125c00b80d101b608bc578816508f214fc3a98a1b024218d400c866f056217d402a80930d920074103852914b6006a00cc00500060024003800b00662a0c23c8165001e125c1178017071e036c5788325003200da00dc02304f2237c10e4019919e290a00bc69b0491003e007800b000e002406d87d90bea0944014400f8012001c1c780db1506002c0b2803308f214fc3a98a1b000602bc007812107e2009c0bf81e9084e0c8c273848908ae215c26185f5041215bc38d400f8012001c1c7800b001e2a0a005c007001200cc53e869b0016125c124400b94fa005c53e80070c6e002a00bc033127e296400c400b80120014003838f1c72000c4ad83651b5629f419c8ed70d3602bc545851f143607747558c1f154638446918249194e291c5278caf0016036c3588a8b143614fc542875307220a3c13c81150482144c2b781d706b20fa421687970f56129c406880b044a235c361400b93be37ec349868f13ca1d7c23b85f7002d001e0038003045600140048a7d0016001c019893f03fa02ec413869b01b6254431281530ff227444e481ca80330024019893f03fa2a0c001804f05aa096c0bf8277104e036c4a8809e8017001c3b78a590e89001e5418009000a036c00380330006002c00c8553003e08bc05782b102ca11e41b2803d003600945788031051e1f543ec83530bea03e44c482c0804b000c00280330052009200cc0050012001c019800300162a0c0b280af003200bc3ec803519260d940168af10faa0a3c1a983771c22036c2fa8e3918120b0c69185cd03ba0d1c4ef86930f1627946df822f19c236ac3af891719f21c9c60f851f1d56329c2eb81c505da36cc1338a210bee008470e827d1c0e15cc76b844d10c603fc0768571058212cc06f840b044e0214544846f04f100d654783f8805f001c60480050066000c00582c31a4617340ee834713be1a4c00c878b13ca36fc541847902ca02bc1178365007a006c670802d1b561d7c48b812101a218d467c8727183e002406d851f14363aac65385d7038a0bb46d98267144200842fc8031030a199c336866f0562196464985f5077a14d4072827d04a639e401a8909089a00bc43188eb01260af433f86290e56092c09f40359d1a3b5c01a8dfb1c0a387c2ca889102b100c62488af1091a2a0c23c8165015e08bc1b2803d003604840688635145e00dc20082c90cb20d1408d896505820284018403782422a0c068863506ca08bc057816508f228bc4d48571067e19640d5824302fe025403c8060805b0244005800500662a0c23c8165015e08bc1b28003007a006400d812101a218d4003800901b6302450d8ce11b5600a401680250d4e2a6c484882b030a0ac401786590a6a23ac02b82bd0c52033c060402d800a00cc00182c31a4617340ee834713be1a4c3c589e50ebe36fc48b8e1102422a0c068863519f208bc057816508f2002406d851f1d56329c2eb81c505da36cc1338a210bee008470e802d104e237401281850cce0ac432c8535059a1b4c02b8093100a094c2948877049e151a014c365045e02bc00480db14362a0c0018033051e1f543ec821f069e17d412d817f084e12bc07684ad09ce12cc387402582422a0c068863506ca08bc057816508f228bc4d48571067e19640d5824302fe025403c83ef01fe0d5a00dc05d0ce602a200cc003007a0d9460485cd03ba0d1c4ef8693015e1c9c00380050586307c6918dbf0012147c50d8e8d1d561a6c19c81b71dae2534670819f063a279435685ef1b56245c2e3801b0faa38e470885f7006e36cc6e389db004238747188109114e00641cb80248037000c01e800914360d9434d80050066002c19c831d015e067c3568dbf000e302416185ef1a4617340ee834713be1a4c3938c1f036e25344f28dab122e171c00d8ce11dae036c28f8eab194e175c19d8db31b8e276c01085f9006a37ec7028e1f1c6200a433382b1192607f42778e3913360f42014cdab00060774005800500662a0c004833919c230242e6834713be1c9c60f80070d3606dc6918ca70bae0cec6d98693129a27946df8917007a286c1b2831d015e067c3568dc713b6008400d80351bf6381470f851f058617bc2e385f9045e05944d481c706723b5c75580291c72042201bc5cd068e277c3938c1f036e348c19d8ca70bad00d62488af1091a04840578a83052e18d401a840b145e06a4333866d0cde131c1de81e90076039201ac12115060a5c31a8019045e02bc0b284790cb20b240bf811b00f200ec1608031832a278200dc003007a002450d83650d36048400280331506002c23c8339063a02bc0cf86ad1dae077460485cd068e277c3938c1f000e06dc2918693045e348c0b28dbf0c4e147c7468eab012238446d580291c72006c1f88dfb03d239e4165804d011e19cc10840298d36036c41380bb03fa0ac4312815313a2272401484bf064e090431585690dea1bcc279402d9dae2a0c71c801b0211002e541800901b6001c53e800b0aa6007e34d82b10ed227b4001898905820d944738557006603cc08f80f701f200b45788511003e28741a984bf0c56) (ReplayFast.packedGroup 6 0x93c072400f9bfa043c013800e803719bc3368a7905f229cc2c087d511ba2a0c01980d1024218d4002835f128e29f44768165045e11e43a986590da6006c503802b0842201415887bb0cea1924062401b8faa29e446e80d1024218d453e88ed02ca08bc46786a50bea12fc00087b10842275c0d1801b00a623ac3c88155033a14aa005cd23180e173453c8ca7007e1a4c53b81dd1926076c4e6894d13ca001c1768033092e29ec3b88077150629f4476804b1b7e034467c8a730ea63a3424a81211d5618d4670803b00162a0c53e8165045e11e43a984970a7e11c403f88cf0d4a1e3452184ad010d002e6fe810f004e002c71c800f9bfa348c6d58db31442381401488a7072e008c03180390c0a007c7518e790fad002e5418a7d02ca08bc23c87d50b0227f451783fd0e7e1e34521804c800f2a040028a730066125c53d8a7906be18dc1798a771506003c4a38025023a10641bd82810016257c4f1823304ee13b4003830c804b301c6538a771926076c019849714f629cc34d84950416003c0128005150633843a9803d1d560d7c31b8c1f00a219bc336894714e629e434d80410afa0d1446e87d50b020dac17c82b1097e04b43388869046600ac3d884210b362324460880d0da6094c54884a1055a284439082e080a338e46d58dbf1a46301c2e68a79194e00fc3498a7703ba324c0ed89cd129a27943b880771bfa11dc08780271d1a36cc6e380591c0a00a445383970046018c0288e1100d500766df8d23180e173453c8ca7007e1a4c53b81dd1926076c4e6894d13ca1dc403b8477004e29cc67b803b127236d45248e0500523864453839700460074031805b809e01ca028cc0714e60cb402785250379003e6918c070b9a29e4653803f0d2629dc0ee8c9303b627344a689e50066125c53d877114e61a6c24a820b00ee338475580050c6e307c02087531d1a29d4007807f0e8227bc71c8dfd0afe15ec06a8477097e36fc26c89b713660dd46d58db31b8e0164708806a804b19bc42c401980be044c1fc400794f2106434d836b0f4e0d2411987af1155001653f8a7b000a286c540400594f629cc0028a7f003220a441682b1002e1d4c34d8b3b0a7e169c5408705017a0ef43ca800710ce0d6452387970f5610b426284a71196058a00cc00514e62a0453f86b114f61d4c34d853f08e201c406d8a1b0f0e12244a88795095a01e41204017949e0102002ca7b180e173453e8033002e338401280b11a4607a44678a7314fe14fc3a98a79045e2a0c0b280d100a236fc28f84791bf60e3c3c08a8101b6020400c827908e236ac53b8c930f2a10bc006812103460414755863507de237c3c58a69005e012c08785f900b601fc0c2866f056201841de86750a66001202dc03307de29cc6d58db31b8e1d4c53f853f08e21e5450d845704f21e0402d835513b60d9c09381b4802f29cc53f853f0ea62a0450d80db011229cc0198a8314fa11e453c822f0f1a29fc4278093002e2a040418a7f01b60ac43a986a70d3a160a041c0db0562286c0b28a430a7e1d4c068800d024218d423884ad0482001c0418497010d022653b80750c6617d43654087935228bc39f804c8107059453f832306b6122432a88f712c101fe29f875301b629c202dca7314fe14fc3a9851f1bf611c43ca805b1056209c71c804880b729cc3a98a7f0a7e169c22b817b082a16f2028ca7300fe29dc0198a8314fa29fc53c8419045e0144005814f14f62a0453e8165039214fc53b875908f226e431980810662290c02d896c8103233c27a407f950623b453e4033806629ea030c06114f100ce0198a8080f70d0c539405580aa29da03aca770eba01d201cce9b1d3a1bf401c407989be0912025cdbf009501d633584e280e729f467b85230e0d0106472804080e3286c0ef403d8a721e1201dca79194e01c2011c9fb0c1200ec00fc02309d6007c38a803c807700ec752407183ba1102035c81b004e3814035406f8efa013c29d803480db1a9c2bd884310ba19d40498862805b00a4016406b8d82386445383970039019631a8a36808b39e4018401d90ea27ec3048023066e00742758e790089018e309886c805328fc01440279c22009a030c1d90511016e0ad805a80bf1d64333886680b71e4c0e440258162009202ccdbf0086276c30584ee80af043c01a40558926029c317899e809f048c0d7851a8097123c025403f807e041201dce790df100b61c1802c803f007c01d40499c22043c36088a7072e3814024404d9506059423c82c9067e255201bce07006d012e4478266809339e4018402d9c32183c01640479b5602fa018ce111d1a386401488a70fae18240228030805b3a3454184530fae182401182eb003a13ac7518ea51d363a7437e8e9107ba39fc4fb802c808b3a345418ea31d4a3a6c74e86fd1d220f7433b400380062a02020c76b01f500fe3b08a6e807b007419b4031804600c201dc01d05d500de0138e19112600a430288a7138900d62fb86c1112601b2018c2eb09d60072017cdab0ebd00b671683808053387c71940279c3a17ea012c6270bb9008e76b850e803f3b5c2e5401d9dae172200dc9a3015500664678214802f1a9402a400f8d36054a005c28105a500262bf81f8800f1f642b740058126081a001c007001615dc0028033000618dc0048553001e125c3a980db04da)) (q (ReplayFast.packedGroup 6 0xcc541800114e6001c4df8a7b0726160453c890f081a0b4453b400195022a0c0058a7d14f20594117803301a20014539800706be0bcc23c8001153629dc090863514f61a9c3a9800914e6002c53e800700662a0c54d8a7714f61d4c3538a0d14aa059448487d5107623742c0855d02ea1e9c23386710cfa22f4460842303e209e451a853109ce0034213810680130e440048a5b02fe05dc2bc8a4300c2139c0a582430856004a005ca7b1502001c539875314aa1a8451689090f92210c42082b10b061384471400194f22a04539803314f62a0c003844d00da002c0b287530d4e00141af8447089610d424b801d0002283448486a70f72210415888e3143e1bac0c1400181a20004353807f10562542000c001089610d412d891f01cd0006256800d000218740d189650f8a20cc31c400d8562160a005ca8114f600cc24b8a73000e29e453e8753150611340368a2d0d4224243e488410562287c27088e2800f001c54040098f020e42003c007000a00cc5418a79001229641c8828d0032002452c8033000e00141c882811a46301c2e68a79194e00fc3498a8319c217643ce89e5005e33ac6df828d137e3aac1798e39149e291c5908a7314f61d4c254801114f629cc31b8c1f000a2a0c003800914b212a4291803307220a046918c070b9a29e4653803f0d2633842ec879d13ca00bc6758dbf050e0a344df8eab05e638e40ee800b0c6a057467b8157009600341878dfd021e39e4007400d80122a0c0198a59000e00141c8828d001618d453c82871a46301c2e68ca7007e1a4c670879d13ca0a042ec802f14f633ac179815d02ae012c6df848f19ee07745398637183e148c4df8eab1c72324c01d89391b6a010c0108027002a148c00640158052229c1cb8e790061004653b8c9100ea235418781db09ca37f402a84771c2217dc0088015002d006653e80d1002f296c032401584b212fc0f582f106d1004667b8157008e0122007c0271c223a34603800f14e5002e53c81dd14f629cc31b8c1f000a001c0048a5909521a6c291803307220a046918c070b9a329c01f869319c217643ce89e5005e36fc143828d137e3aac1798e390ea63a3405c8e110016190c1c28cf700960044649830f1bfa043c73c8027001d00466918c070b9a29e4653803f0d260014003800914b233843ce89e500660e4414085d9005e0a341438a7b14e61d4c71c82f3137e3aac34d84a90c6e307c05c8e1100160e140258dbf091e190c67b81dd0a4600ec49c8db500860084013800d0052229c1cb8e790061003e44980311c0a010c49c853700de16d2006cce1180e381c6d58146801729e40028033150601f429d8e79001629e40ee8523180e1734653803f0d2633842ec879d13ca00bc6758dbf1d1a29cc67b8157091e012c0068939007614dc64985b5061e013c6fe8056801b3a346da80430042009c01a88930a3e1b3c0224009806629cc00282f314f229ec3a9800715060d7c00e80150d36002408e807b08320a04240816108050026002803314e6006c53d8a730c6e307c2918dbf000a0d7c01982f3180e173453c8ca7007e1a4c6918007150607740068eab0032324c3b881db139a25344f2802f00120044247804b002e38e41aa8ce114b633dc01d89391b6a010c010800f004e00a445383971cf200c200dca7710e226fc00c4015950629e453e8165045e00cc23c80d1000a0d7c53d800714e600340908065119e190c52d824f002a29d41c7801b011e019a00ec00500662a0c5398a7700ea199c00e86a508da2a8200ec49d0d2e15ec4df8aa0802f005c34d8a790ea605d42c087d514ea23741b5857d10d219bc158802b05f212fc3e887b1084208d445e8253119223043308a9104f2289403482b4801f148c6038e071b56051a004ca7b14e600cc53c8a83001a00643b88d23180e1734653803f0d26077464981db139a25344f2802f1d56048431b8c1f0d36148c6df800506be0bcc0038e8d05e23384254872104161ab4247804b1cf2003c00280331506001c53982f31cf2348c60385cd14f2329c01f869303ba003400c8c9303b627344a689e514f61dc4017820b009612a4178869b0e421ab46708eab0c6e307c2918dbf0ea63a3405c807d11fe14ec0048259002e1a6c539875302ea160453a88dd06d621a433782b100560be425f87b10cba08d440688bd048a066c0c4881911920f9c5488085144a2072004ce391c22002c60385cd14f2329c01f869303ba076c4e6894d13ca123c5398cf7007624e46da80430042002402d8034801f019431a8cf70076384449c8db500860084013800f1c720d5400a801d0f0225946fe8161071a15e2007ca7b14e618dc60f85231a46001c603838f1bfa36ac70281470059002e23c834c80131d8c01b400794f200cc539800714f62a0424a8667092e23ec1fc890b143e1e5435285f50e8612b40158008800f2a0453b800b1a46301c2e68a79194e00fc34981dd1926076c4e6894d13ca001c1768033092e29ec3b88077150629f4476804b1b7e33e474684951d56338401d800f14f20484002835f006612545418a7d02ca08bc23c8a7305e60d141c7801b1486017421986b30c85003e71c800f150600cc53c80d114ee048431a866f0cda251c53e8165045e11e45398753000a036c29f83bd05621e542fa82790572043404986590a52) (ReplayFast.packedGroup 0 0xa7b0002000c53c4001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000809000080040000000000000000010084020000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000809000080040000000000000000010084020000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000809000080040000000000000000010084020000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 77, 86, 91, 100, 174, 187, 204, 207, 215, 230, 235] 0x84000809000080040000000000000000010084020000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
