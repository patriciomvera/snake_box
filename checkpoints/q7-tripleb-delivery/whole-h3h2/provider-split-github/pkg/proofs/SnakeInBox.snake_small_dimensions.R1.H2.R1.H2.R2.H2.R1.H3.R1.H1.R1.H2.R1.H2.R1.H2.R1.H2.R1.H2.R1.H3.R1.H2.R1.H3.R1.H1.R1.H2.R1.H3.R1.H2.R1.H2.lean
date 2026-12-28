import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x124898))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x111197) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be36c6985b)) (.fork (leaf 0xee19c2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b45582d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43582d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023fc60881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2744688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb8569236)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x19a32c6284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f42e83d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c456831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa34c4a855)) (.fork (leaf 0x108a0f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10c145) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c63867)) (.fork (leaf 0x10d18f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc157b2f4)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61b435863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x19224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc738e3)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c17827)) (.fork (leaf 0x1622a453889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2744a815) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x122894)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842c821) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d239c53867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a433829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1181df)) (.fork (leaf 0x12622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3946686d)) (.fork (leaf 0x16a2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x121812)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1101a1) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc4d82302)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233448851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d2394718c5)) (.fork (leaf 0x13623c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x105e04406))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22e454889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x123896)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842f85d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021e43a869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3584f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x87)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21a433849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x2022043e861) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da394668c5)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61ec39853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239454869)) (.fork (leaf 0x1a625c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xca58d240)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b232462889)) (.fork (leaf 0x10a163) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62744d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c434851) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227448821) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc357f23c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234466891)) (.fork (leaf 0xf61bc3584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e6394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb255d2b8)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722a452889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2644b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619c31823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c456891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10f1d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x72064)) (.fork (leaf 0x14227c48821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee39c71867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbf57723a)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846e8d9)) (.fork (leaf 0x18624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x16a2744c895) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xce595242)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da344668cb)) (.fork (leaf 0x1ce19c23827) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61d439863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19222424809)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a473869)) (.fork (leaf 0x1a224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc6d8623e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1962ac45883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb6565234)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4246)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e638c59873)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x106a0b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1b23542c855)) (.fork (leaf 0x15a2ac4682d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc5d8b3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba1540e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x13625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x120890)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d232463889)) (.fork (leaf 0x1c61cc35863) (leaf 0x12689c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235462895)) (.fork (leaf 0x1021c436851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11218f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11e88c)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61b43584b) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10ea1b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce39471863)) (.fork (leaf 0x19226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb155b2b4)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d439855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4688b1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xd159b244)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac33863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22e44c889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5d03a)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11d80a)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023846f8d1)) (.fork (leaf 0x18622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcd593242)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b63346588b)) (.fork (leaf 0xce18c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d875) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62d459893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1322240c809)) (.fork (leaf 0x16629451883) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11f88e)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea394718c5)) (.fork (leaf 0x19623c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb5563234)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b4558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd4da2246)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842e821) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf61cc35863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744680d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbc5712e0)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21c434867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1141df)) (.fork (leaf 0x2022043c861) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee39c6b8c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xe618c29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a626c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcb58f240)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b234464889)) (.fork (leaf 0xee1bc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12223c46889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e234466891)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x15623445883) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33857) (leaf 0x105603262))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x20230440841)) (.fork (leaf 0x1722c454889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd2d9e33a)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c31843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c456891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa34c62895)) (.fork (leaf 0xde19c2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x79072)) (.fork (leaf 0x1c22844f821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce38c53867)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc05792f0)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x107169) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcf597242)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43685d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c62ac51883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a228448889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xc758730c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc78881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11b806)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1161ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc71873)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd65a5348)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 10 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca324628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c69873)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ee1dc33857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3346588d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x12e25449883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x120810)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac31823) (leaf 0x12681c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11018f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11e80c)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0x15226444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1722a453889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd0d9a244)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa33462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22844c889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5a034)) (.fork (leaf 0x14227c4c821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1de39c718a7)) (.fork (leaf 0x10f18d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbdd742e6)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21e434867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846f8d9)) (.fork (leaf 0x14622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121892)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x10c17b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12222408809)) (.fork (leaf 0x15629451883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11f80e)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc778df)) (.fork (leaf 0x1be27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x15623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb4d62234)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc39837) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde19c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd45a1246)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842e851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbbd702de)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21a433829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1121df)) (.fork (leaf 0x2022043c871) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16626c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xcad8e240)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d232462889)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d459833) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c434831) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x11718f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c234466851)) (.fork (leaf 0xf61ac3184b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639471863)) (.fork (leaf 0x13623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb2d5e2ba)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a452889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63d479873)) (.fork (leaf 0x16e2644b893) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd259d338)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c456831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1111d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x73066)) (.fork (leaf 0x1822844f821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce38c63867)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x104169) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be2844f897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846e8a1)) (.fork (leaf 0x18628c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f63cc6d8d3)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1161ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xced96242)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a23346588d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43a85d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1722dc5a8b3)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1662ac51883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23a473869)) (.fork (leaf 0x16228448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xc758723e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023fc7e881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xb6d66234)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f63746d85b)) (.fork (leaf 0xee1cc2b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xde1ac2784b)) (.fork (leaf 0x10f1ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd5da4346)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334628c3)) (.fork (leaf 0x10aa13) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e634c59873)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021e43b875) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x10a16d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2744888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb9d6c236)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ba354668c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239464869)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc9d8c240)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a232462889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c436831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11318f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3184b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb1d5c2b6)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a452889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10e195) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10615d) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b454831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x6a054)) (.fork (leaf 0x1c22844f891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11d88a)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846f8a1)) (.fork (leaf 0x14624c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021f43d85d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762dc598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc31833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x15222414809)) (.fork (leaf 0x1c629451883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1d239c72869)) (.fork (leaf 0x16224446889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc658523e)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15626c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xb5d64234)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f637c6e8db)) (.fork (leaf 0xee1cc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd55a3246)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842c851) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2b44680d) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbcd722e2)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a433849) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x116a2b)) (.fork (leaf 0x20220438841) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ba36c668cb)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcbd9031e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762d459893) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1d439863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1e639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11a804)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba15426845)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x123816)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19231c62889)) (.fork (leaf 0xe619c31823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b448831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109145) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de39c53867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x15224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15229c52889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x122814)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a32c6288d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021f43683d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc31833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc7d8830e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc70881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2744688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b45588d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc69873)) (.fork (leaf 0x10d197) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x124818)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28321bdc96d12de086a1bcca950a42081c11b43778c9e2a2a1bac8dd11c2087a1b3c65315150b5e16b8218811302243ac4365884a2a64513836086c704ec09e821c86c3203c4d9897c86bb0d2c1a48218867f25ac54c433d89ca1d62190c33f067a086218ec31d064208721adcf271e6d0a961528d8686af0a946c24353854a360a1a8c2a51b010d3e1528d7e84c3098464e434d84c2326a1a3c26119310d161308c968683098464a427b84f6323a196c27b19190cae13d8c8a864f09ec644431f84f6321a13ec27d18e10c1e13e8c6e860b09f4636430184fa31aa17fc27d18d10bde0058c6085e30a4460442ed8522301a16cc29118090b461488c02859b0a0c5f3428985122f5a165c28917a90a2e1458bc885430a2c5e3427f97720a8413f8baa85930a845d342c7950a1792162ca890b3d0b0e544859c85832a242cd42bf950a164214eca830539023e541808e857b2a3405182bb87fa04b215cc491056a0c3a159ca99101a26cc4bf42b1901a26cc41842ab8446175c43f85ce826304c454642a79b320adc6cd42a59af600046be42938f161e343c78791043e21a44368aa8851b0744548418b950e1b740c54287810e0202142cbdf17c20a062f08a9284fb31941128c6684f7320c64286dc84d731cc56e8c7484c332441158c9281ab18b406a8a94823f31446278c2315b2309208ccc39023230ea005c00b189630e461d812900160a3c1488c4b023e2fe46048c1b00160a441418c4b023e31346188c331846309460b8c07054a2fda094cc0d15ae303a08fcc3b18722fbc5658bf080170a9c08f829118160a3c5fe828d17da0a245ee812904d609ec13e828104c2002c79a8f3316d9002e0058b7a84c309845c44281850a2e4a13ec281174109ee13e8bb084d709ac5e04129850e2f3a08fc291051e0a0c144828b183e30846068c0f18122fe45fd8bef17e22fa45eb8bc9023e09fc13d8ba917562e945cc8129172d047e5dc8bb3176a047c14942a785220a3c1418c35186e308c61282a3183630245fd82a597ce2f7c5638be0854730946118c0d15a6303a150c2a1172a08845cb42a184f62e62149c66315190a465ff822918010a3e141828d17d50a0e1478291050609fc13d8bbb177a2ed45d48bab174a2e640928b9685230a2c5e5428f85122f62146c28d05160a1c5e6428d85122f6a145cbc300062f12144cbd104462f4a143c26b05062efa135c27d04d62eba13ec28104fa2e7a140c28505022e42142c285050e3ccc7988b6a850f002c5bc428584c22e1a141c26b04fe2eb2135c27d04d62e7213ec28104fa2e3a140c28105063cc47978b688507002c5bb428184c22e1213fc26b04f62e6a135c27d04d62e3213ec27d04fe3cbc7968b6684ff002c5ba427d84c22e0a13dc26b171609ec13e8f2b1e522d8a13ec00b16e109ee1308b7e84d709ac13d8f2d1e562d9213dc00b16e509ae5c08261950e2df2005ca8316dd00260048b150015096e0048b130015095e0048b11001508ce0048b0f001508be0048b070015001e0048aed001500160028ab9000d08ae0028ab7000d08a60028ab5000d000e0028ab3000d00060008ab1000508960008aaf0005088e0008aad000508860008aab0005087e5448a85154908765438a831545086e5428a89154108665418a87153d085e0058a81001108560058a7f0011082e0058a7d001107de0058a7b001107d653a800a83e729cc00541cb94de002a0e4ca4f001506ee525800a836f279400541b593c2002a0d8c9df001506b64ee800a8353255400541a5905e001a0d1c82d000d06864158006833f209c003419d904a001a0cdc821000d06663fc8002832f1fcc00541958de2001a0c9c6eb000d06463748006831f1ae400141898d66000a0c2c615000d05ee309800682ef184400341758c1a001a0b9c60b000d05c6303800682df181400341678c06001a0b2c5bf000d058e2de800682c316ec003415f8b72001a0aec5b5000d05562d9800682a716c4003414f8b5e001a0a6c5ad000d052e2bc8002829315dc00141418aea000a09cc573000504ce2b88002825715b400141298ad6000a092c5690005048e00385670009048600385650009047600385630009046e003856100090456003855f0009042e003855d000904160018559000104060018557000103f60018555000103ee0018553000103e60018551000103de2a0800881e714fc00440f18a7a0022075c53b00110386206800881bb0b2400240db858e0012059c2c3000902c61608004815f0aec00240ad85720012055c293000102a61488000814f0a34000409d85120002049c287000101fe141800880fb09f4004407b834a001203cc1a1000901de0ce800480eb065c0024073832a0012038c167000101be0b2800080db058c000406b82ba0002034c0b10009019e057800480cb02b4002406381560012030c0a90009017e053800480bb01fc000404b80f60002024c0790001011603b8000808701d4000404180e6000201dc06f000900be0368004805b01ac002402b80d20012014c05d0009009e0178000804b00ac000402380520002010c0250001007e0028023000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x15ce11286c08ae325fc54c456f93022a622b6c707151d15ae3848a8e8ad3260c54c456784b629aa2b2c7c11529158e3ac8a928ac325e454c412f825e2a32096c12d151908f611e8a94847f08fc54a455f8cfa2a322aec2230b9d156e3408a8c8ab319dc54645578cfe2a322aac6791519154e3e18a948aa319ec54645458f7a2a5229dc7b915290c16004854485172d3c42d403f807e163c5474129860a04a462c8c5b18a2313c08f853b0252316408f8c4f18a2316c3468a8d187630fc614828b181a0354607453b9516050c5468c39187e30a414582d9981a18f460741298a760b6461d8c3902520b6461c85530a7615441458c2b18220b44272828505960a8428482c917462af45d2455385b230e429d8a8b184a30a42a8828a8253308c61481290515154660680bd181d153e1c3839b07260e3c0f681ef154d06f60de8a8e8a9b0b7c1728218895728f439d84aa8a97034406682188a932a2c3e685df06ed151e5488181051915064898b4f12310ec61d88a988a7f23a44778aa88a1314245db42d985b2310a277c4ef1df514f62778ef88a770b646224285850a2f8a272c4e517e514e6549878f0eb90c8e6f583231bd914de69187931a4914d671d88e31c79100e13884030cea04ba299c92f088a245441a821a8a63217c42e89cf0b1a2a3c01f8a8a8a5b0b9c17089148a5335841388d5e8a4734c46918aeb1a49147605280a10ef9146e000833309b5145631c87b88a27124c17b41d783ae2a42286c2710fca2a44546849d00b20a32285c183152111e650c8a1715510bde23a8af908d909e624c847884e309c417b827915210bde3f58a8c84e32a5413887ef15190bb654a8247086908e654a824704720b36104820704310a8e2fc8676852308842bd428f95261d8459a875c85072a4c50e827d8d921d62038c0710156086213dc6d90f1a1e02135c87f10f6086a09bca8d02622b2409b426187260e3c55341199bd60cbc6f64117922e2d4c489400b84d6142c130827b0512320413e82ed059a002c141828f052231846278c63181a0a8c08b8c0f181a31446278bdf17c2037c3228a8a822f2f9c5fd8119181e30346288c4f17de2fc408b8657151904666048bf7180e30746188119188d0b361668c1705ee047c61642ed85ee047c1768c311892002c631450b993e32a2135ccbd1976142c655826b1959142e1448c7d065a0d34183cc9f194d0a26183850b05b2312414482ed1865142e62f82d9188630e461d8c5d18a22b6c62742d9851230bc61682a3051709fc609428984fe0b3460c427f85b2142c28682890516142413f450d850a2f92285c4e517e914265488bb500b62eca283cd6d000e35ba280cda7000a36a227ecdb505ce36da27cce6907fe39aa279ca991d9a274476544ef95323bdc2548ef489db3c5c12d8f1885e33c7c0048f2085db0b3460e82f109ca0a3c5fc42cd85da13b414282cc89db13945fb428597be2a4c5f0828507422a2a275ca93143a1b443ac44e782fe07740eb404d95220784026839889cb2fbc0528bf083a720d4497858110ad07465088a1311260f1203aca9103a201d40e944dd943a1ca450844db855e0b7c14a44d98bb21d8a26bc75f15251356368875e89a72a342f6867902ee1e0a261ca9912fe2d2c4c044b791562a5a259c757152512b604d821c895728245aa8a10895328a454944a7951a19ec23584a58d0e087a251c6511515128605f80c30431123e21184210431121e23e8481154d12164338871043d11de54b88b1169622ca235ca8d0cf605bc33b4463915a2a5a230c97b1531117635286a71551116e4da89b1135e26cc10f869f0d422aa222cceaf136e3ac222bc91b165e247222ac2e708e5114e23a8afb08dd114654a826d047d113e52f88950c7e244a19fc33f08d91136548841109320f6418781d1015e112e03a821c875722541d544499066086a222c89310662452221c625112a2452220ca950fca1cec3df43e98fa61eea011cadf03a90086548802300420fa40158410887f33646774135826a2a321f4c023005600841f4443d882a10ee248846c887322d454b4437882a124c23643e995222bc41f443cb945e0f2a21ac239152910ce54881d915c20e62218c6f5085f1b1c36042339dbe08cc770442d952a099c1e043979c760e5c71e442b941a2d1450940a5814a17ec54644259c1e389220fce75045e39da207cf01081d10764088a9888372a543158a5f0f7d104624c831287af0f5c785440f87ae3c22206c9b1135e2aa2205ca3714562aa2204c1a1034a21521fbca5b146e1fa453c43f1902a2a621f5c6190b9d0fa624c831487bb18ac52f891887b32a4424c839887af3c1412b8f0687770eec54643d38e861d0410d43d186f628221dfc891077d0f3e3de8b450f850eee33b8b290cf107261dd877d03920f2e51c8aa8878b1cfc39e821a876b0ed454543c38c4a192a1e0ca95040208da1dfc88f043507660ec8a9087771e1c5a1877e832305dc0c8821e876b192c594864887672a2c3e983a28763204450d897a847708ec54a4237846e2a521d6c73b147a1df21d5c89304350e9612b850c87472a2c497862b0c950b3e16a82cf04310e8604685e3152d0b5e16d82d6873f287c505439d8db6086a11fc23f15d208ea1cdc395072208721ccc1d315210e365298a1913aa29aa1beca1116b6)) (q (ReplayFast.packedGroup 6 0x1a443e246ab953215bc330815d0d4f05842b6426384c6075a352c4f50a062822350c6d90f091a7e052809f0ab106ee0dd8aa882b3056c0ac8aa68d3b14ec59c85908d3716041484697814a028c2ac469588d615440b186608d231bdc37a821a830b05ec0c285a08d07160c14845d7830615e21c6ca970bae289c1c646818c722a2c3e686850bb224bc1bb417782e205dc2af467f9532289c408859c885f1bd4217438d952e20441c645db9516176c34283768cfb2a642b4856f101a1b3c10f41a18ade0684230467b924624b420646798d9e16b2163ca97011a0b1a33bc96112c6086a339c8070b3d19962f6878f03db1e1c59b878283cf079c0f6839a8cc707f40b44661936626d410f46578b7a105454c8a1d14150236046865385022a2a011ca9100460e62131c26304ea2a9a102c033018a00c2101c20504060862328c7e10f8e1642327c1dd03c20e6a326c24704a61642325c1810af119260ee81e1043918061338247048112a62548a988bf707840e043e3806a00c2175c3e3126e2a5a174c2e905d608622f5c96712d2086a2f3ce451c8e0e5c7178e131c390e3654b892708c5096e496825b0fb20e32089ca8b02262b1408645e19d1e3a921a8ce851cc20d422e7ce3f1c9d0d3e1a78e308b9b386471545cb9be2381a2e4cdc71bb5141e6e38de089fb141c27e45c79a5234fa2e2cd291a89170e1a08d128b8333fc68945a999fe3462190c32119dd0bfe17f8cca8a5332c46654501996233121a7c34f0bc2386a1a7c3270b9e3822193c2cb0a5237ca165c2a70a023772153c2a705960c9c1a78d90854f0a9c6e442cb8b520b2c2e68d568b53169c2e58d408b4f168c2e48d2a8b470d042e38d1486830d042e28d0086830c842e18cf086430c842e08cda86430bfc1a08cc6850f088c0098321050d0bfe18f82ff196514be1ff89488103088c05f808703fe02021f5c8910ba6088c39a85f507d510c611289690e8210c2282c94f0b5113ce4ec85a689df292430044ed94ce168a203ca650bcd0a7e203829e8123141404842598a5e096213fc27f0bf50a8613f8c3f054213cc62b431f84fe0c7c2768c40846708cc27745e38bc617aa323cead1d7919167568eba8c6b3aac75d46319d163a6a316ce8b1d31188e72c83568c3738e472546199c72392230bce371c9118567078e268c27379c6fe46119bd237f2307cde91bfd18361a38dd2854b352c152460b9a9a0a92304cd211a69181e68f8d348c0b348469b460399ee342a005c00b19cd17f60058ce48bf730fc18f427f8bf609fc60a45fb982230aa178cf0f05e10d3678682f0865b3c3c78943079e1a3c4a094c129199d0b260948ccc801704a40058cd085130b2465a41298bf60c1c1a6832d02520a2463f45fb859232e22f8c2c9196d0bc678882f087af3c0c1eb44ef9de613ba2f5cef109dd14f6777853c8bcb3bb429e42339d9208ca2f1cec704651426762850889f33b0c28444e59d8213921abce6706ad0d4e7328352883f398c20f84f91cdd107e20f8e7a8bc338142e7cdef0a533764280c2a71b890d1e6cb8346868b36541a2432b9b260caa27ecd8f064d0a9e1a784fd0a0236341538d9c8a0314046d544fd89fa36e2152cd5d05490c066ad830085a3356416845079aaa0b2a1a7c5cd069e141c6a985291ac5141e2838d708b9b34f42e5cd270b9334442e3ccfd0b8b33b42e1ccd70b83330c1a0c2ff195d0c7e62a82a085ff13cc2e08341063e31dc62982fe8b83327c65044f3987a13b66088c26850b2e94142435b97460a12178c35b05e213b478e42f185e23c921adc35b09e613b478d44f385e23c8a119c2331dba13cc769423384663b9a284c5091db613cc768450984663b92272c4e51db213cc76744e584663b8a1abc35709f239ca1abc41f1cfd0d4e1a984f91ce10d4e20f8e7c86a30d4427c8e6c86a3107c73c4347868e0d441538da486a314046d9434789fa37021a2c345068e0a9c6d143478a0236c21a2c4fd1b7d0cae1958345054e36821a2c5011b5d0cae27e8dbc864f0c9c19582a71b3d0cae2808dac864f13f46dd42a5854a0c9c2948d6a864f141c6bc430186ae0c042948d688603141c6bb42d186a60b442948d6685a3141c6ba42cb86a20b2c2948d648597141c6b942c985920d1c0948c7b06550b2664f8ca485430a841a28327060231e2150cc9f19450a1616884e5050a0b2c15082c90a1116fe3698a928b7b259454c45bb9daa126c76b4169844a06040b444db8002136a2dcca9514be1452217c225085d117611180a10101116e4d789b108ba116a204c223010e0cdc04043f784460faa004c00907ed0ac600282b0851706840d2828b081116de31f872f055516d6033805f070916ce1c58ac9070916c648a8b2d12390f3e1e78a948b5f1d7454945ad8eb62a4a2d5c7611525168600387f686d70dac54b459f80021ff22cec97d1531095e12b8a508a87096c2a1410f821e2a2a2cdc64b151516663268a8a8b231efc54a458f8f762a5214ac001052915ee0528a890bf908be117895c8af308940b4436986d22a5a1b6c36d152d0dbe1b78a9686e70dcc54b4413845e104a1b8c371152d15de11586f28aeb088c040410982122a2a089c113151504360868a8a822304445454031844200c20eac1d5152107160e28a8e837f06fc54741c183822a3a0e1c1c3151d) (q (ReplayFast.packedGroup 6 0x134546408d8a422a5428b84c70996040c22f808d104e0d641268a91027a0ea454a8a930f9a1f445458039038a01ac02881d4875320bc2bc8179073502362908a95151e0934046882709d62a621acc75f011a2a54412857915222a645498a1d02f21fbc1ac800307350d6654c895f042504f60ef8649075e0ea42434113902a2a4a086c2730519040e0468521152a131c26588271062131c415851f0a422a545318225104e0d64046850f0a2e0b9c2348a9302062a2c2fd86430c722a3409e810d022613ac54c45fb844a023454a882702062a2c4148a93152a2a3c01c85fb104207e40fd8260905720ac239483190622a3c12684eb15310ece545858b076520c64178579073605e4548482f82d60e6a416c95f1476285238ac62b0c721c54545482b89322a42089ca8b011a2a3c01c8113049e20940e081fb04c12096549816d1049043654587cb0fa22a3c01c810c9053023454a824d09d62a622fdca8f0b222a4413881e1038201ac0eb410395262a54315892f0f9a111422189150b1e086c4f78a9102561bdc2b183a3151e202408185fa904f1cc454948258ac6287454c482390120702410c7cb0fa206fa40fc0a3025d207620d82710731205639884ea902705ac2bc81791521202e0988061025920262df8a98900722841d0836e900319041d540bd817a18f454645f58c6617d23ffca3d14111ff619880c707e61dda252c68509491fee50e8a988aaf2a342a88b230aad1fe649789168e732a3c54c86d113a615aa1e8ca3d07a1188e08f831f0ef630e21b4ca9706d22bfc1b5407f92620ffc1db891c80fb01fc03e83988be32a440bf81dd03a9178e2b28b2f0aa50d6e2f5867285130d6c6608a91151e32b438e8289199233722ddc5bb0bc50bae175862286a31ce4175835089cb16ec272441f85d6107a27ec35b0be10a9e38984fc850b0d6c3898285054e3782195c7130655169e1ad82850b4e35121a2c71306891836389860c85930d6c16447f786b60a2217fc28506b60bfa094c35b02510b2e1ad8713050a0b2a2e1c35b050a170a2d1c35b050a168a193c28506b61c4c1938e0686430d6c1428320863f0d6c142831e823f0d6c142811e86830d6c14283411a31180e0058602869f0d6c3898285069d08ce2dd82328a1316ec28444f98b7613e2318c7390c6118b639c862c86a70bac1a9435785d6396c1ab47f58e723a1a3f9c7391d111fc649c85668fdf2a4c391878f051d043e0888abb021d1fae24c846c8edb24ac3b643a187422a4a3f1c73b147e2822352c73b0d491f66628868d189d0a8654b8e15072e0a823dcca950e762a5422087e516721ee23e4c95f0cc215ba3e1ca950f83099c11e47bf8fae15aa3dec28506b6330419047bb906a1ede49389148f63120c23943239bae37e46fd83231bbe370c6e547a99bea37dc1918dc30b911e863bf8b3b0ef91cae3958a928bfb1e3c2f68780849b1f2c549400b86b617f43d08cbf0f3e093400547a18592002a3cfc71d19551ce674085bd1d050d6e6398a990b7e31d2142c2850e722a2c2c6835a85d7397c72e82eb12762a2a126c2890251055e12681570ac51e6650189f913451e5e549878f0a72059c3c143db87b60f8455346ed952a02e43764795814a17e41c2479387fe250c1c542ad855a0e442d947918ffe205c2cf477b98a2050c62747799532203442f81a50ac11dde1ea83cc8eeb201c23040c98192031c48a46378c6618dc10d405580aa1dce01980308aab054c0b085548abf157c0a785588ee32a6410f867d101a069442f42818502177c1b846c195161a1c2c386c10edf2c742cc46e38bda1b8a345c6890d162aa2360c6c115151db62ef84628cf31d8458e86788ed72a3434285ed0abd1da654c8a93022a0474367867d032a135a3b3c85d10be16343af81bc87ef17cc1fb467995261e3433c476195261e3436784d68ebf274454c419f90b2067c42b475d8b1a00c23adc7dd04751d5e01b8030812b2a342fc83ba81070254041475584da2a323a9ca3d0d411c36386885e864b0c9410e4751952a099c11b474f9002167a3a4cea31d651d1666981f119a91d0e36e87848e7f330428042a19c3a38bc720427f952616b459885ae823f09fc08f82a08e7b022c3244157848e055c549473986b600fc142472199a61c5c66a471d99a6079466a471b860e0d3238cccfb1a051c5609e8a8c85bb0b8c16e82188e2736241f88d8a85d739741758e5e848b092c1228aa68e1f1e2c383470d96362172385c6cf136a1582350c78d0d41055e3688a8e82a33144627815102ae08720c9c19309ad1c26546826d02591c1e3c88aa88e0b38cc7224083810615d237fc2e10d751bce54a826d046d081602b82048de305740a68554878309a41e046ef8dba1df22f2cea71d6d178e2f184f907ae1794183840f06991bb654a824708a11bae3c7821e8dd309bc55346e78e3e15b2372c49308d91b8e3c787828dc3000410d46df9516161c42c86b902c62c7425146d58ba61572369c461032615a2148c57d05211b0e408815f90ae057c42f46c18b0e1a1c25145ef951a1a142f7855e8d7f2a5c4088a2708c51af62c589cf10ad17d62fa855c8d77126423646b982c6057c2cc46b78ac605d426b46b595161a142ec837684272a64330867c84230844109828c8d671a5c1c046b18182031410c46af8f96) (ReplayFast.packedGroup 6 0xd42428c881066a2a5a427c673089320d4224484780b22a4241ec845152114962928a6315291a8e0a186a3151517de39385f70da91ede31285d30e4e1eda087c10f151512ce59d84b2907727f450185b0900b036c10e47bf9a1e14dc68b8d2c8c5f2a3c2c587be8c472a2c612862289cf139c54845fb8c5e17ea3b6ca1f0ed9200e54c8a1d0ad109fe549878d04fd1f46443888b04351ede44585f70ab91e6654c8a1d0f911dd631c84c68a4734cc2918d0f1a2d1c1e493887d0f76111410d45bf847a2b4411b459f92be19844d544c79112250c2a0441d862a2bc418941f395161f5c0f943af90fa1eda1acc219094200c20f9ca8b125e162c2cc417790fa04264958914805f2a3c12381be805700ac017810882db027c2ba413d816a02dc10c41118fe63a52035c2b50b65013605183e880531dd40b680290a3e148454a8a63096a12f4264883b0b3e1f44026806b083a2a642df8847151e05ac5498a1d08c21d7c0888a9110fa1c5454b8225075620d44448a93143a2a540bb80ad043a192424c813c82ef16cc1c58385151a0ffc0528651122e24c433d88030fd216b42af81770cc104465498a1d152a15040888a1d142a0ffc51d82a90715044610e800300722a4432488210d6e1982026ca990b3e1dd40b680290a3e148454a8a63096a131c25e84cb099220f4549887d0e2a2a5441d857903e608941d58359151e15e41d789af0dba21f438a89f911122a54491892d02221b7444489f9100a16cc3cc80ad093601341f44111951a1944548816902221df43c087ed0e0d07ce11283ab075e1b741ac8a8f106a22244f789f9152a245c1ff838707160adc0568799093607cc0268a8d127e1944420840c909b0aa41c548478b7e273c2308a1d1525211624c828c90831f3c4e68566822302941f4404d8dba029405181110efa013410e483d8a421f4441e8a1d152520f654a8a6302f22a523e8ca9912bd167e01482250a422a5425a84bd0992200431c86410c7e1f44546821b1066167c2908a950c7e0894320821b12ce2a622cfc59f1036201241dc731152520c62228915106a0f4a3bac16d0052147c2908a9514c612d426487750e622a4a417caef06dd1dd654c8a8b125e2a54545862b044a1dd45458a950f9a2a4a3bac58f0eea0eac43e814b02562a5c2cd8599074205cc1b7836d0cc20fc457786b910b91dd654a862b122a0b9c1ee83ff0b222a441388775089a01642208a8c8eeb18ac1ee891507fe1dd20b6c16d1532257a415c6410c7e086a414c12d159e04ba413c931124e0dba409ca950c820d6220ec3f1083a1c520b6c4c9097a00a42908a95044a05b44008639151a190431f821b096a1f44409881b099212d42908a95005208940b688010c8218fc10d87d11066167a412c73b102b28fc50a4813900a20cc2cf4805856e16ca3e8c641044a18fc10d862b15160fc4402871487d30e1c578838482db0fa40b682250756148454a8a63152a05e23bac2e70ca51c5654b8373158a0db21f4ca93143a2a620b6c16d1526287454c41f9952a1a441f4416d8052148454a8a63098e12f426584c915261cc41ac8a8f03f205b454c859d169215ba0fcc1f915290d6607e80f906b22a520fcc5790dba07e444489f9075e269c15b85b3070a2a340528a9102d21f943be43af83062a420fcca151479040e0fc8a98811b2a3405183868053040c046851f00522a5c43e82250a422a5453187bb075e086a22fca9108be194e548805109320c4c01d83d8875f2a4c54b887d075d190e3e685df0b350e861d08652875f0e3454c43598f961a442c7432f8e62287c50a41f98b3a2ccc2b441798e7628f450a411182f22a42081c833011a147c0148a9710fa148454a8a63124e2452046c029152e148454a8a630c8218fc1bd8a9310fa2a543988a1f147a2852014c02909322a4203fc81b0b3d013e50e8a148053040c0468521152a298c2878517098e132c23982d308e607e454783590736089454a807f100218ac32186390c8218fc38a8a8d044a086c1738a99139e201c1ad82b7009e0444014802b07fa0c4203fc1f9151e2a641d78a92809f24c403f885f009e0cbc188469d92ce07ea275ca9103aa2afc0eb435995262a5439883590af201dc275869d0c722a440ea81d7157e2a320fcc47305ce2a4c0fc8a950e621f34409841b07361dd43f28a8c83f320945458a95007207e44108a950e6208944138a8b00722a54398822500d607043e88a8d10522004320863f04360dec54c8a1d0da2201c1ad89cf102a2852414ca950e62013434e48278af204f40b688010c8218fc54c821b143a17ac50a880706b616744c54825905e0e6c1ac8578902b262c4c247d1952a18e4220477588360136138804c8ce718ac2fdc92f1229117e02c844c83f720cc33941f983f207ec130413d952a13ac2c887cd027a2082081c521152a298c26384cb08be040a275c27103ad040e5498103151e2a54112875f1532287436883af0c8218fc234ca99043617ac3ba43af943a2a5439887cb044a163c37b895f147a0eac50a43a99262249c1b5435982f22a42081c3a90ebe2a4c1d78a3d153201ac36e8a1d152a1cc4001895f152205a410981030f1e0d621d7c579034e2a4402881d4875320bc2bc839b02f22a421acc2710f0904f601c8a8a82072a6450e87310006257c1098a3d0bfa)))) (q (q (ReplayFast.packedGroup 6 0x94c11e47c99532045408e86cf0f91252e592855a84bb08a410f424392962a52018c2431529008601080308487090c12e823c92cb18a42c0859a92bb0264324494b8486097c11e49478e4e0fda469c3971c251c6e1eb840f0e3523461ae84da8f7b187c4a1891a817b251c05e87bc8b77252c2dd45cb91a2172a142c947017a234c14245a7817a251c2d3461591a21852212c8d108490bfe05e82fe859702f44a382ca8b8702f44a385c28b4702f44a385a2864302f44a38320823f02f408f443f928e10fa1a0c947017a0d02301c9470c05002e4a3800b19ee34321a7c8d1128e02f4469834e87af252c1eb440f9296103a4acc8d11c151bae4a38cf48d7f251c679450b91a23832023c9350d7d00c602380308a071874252865488771e343754097812e04ba193c94711a202f46eb832680f7297c54c807b11de140c4af407b9532257431d8235018e01ec2488231017e10ec54b846d0a9a0ad454c833509be12a44af850b12b125764af873b147a23bc1be495b9a5e33ec2e0495991d215e44db8809116d255e1cd879492ab287454949538d921c4a148c595052125462e085c58b8a0b42450ca1d1141140e52f873b0a050ce619c887d06e123665078b5f11b1253e1fd830480f7106420b84a080f301ec03c81c488770ebc173843a914f21f4453494b9dfa291c77f49499a3a148a1b3c48509220b8415a83f3063106460c8819483d309c4116859083cf079c0f48260832b0ddc58c8366832706540c941918ac606442d7494799d21cac675446f890611ba2e3c1111d4d0cde54c89b30ad10a9e2e382a68103028419b8080928318a44978835122d040e54c89b3020524f61c48acd071524e63af84708c471264170830e863f0b9c35d42d9817a0c7c31140bd981a303c16c80bd151917fe3ed8de2880f101c2ff493781420e02499c92f151524a6396872f0435249625082ec92431484433431f863e047c3ec8c3a923b160441a892f10b9219e2418470828f26a45a689aa827704ec0a38866922318a434d42ad866a0ab21c1c38115fe0e0a156c39b055a0e1c04c821c8edb1db454b490f86d6019c1b942d191a60b42153c8d3054d0c0646983008c17234c30542a591a60a92165c8d305950c9e469832685372a5c10e839b05360dc2486c61f125e247a068c0d100a600c239ec37306de0a6c39e490b89c2138c45948ed89c6150a440ca950a4223b219cc33911022a5a402c3ff0f26018c402481591122052484c187088d2416024805d0701018e1c580630701140e27a85031421240e48b8b5b123523fe6f28322873f21f41cf48fb951a016438448f794be222450448f38c3a1f343e247199a62148c29b871891e32a3402c813691df287454948ed952a1f0c56887508e3f334c38f8cd491d7268c5ae89a4864b250c47541199bd637b408c83248e83286c416435b86b61d0441548eb8c6e086c41a891a91d3124422348e790561502472c25304e208f2471c48308a5238652f81788eeb297c3ba47338e661cd410d48df9bd612146f648dd893a236e02c830e8ae71b6c2b948d9910e282246ac247151e289c0ab48d39aa2094c6a741298252330466448d19c06380419c8881152d233e5498a1d0ac52336313869a9197189415548c395321b4440886998ac22d7423046938d261a6410f48c1895212c450848bf8bf2157a45ec13d001922de54c859d169215ba45ac05907f20c3a459c1e303be2a9a458ccad0a522a3c66e8cdf0e3a32fc280410984d604221e0c3c11529226e31e83ab1225223613882670f05222e30e87c48a6b390472185351c521732443c33910fa2a5a3fac6610db2269a3f9c8070d7907be20b84190ca507a60f481ef07351bfe54a843515aa08f2304c5270dfd181630486051a46349468d8aeb1a1d1c4e54c8a1d08c11ace19c83310a81072e5498a1d0d6d05ce2cc81730b3506ee0e581ba84c72a441c9838f0c9e098a318ca99081a2aa4510859c8c5b13ec359435786ae18c2195c3570c590b46168832a85930b2467041298252338a318c7f30c61107e3f98e96868f107c71f8e52868b0d1438983471ba91f761a28dd08fb70d146e7441f883e1fd21a9ce5706a5194e06b888c8c4302f43108a8c8c7b02f431e8a8c84a7194c54987dd04a62a2a329ca8f0fb62a4a31dc0bd0c762a32226c653089920c608a888686b72d144184105820a0d6a3e4c7c915310cbe43e832e8eb724d444d45e38bc62a5239cc4830e71015605b80548cf319e454946518f9a1d6a1f1c65115290d8616d83e2850f0d8454c400d801a0a1a438c05310e117d644585f48d3b224c34e45bf8b7e2a522ebc4190bad22be0618772915b1cb436286f50ae5023e1d0808e8a5313f429448ab9476284a453ca1f141d229651f8a0e9147105c20c821891431cc4505489f8486121a197ca5f065d226e2ef889a913b161c42e489b9022289c45b48999caa0d4a44bca270425221e4438a98911f015c018488d81b20862443c6610d9e1672441c6c90ae520664d98819134d21e6394881489672a4c259856282af2a4c3ed86d10966055a43ac3f90799035606580cf043102f605e80d515150bae175862c90e302dc3b9405b80b62a4214ec3f1053921b672088698fea394420f468d828e1a34546486795160ddc58b84a290a71f9454645cf8a8a2d042c743518b9e) (ReplayFast.packedGroup 6 0x2a443a281ea825b0294336812c8fff1cec3ff48f7947623da543c88707221c52542c39b0e2911e60f080510045095e23c825693eb287c4fa4a7194e22a624c0c4f5056a26042a64a838e1e21941494a658c72171251bc691146d279e1fe82b890df1124486486b90d621ba2b9c37b0ae502be18980af061d230e1388a6491172a4c54c8a27118517163f285c48d3f1f9439d888a88131a7c204431d90fa279a18dc31d043a0aa418d415b82b6104a540c277060929fe211840e94fb05f410e4a7b80aa086253cc80b089929de390871f043d0bd617a841c8d9b2a6436689b509851ba612f86e894eb09cc2a3445785ce249c22b4a73856e22d2538ca27118509161228240873f1cc452f839e91872a644e788c294df149c23844ff89fe253a536c731143e28e2445c7d31115229639d88a483d707ac10e4a6b80521532534c0a50019299e4a186390a81095e12b8aa894cb1b741464a618e7e29463cf899281472a3402c8273014521be4378aa88eff1dfc5a08780949f112435e431589521182058c0ad01620c52526c4f1154d292e278894e9213016c02c855889ef13dc484458f8f9624a42c74a49924e112448d4a43890609e239fc5290e7e1afa520c01f14810a8e3f282a2862302b4058831081472a341fe80a2881f1264236408f9c52023c2f3886906a6103a520c0b309590f361f983cc946f1cc43e58a368b5333e468185a9152528e65078b61141528de2c78b2b0ac928d63e6862b0b1d12ce2598a92946734b418044d98f1e1362517c11f05b230ec4a38c24945b045436789e093bb2a2c2c386870b31189e545862713b928365458935141928ae2c3859894531f9437148a794be229a2f2c5e5054e14dc54945c39526170c29b82a6805f00bc5474a179022215a509ca950412032c11b4a0d92ca09aa502c48f08a51efe002843a8233046411488de8e83340c3df432d9a1e1d02178c32d05e127ee16689d893eb0dec47049d981722762216ca950ca610b243ac9cb135e15a205dc0bb10e904164938a5f0209094612888ec86bb108c247816d86ba05b24f8c48f10511e1e593878693db19dc0fd821a93cf286c39e49e58ebe120c0e949c38dd6270a4f1c21b0cee1b2423044b38bbe1f3425945a98b5214f209aca8d016a04d24f0c72308761d8a1a6ca1b11c10c1e183834c926f13ec49b49b981aa26e24efc7bf11a11a4e6288693189d277654589350b02190a13eca930e5a1f3413e49d9848e26e24eac11f0a01256e6fc86ea8f831f0454a415998a2056462748f38e4623ca3a0ca9319f214dc4ad41058e820d6c419881b0209260e6e18506917b0cd413083868e7b257c4704135813e04d22e4ce351c89141e28389591bae172230aca9707be1cf2306c013002a22f2305c0f913050d16305834487af182c30642a5854a1832196c3d706590c1e1eb83068a17142c30a49bb8a16388a375c50b1c410b2616486ea825304a437543019a920c0235fccdf0d7d06460c88a8a900b250c4024995932a2a52231c463152d03360668a8c8a2b145454a496592ca2a2a1e0c63d078120c608e8830820b03f4082425584a60952213c5bd084d251e4dd8a94816f258c05b49118ba6251a023c047152d06560ca8a8a8e6f20d448841e98c7607a22cbc73712c61b6c21742c380b60b0a160c05b05810d8602d8a890b2d023e1b082a08083017c020808e845f116c117840c93a3094c123858e812f2a343468096939334e446845c58e461f122d3cd2d0b890b462d382d08c87190c54547258db61c943c049c78f42156436d89c58272086a4a5ca8d094a252c25349c38c2e38cc1758e450b77226474e8a991d1a11642dd49c1952a09a410082368e3713e4272871a881f04447488ea71d463adc75984f9081d26fe0e18abb038126f63e7856685130a2435f48b191621afa4accdf712b126ee30e87e5132914f629b8d2c84572a44660871d064d05466288c4f04560542207c23309ca0f5c29e832d081e0bc24c0c3fd1301260e0808982937309b412049ab8cca1a8410f49a98312086a15ec2bd15192696043816c93430714404846088a32a5422886ff040e0352051c0a3151914563f28514858b016c16240b78e4a02da43bc8770b35262e6568a8f1522330438e898a933f2a5425082ec933b2a5406382ec93370cc4130838a9333351c18049979d5e26dc75849958e461f342c8499399ba1afa4c0c34b130124de1a58936931f37d44ac402f807a00ba15ec273057908ae11586929317140421f4985807e00f442b49838c4a04224c0c09f07011e3636c89b50d9e15de3c6857692ff10fc68245c1887e17024bec33112f70e6c25649798a7a103a4adc5c1054d1ea63d4895888c7286c23148d39a0a343c3df8d1712b512b61c58387055212b2468cd4305a117966118a8b151a30e43ec85c2819b033404f812c8b7718d408885e50b7514d62c3885886c3387c717853511a6390205bc6db1105014e02980b706c120a646882188147028c41445cb8b92172a393c7250e4e086a4bbc80f1309205e4148a8c8e9f205c3a74973952a034c37944b7902212da4b8ca93144e25b636884b2878318ac30f83c1151921de0ae837684fb177c513827c808f177c023471b846614f438d474190ee1d023d4cdd71b9a377c3d445d5845219221fbc5d507ed118e408846292d7)) (q (ReplayFast.packedGroup 6 0x93e0038521152a2a340008a9710fa287c47040018002132425e84cb154204fc014854d021d07a60ee8a99081a28740ddc8b70ad21d7c082414b8ebe2a6a033c1bb07fe0fc454a873100ce0fc452084ad12f6087454b83a710fa287c21c4067843a14543f287cf128a0ffc3988067147a0cbc54b839b105e0e1c052835b0f06063c3a5829311c223f40a583aa837702cc0568792829704ac42e401183ba0a62003c07907e2148454a8001099212f428f8b0d0a4a2a2c3158a910126001c5018889125e052c17382e5122e0ffc0f48521152a1cc43e6841b04e22a4424c84c9097a143c28b8059002206ec1d841e9928e2a320a5c49908e62a643af89e5029506ee03a854e82971c4c36483aa81cb126416987b0800f0fc44978a9109322a5439887cd083628d431583dd122a14b41ff814b08e62a643af8a1d000e1114546866b0daa278a04ec3e30819024e54b887d0ed901e603c81e900f2093c03c81bb152224c42908001099212d428785170a4a249c1b5890f06e60e84043802903ce027410c8a8d0066223c02b80e5152a18e424c873107b2075404987b90ebe071454c880900e628742d6839b0f1e000c3cc424f925e2a2a0f4c927152d06ee49884c9096a24bc4938a8b06d6243c0438a6a80f32a440f4887d152e12f444484c900f22a341fe8aa10052148424c8059013a2a2c1d886490c9e213204eca970002132425a84cb0e2a043c17281ba80f3147c0f4887d152e27bc44a88931406148454a8731099212d428785170a4a18e4548807905ce119448b893f128a027438a81e70a2a1a441748809152a1cc41f18a99116e0b1c220409d928e2a2a03cc5250a42147c0f48893152a1cc444a8639111238a443e8a9713de27e45018dd70002132425a84bd099639342878517161a0d5438a8395005214545488499152e2a54398869108e611f403c8297145101e654b838f07262a4424c8473090e093c23e8a990b6a1f2438e8a950e6234e410988df0006098c1cd894708821f94612809d1d3a17c415a817f00ae111c10c8079136e021c45b83690e8e03a4534878286ab2a4424c8a950c721a0436084730ebe084a163c7cf08190a660be81d6852f2a4424c82ab04c72a44131839a83d32a642908a1d152a1cf2003ca950e621f340038a9108360164138844d008e2a8451f87b7038728742f58a148023026404f80108377132c09f8395002104fe04f860c827b0b1c203857a821f04f443889a504310046014821880032c340008010820b202436881c2813b2a5c1cb8e1505b213f40948cc11992264c684898b1a0a3474291800b0c0a26641a28613084a185c75f87b115323a346e1845905d61f6c31a8de31bf21bac7198e45113204447538eb709f208cc178897909ca3acc7518e9110d20a844c78ddf1b9616a44684093904207a2008c01700220054414401d943a1eea003c0f901f614ca000c521152a2a4c0828a970002132425a84bd0a3e143c28b8b0d0a4a024c14b8a99143a001c5498105152e2a6414b80930a42132425e851f0a4a0d7c1c04007800e007404e862b0c7a18e44158a8b151a25a41b1810f06aa16cc4448824813b2a5c1ca8a1d152a1cc4413809d098e1e4c1f48541122e029404d889513f220d41ad86db0435027654685b30f75001e54c8a1d013a024c1f88a950e6200044168299052e027404983f100022a5400386390c7e04fc54640078e0e20d45a78a99143a2a54398895f10ea0e4c1c78a910932115440e848b0b6a121c54689e3000e22542a08a15127e26f40dd47079522126440e8a8d0e0d20b6413882d143a18e44158a8d12d216cc4448824905b20b42d987ba905b2a343c98541122e280c44a883504362a4436484990b6a1c4a383c38f07262a5439883e3153216d43248a1d12be21d424587130d921b44239870708fa121c497892d124619ec545840b0fd22514004824f0b22261c54d87470f0a098c10e4707922a215c1d5858102562a2c4e8870684c705f4131481d87fa236a3ddc88910591c1e4c289a08b6b1d7c239448b90061d7c23943b1952a1cc43e6881c827f0d5454c809d07e20004320862b0c7a20ac2f58a8b0d921c4c3af810f027e2a44130848b08e50e0654a8381143a2a5439885b3111220b21c0ca8d0c72131c3c985b507d2150405289f91522192424c83810fca24221c0c1d50dba008c1adc7e50f410aae548849908f10416541809d0126147c43e8001099212f42908a95161a1494493835b020a0aac4158a93143e25bc47042ab8556126454842ab90fa249c48c83ff07022a4c052887d0f760aac383837b08e62a6436483b0820b147c43e8521152a041454c4a838992136a0c9c6b70326087a53aca910932016453a4863833606944d342939506218c14944db8842136a034ca9509422a8a033c06700be0e1a030c06900c20e1a167c219059e223a417ca97105e0db2530c4fd152233046648a608e33340c68e871895472a54123823e9543007400c809907360e1a4b6ca930fae25b254fca8b0bbe24ac1bb453d843618dc341434185b213f466489931a0a0d0429e8a9287631d7c1d84a9d8b16273c38840bb87aa02ea54dca8f03c200e44d04a8988fa11c24dfc48b08e1266e173885c8e8b0adc4cd466d8236161c28142e9937e2a3a068c21905d203421c6ca9710fe0e320f5ccd319aa) (q (ReplayFast.packedGroup 6 0x225454a869106bd236e50e8a9891a728dc54a46378c6e23362248916916b1abc549475785b61d5a0b8c78502e21df2456c95f11411a0e07c84490d0522ae17386828d97153435d45778d9615da390c54d08d900d60618035111d076654881d71586076212ec72104ba07aa452c2cd09bd146628c8a4a90eb22243dc487184021d065498cf90e81150e125854290bf15a43af8470909b1d7c229482d952633e441240798fa201e2414c6e115212096687853712a1208619a8a0a903b273c00347ef800a19223d9cb4910b91ebe54985d90fdd1b8640e85210f5e1ecc54c86390c7e19043158a8d0cee2a2c136805900aa1ec454989fb11061b8240eca93153218fc320837b143a00ea3f5c3fd056a23723f1c927142d1eb6170843c8c371ed43d6861a8fab222c3858a8e8f9f10e410f47bb9526287401d4007800e2a623dcca3b11562cfc50447b18dba20f23c3c95f15311a0e37b868286d70b9c2a68917010224ca074c0e301d20daa3b8ca8f0d2215aa3b6c2e50fd5159e49a8a23139a1f542b347678926105423a41db84e601640ed45e98ba60652223c44710bd17462748a4c8abb17442f4855c86270b8418947658b161f4c32a470d8e1a108c268842100021d9443e8a99143616f44704765924a2a52386ca8f14e22a4a28ec5750db61f9428e43e584a61f3421a42bf951624ec1f2403f951600fc15f41bb83762a621eec3dd152114f6224853c8643278c54c42d186420b421a0c70d0ecd0c8619083408ae703ec2b9474b90fa2a1a336c1150cd90d360918a2c849b21f41a64113849a044a197c32f15311d1e444888710fa2a8454b43af94be0eba23cc479152101e64b0807888af0b8422b42a385462a32399ca3515291c2e1698a4284a30f84128470790ea2a6236ac70b15311a563f288f28cd7126c4eb461b94222d6450543b187622a52192c2e70649173e1a58209017e020a26dc7870f090d261a484da825b09c409642e38b9e2a52102c2e30409015617280548c2b225436a430995220c2c18482a90c920752306ca1d1525178e1cd893c8b6b2a644af8a1d0425163e54986d10e661f5c46740a9861e0a34054806f0ca50c5e18b8ac30631153e2f587128a8b0b9c24c846c8a732a54348858e83972a4c54c87710d92072a291c18f138913261f8836a897b1cc450e8a10896b2a4c50e8678887310e4549448b85c2122a256c0510731122e24c88b488cb2a3c362862e88972a341fc80591015111e58c885a8873176429c4407919a016c41e43f59522126413383dd8046075c0288a7c8763151459e853a86ef1f342cc83770b0e176433043a7872a0dba1c0c6dd051900be5478483005d0df61ff83f30a810d8e54c86d1143a06821afca9514be1cc4409858e86b7297c44488a516be1f8a1abca930e622a4c36887cb0395044e1d0811286ab2a341fe812e865f1b4450e856e864b0adc187431387e60ae2164c70f0e4607b214cc3971c89098e4e98a98849f0ffc1fa891683d3108421184d1133d052e2a6843c80ff03f407c80fb064901e6403807e80cf2a2c49786c0809f1cac100837c80771ca451e837c80032a642908a9500022a4c50e873c80730e84126856280571cc4027402987e211844e78a988003148454a8001151e224c44a869113de281c50185251526204c3e583ab0bc61b14456876509ad00060008a92801300ec22540078da21c4a000ca91000e01e41f88521152a132425a8d390a3e39342878517161a149438e802b00ce38a40a5887d1406224c44a89ef152e38541cb8001151a30e431c811f198213f41648cc90016264c6848605049e0b9c23282d3122e3afc6e18931125e24b449182a5184a110412987cb1316341468e852313321f6c01488d311a2372c47f8de50dd6183c71984250c36391444c835704c60e5c72288991a721c7408f84fd1992264c46988d11b962a5429b8d0f195a18e439883e307e202cc0f381bf15323a3401c8997037604441cd864503d226cc0048cf9065a05444c483270a0e0cba131c36f010e022c535424f951a2a541278313093211cc3af8a990e261b242248298849f2a5431c84408297098c033802b000e148454a87310a3e14940a5824f143e2a340008a96865f3a7404740298932132425e84cb0a1e145c0088adf065e0fa41ca81e7005207542a6830b061a2414006432f8142026c535401185561264008897b07360c341f4854701421532189ca97090600f441082c78c9e185214cca95151a18e424c87310fca14542398a9909161d7c38986c9043604e4095885b0d2900061fe800084c727a44fb89f90a422a54470424f952a18e42a040678a4a147c290802b152a28fc44480670a81052e54c8a1512d2259c473402b8a422a5439885250056007454c409d8a9a29ea033c8890e62190431f81c3153100ae015895f153100ae1ff800700f20fc42908a950e62132425a84bd0a1e145c292824f0c720f8c4a2893f00ce1104493892d04a61f2c54b81e9005602740458028813b249c54b892d099201e449f89450a422a5431c83ff0932001c1f88731096a143c28b8b0d0a4a00ac043854d0916027454c406787e22a54398863907c6251449f844104a61f3c0f48a950f96094c1f880670072078454c81bf143a052a015c927152e24bc4988499104e079c1cd803900a200ac0df84650625) (ReplayFast.packedGroup 6 0x1fc3da801c80ff0a8c211842101aa2a3406f84a1082a0a0c05585bd153208d431d829911060b1c03f8a8d12861eac2f78a5d14ae1f3454c88f90fa2241c0a384991521051e23882b10ebe1b7c2c0866104fe166442c8147144206d4345407f951a2a64168892f00fd0b4610d881b03f50b1e54c888301be250c43789410fa10ac623888670e7215fc54742a38b7a23da14cc423084218ec06a8a8d12861b7414c805b05450a66116883c850716f406c80d7091e23da13fc75f042506b602d80a8815702ac52f88890cad02ae01385bd0156032c24788f68157119c01385bd045a18ec11380ab11ee123c05f8a8d128623dc17387cd153224bc34080670f7a245c33087b50f56295c52e828300b609fc3e884070b021b742cc814705a627ac10988b7035a2d2440486cf0d160d0410f8a3110c50a0e546894315321cdc2a883bb0fa222e446288830d921b5c45b894b14420ac4432868a84ff0e0444140ab88ce009c05582e70b7a2a64116863b01ae194c247822500de0a3450e8a3b00b6186c215869b077d036e06d831684970fcc4be423f948e23020f5c0ab004e08620f4c5d90329072e2ec821e837f2a3c3488159939e1b4431740778ba6166a039c07700e607620a8ca9103c212b20a4ca8f0dea1192095c37b0f71037e2e985f48117162c2b5404f8b0e163410f85d5134100a6549800110fa2a5c4f78a0313f2281c449889516b6221c12380291522013c54c849908ea11c425c84d1084607a421089d90a9a128441487a7151a021c006824106d20dbc05283f10c9e22344e38707020a1e2c4a2893f11ea21043184081952e022c1d3404f800221f454b89ef140627e402780810c02030c2478452805333e43018cad0fee04a468386050906370c23e875f02a22a640a4880d037e30e408f88b10e320f5c7468247000200a443e8a97072e38544448e2913de280c4fc8a07110e2a44660898b0b520c043ed80df152205440f540df82562a4423e875f09062a6440681bf151a2a4c000802910fa2a5c4f78a0313f2281c44388371092072c1ff894501be0d245488a93000200a44f789f9140e2d6c3ce87a71082056454981890526135a0acc3ab0442056405f84a1091e0a4c13f4159848e2a4c43e8a97048209bc12f829304c2092c2d740df85da090c11f85bf04e209bc37182610f92121438a833909c2037c2098486825737b430884250c2e0564414879d0f4e1da40958a991d7e21f454b8a911d1a00044448e2916b6221c116807b018e030c05f8e9d1c9a123c22c82eb0c6a0b1c27d8011081d04ae30082410f2e09bc12f821f04c21c5419c84b109720e842a28283075604ac42c88f50abe02941f441598e3a30e467c8a93000200a443e8a97072e38544448e2913de280c4fc8b5b110e34ec1768243047e16fc4ce88d1065a343c1378e4d1b96141c29b826105d623fc4dd82a10e2a0ce47198869053213840738e91113205646128111064e3aa42e68647132e0d4475b85e11d66142411982f112f23afc27242c79c9a2a5c1cb8e15105a372c47f86eb1c66391444c81111d4e3adc27c823305e225e42728eb31d463a4443482a1131e375c6ef427f89ae202433187430af1092e1d0833883972d6c12588290f3a1e9c3b48039027205540e583aa84970bb44ce863d122d07ae103820913e2153402b88ae837f000454889d909a2082410386ca82932a440a4415187e22a440a4c895090600044f7875f140611840c48449075604ac42b88f5125a248c54988030516216c09c81490da62a640a887a7007227642688209040e1b2a0a8c9ef140627e4503823f0dda2a342ab8163043e134c34787ed081900e6235855102c6087a014ca9310fa2a5c0148a8f000200e20a5c2c7037d00e62408250805300e45ad8895112600a454688d313de280c4fc8a91047e00a461c811f09fa04a400588951126281c501824b0d8a298468486050a6e343c68d8d31007234ec4cc83451982089407d8b5b151a234c43e8a9709c60f84288854304c60e5c70a88891c5227bc443848108fe32ac6e18a991d1a001c1b1832f0a021f6c1f88369121e1d2c1d0808703d605442d6858f04fe33e421f878f184a0b4419688df136e0c9c6e585070c223abc70f85cd11fe26ec15084251c6a0a641a3861906a60cac20f8e910c8a3aa475b8ebf09f208cc178897909ca3acc751814b1d39092e01c8d3b005230e408f84fd0252002c5ad889511262a34469887d152e138c1f085110a86098c1cb8e15111238a44f78a0313f2281c44383ab090211fc1108cab1b862a64746800706c60cbc39f86d107e234245488cc106d2243c3a586050a020e8404381eb0a6e0544152843f19f2158c24785a90e321f5c18088d1184a1f6c6e585a31bca23fc153860f0a161bac28386171c660a842f383530656044411f8d0f064e26dc2e68eaf068e191475f8e911d523adc27c823305e225e42728eb31d463a7427a86e505be229211fc04f110100e65ad8895112600a454686910f9618e42e2402990fa2a5c27183e113de280c5038893005221f454b83e113de280c5038893112a092c28888ed04c600e43e588f311cd00e605c823f04da2a42014ca9506be20ac362803900520da2479c263152e138c1f086c500720da41f88006847f092c11f48e78756120454c858311bb1b443b8435f9126))))) (q (q (q (ReplayFast.packedGroup 6 0xcce16c8500860314945748a2e85bb1f342ef8a27069903fe07f8136801f003c00b8202857318ac4ca410d9522061c08642a385460a24106898b023e30e416c8c2300aa2a3a15bca99101a26cc10e42a388420a24101429588b60dda101c2cd04062722059c0ad01660e2a101c2030e810a0e664899284bb266418088711a7108761418a98841b2a4c67c85a911a220941008d3883df134477441d1952e098438a41bb92be23da0d6ca1d12be10fa0cec8231526289c259419984021f020bbc699153103a6395873b047902ae68d8d30814f297c0bb4025804a0c3a00cc4191146153401282b880232a641c683208013002439d8a3d1532257c5488019046a18ec24c819d14be03a40ce8a5f1522126405583f100121cec51e8a9912be006411a822d0c76089c0e880a70022066406a80590545066654c81d103de2a442438a97066a2a343f28a5f147a2a644af82b709822a4c50e802b0d2a066444a8691138e06b454787951366193c0dd41ef94be28f44af84bd152503a654580b9017e2a34008846d0e420b9c112844f1226226c0cc87e514be1cec54c88ef01d22a4c3578a8e8023030c05f8011091e28420e8ca5f03de2a420ceca91093202ac1f88a9912be031c30482e114de2a2c0ce875f10062a4a06ec887066a2362055c0ab044a2a4400c82b7046a08b424c80dd01960b7439040dd94be02ac51e8a8d0fca18ec06e8a8b0ed608d454c8a91093208944af81d11532257c06c80d713e212f454941d1925e245c17384710ebe2a4c50e8067042502ae06e80ab15160fcc31d80d3151a1f943b58a9100320adc24c82e10c4629bc02d875f0aae1a1c2da8a92838b1a4434f40ab953202ac50e8a9281572a6452f80dd15161cec51e895f0c76285444a80aa8227123c35d40dd80122a6400c82350c76030c06380b9017e2a3406e895514be1cec51e8a9912be28540cc83ab147a1cec52f8a9912be285444a8a110fca2a4424780e9116a2a3a074ca3d1532257c39d8a5f142a151448b893108c1037611284a100122a6418e8a9700fe0ccc00c82b701ba0a5439d80b9151a1f9451e86db0efa02942cb8a8f01f6297c4af8a91045a089c24c8151088e0e14327839b00e623bc0e281d1097203a206ec225017e2a4411a81eb044a1b2a06dc71f04b900464778a988013004454c895f1522006415b807f0c76002406380d307e62a2c54683c70c46016c3f2862d08d5018e19885e2801318ec1168a9912be004400c8a5f0a8206640318a8b1522028c44a86910012016c2cb853c80130044548888b152e2a6431d822d12be006452f85410332018c5458113014602fc44a8887093208d441e80750a8e1b741b586cb094210c400480a70c6e0e6c498837080c7297c2a088950d22273c54887d3128202ac1e986c7085e022c1c08a9c80232a3c5488019056e01fc11a822d0856103c27d806309320aac28c80110c76121a008ca97066a0e6c4bd8011070a0fb4024809b043a1aec238848f0972120401283d9107a1074459820d01ba0e92031ca9100fe13ec1168a8f08560adc1f98343127a018c54882ab05c2036c10e44a5891e18221dfc3bf151506b654687e50e461a840d6446583a619da203c92b066f177c32a41ad951a1f943b58067043d06760698a8d0fca006454c822d0c7606744da84a5094e06b402d82a283df15143fc4117880e2a42054ca570acd006631d8465151a1f9400c80c715161dac51e811703de2a442de8a99045a0fcc24c82e1015229bc02d875f0aae0cdc34387f50949142e34085b489a712940f444ad947a1372243ca5f10fa150200cca5f08ca045c2de8a990c7628f439d8019018602fc24788ef1421006654687e5147a297c2de8a8b0ed62a4c26e802b082a225454580670156198436d89a680132a4424c8019003601441fa80090839121624c82d310cd11ae52f87ff0b2e1a7c37b83aa88cf0b4c43342dd95220ff402c82dd061d119606781170196123c2de8a991526287401d42dd854607aa0d6c22d0c76035c06983f305ba06b42ab4447953216f426084bd1525045e08b8a90866f2a644af880d11de0cda08bc609046a18ec2238a97063e045c52f44478c1208d431d8447063e2a4c54c8a8f0da21f2c4e78a5f0d3a113c48b87711096160c2a74447888e182454c82350c76297c34e85410d760c7c16f8917126224bc54580b909422a34112860d11361186549802994be2a644af873b147a28443f2889506921abc4d580290521111e54c8447143a2a4a223ca9314be2a644af8731087e01fc31d823514be1acc11680110d7510fe52384fb142110ae0be81dd03b1103e54c895f0f750fde43f83f6880f060c0ebc1d7034e15e21f0c1810c96069c0eb43bf8b6a1a140f4c7cd03d10eee0d284468117022c54743a7908e1ec21c0c6dd03ca07621b1c2e108790d26090811b04261d7c22943478f9a1eba1a0c059065b2a440c1849d051901fe03f8a8b018e02e45468774864f2a3c2c5856c862f2a4c39884d680ff01fc11a863b062e1aec5484317925e297c444852c85db079438b8a8e80f3086c224807885a3016c36e883c858f203410f42b18c922a3a151c06f05190a6624f830480ff01fc54942838ad22cd42b841b5922e2d5c48a407f80fe1cc20a3c6d10e2102ae49788cc80ff01fc54580c3017e123c151407f9532) (ReplayFast.packedGroup 6 0xd1c54941fb84361f4440d81fa89a724bc0ca81170b021f442e989ec896f2a3413688f0842b297c10a44b389a62a2a1daca8b074201141f283b4895b053442d4451952610e412987cd08a108de13887e5046d129e4b5843888e711cc586847089470b9c170891688c724d423144978f06230c3c0442b8856375c6ef449188921d3c10d448b893611c2244c2530f9610d2243c61f125e240a235c92f0f791186330821f0e2e15da22dc78311861dfa227c6d11531022e54789cf011505d64af8a9882cf059c0ba877e85b30b6435f8cc10665112e10f866112ed040e54c880d0205111e54683f908872a34548844b08bd08fe53a823e834f28f40d3443f95220164136807480c7264c3cf811e80370fcc00d82a900c510c649f8923123d102e5468273103d092e0f081dd0495101654881e709d50326548826d01910e162248298847b2a3c4e7838483731484236845305ca0b7c0dc82cd047a004412043858b06101215dc0590575085e54985df144e25b210aca950c721102105ca95027a1cec29d41f794b6085410581f7042e102c1c2411f823e1afc66089d4885f0304247404f809e2a3a021c043152110ae6fd86ea85970b2c4ac44298fba37921c0c7db070104a60948d06884f04a4684400b8252002a05ec0bd1a090b6616c852888330b6427e411f823e14a21e2c48f07890ce619c8a9682e30b840b84417908a2a420edc1db15210ae615c8a94802718cc009419983322a520f4c1e91515103e512884085ab207454c403585aa00d216dc0fb0d05008606782db0041049e13880a5024e156a08bc1171515101654787cb11b90f864af803a87a722442fb43c9823e13f2055cd0f0a6e02aa1e3c72302021bd4362857285ff2a3461d877b05fd0f162de84ad15310eb621f895e87532a3404c8061025d0a66497862b0369074e13b8405053104f609e862b151504f631c81d3147a2a4454c80a302790e2642d885907e20ea209ec6410c5618fc31c8a5f15261cec00e81c3143a200436d80b70d921e6c3d188cf0d6e04f43be4305892e10041824341892e0c120e9c63f152619040e942bd951a016415e4339944e12da126c5bd04990cb654b833515090c8e71482a0863315945978552861f13b416142af953228744af85b5043e2d24418429f8b7a0bda14eca930bba25c2146ca8b0b1605ca13ac7230fca199211fca8d0916016415e82af0a9508d631e862b046d08c613a8026821b2a4402c849d021900de10c8037059d08b6403821a844f00441e641eb951617641d941db80b20f620ebca8b0c56190a0e9c87d13e907161cf8b61114d069e1e28a0882e3149c3fe41178ede128a074ca990d9219fa072ca8f01fa03e44e785830ee1032654880591079031e54987d709a901ee2448a8880e71284037c2190a9a00cc447405d855e0b7c1874051834e076a024c6b70cc100a62428b0d01c9004e44a855c80232a4c11a8a9900262874548849905ee004c11a8049109a2a4418f892f0c76017452f8013046a012454c884d002201441f8851b100e2a4418f892f093208b431d80c70172039c07780c90942110c5468339044a086c0df83950c9e0e441ee802880bb1b7c2da87cd0f5e2a62028c01300922a4411a831f125e1f3454c863b03a605dc0af86c912be297c39885b5069217641d580c90321004654c8a97008e286c408887b03a60042024ca9911de0174024805080bb297c54c895f02f101260248a8b1126225434880b9151a02fc004822d15f61534112853d00b619c416886690a8e0eb2028c013046a1aec5484049951e28f41138235045a03a454580b9151a1f9400988e308a61d7c52f8a9912be00244a280bf04622a44365831f0932089430683e103ae238436e88f507561e140b88a931082084c149857d10b1005670a8dd70fba0e046f1842506463a3400a40438856009627d8024804f127c5254025866a25ea00cc42b1521004e00984991521005654b8e15072e270a009ca99045a009411180bf01ae032c5458a8d0026297c0a88a8f0b2e0714449884e8027009400c8a99063a2a5c03f800907fe004c00a80430092017452f8227046a08b40748027017e032c546839b147a297c54585bd15320ffc31d8075152612f401587cd098223d4482830b1272277428540278b7a0e1c1c484c1047e109c417836d08520a7c154829c804b00941168235004e1d7c23881eb061601bc1464027804e297c2de8a99019e123c51e84bd1525009e54680270186123c52f85bd153228f425e8a92804f2a2c01387cd1525009e545892f0c7627741df8a92804b002401383ff004a123a013ca5f0b7a2a6451e84dd1525006652f84910032105c11a8019002e005439040199522127403f82b5153200241ff895f004e08b4548849d00120ffc118823500260064028811708a501461168341002601ec00482b5152212745468a9912be0cb402882310bae01cc18c8a8b07fe006402d8225046a18ec54786bb05ce22ac1e34027804a08644828a4709ea12f45494025804e00921e3c3ab0bf50c661ff83c9078e240418c86a510090d06548834101a90e964a98a98870b257c01543818c1e375c6f142ad89ea0ab21bbccf90e310c0649f82c88547016424c830e841b2a4c144820d13162a441518301001f003c3b6834d002a080a1b5c33510a2011a1a6c4990e41)) (q (ReplayFast.packedGroup 6 0x15b209dc43303c20ab2097ca8d01321a340974137885210aa03bc58b00ee14e207fc88514d9022e1bd84aa8013022c0048a8f0c5603fc32e892f10661d942e981bf153103fe04582e700122a3c315827100b62a34497883307fa03fc3e687a500fe2a6207fc0ff151a0ff40fc844d0ba6026409d835481ff004453c40f787561cf2045c7e50012022c3e687a5153201fe03f8a8e8117002454787cd00b62a64368858b139e022c2b687a702a6065c546862b125e093c54c840f139e162c36887cd0fce03dc0bb8861144206dc4358aa9082206a425140f78da2201c40681f90876174c2d540f5943a0d7c39e40f1882a144a03fc6d10115002631582710f9a016c004892b00fe0b9c41a88331532289c40880410cba199c19b88cb10860c8203fc07f14bd010654683fd0082117a03fc0090bbe03d403f8671121a09ac13e8a9880ff00240e2862b001224ac2ef80f5151a093c13887cd00b603c403f8a9904fa09aa03fc91f00fe1372078c0290c56002449580df0bbe03d4546824f0f9a016c3058915122e042443d807f01e22a6451388110ace1b244f08763000a1de406386490ebe14c40ce40f58f9a04e42c081370e6503c631587cd0b1604dc29c40eb925618ac3e6840703ad037e0a7814d066d010604c8817008204ba03fca8d04e2026440b840300831a3454f4009952e002419a8a5f110e0cc4315892f088a19cc41a8175034d0026138800900820edc1dc83bd0fca110a020c00904e2016c0208835082e1b74075807f14c61e942a285bd1532220c3db81fa80ff016c17380e10932107413884170dba20d449d8a99081e01fc3f487e10ce2037c5338677118e22ec46489a7136221ac117407f9532016c1738499106a24ec31582710f9a2a3407f83fd016e0a8c226832506fe08a4405812f0cc201fc34687330b3214042698843107e19dc0c4857081d7016c17380e1093209c420b86dd106a05d43f282e704e2016c546836107fa1414226832513b60ea452389a7134606c40fa866a81c3279c42940b38d4607a2048c6d1153902363df86488083002449d8a97032a193c3158a5f0f9a016c13889170ce203fc05b808d07fe19cc02080e101ea04bc32480a5000a10ec51e827b0e4a087c0b983aa8083010452f8001147a051454c4041801224ec54b81950c9e18ac52f89170ce22a340da86730376010407880eb01ee02441ff862b00b627bc059849908a60c4426087470c91024651e81451531010602d8271001219c407f8a8d07fe297c0ca82bf07ce28f40488041028a2a620b9c58102e502ce3e6836d0a160e842c6858b037a20242b14041952e193c0ef81e30ba21d1c1c383410c92242c0598040811b18ac52f808d035a2a620ddc00905e60bbc49d862b00b6297c48b83ff082102360da891707fe19c404640ff81de03fa0cac27100b60f6205bc14f145500260048a5e815b16f442640658b7a151202fc2d708dd00260048125029a019402f84a90f9a28e41d5896f15321b2445b89b30325017e0328009024a2a5c31587cd00be0654327864906e602b454c8a1d016e291c51f85b30fca2a320cac27100b60f620a2c95f0979019624c806482873afc272405f952e0e5402f836e80cb1f34138805b07322a64004814d00ca12a40a18649000a19e43e74143952e0194138805b07321f9427181df03c62a3407a890b0ba2145c18240818b7a217a032c7cd0c5609c402d8399152e193c497836f06e6017c324831101620ffc251405f874209c402d808100be01940ca865d06a903d65468099028a0fbc09740c78fce0a4a004c00911b62a644af803a816f12f450788950bd500260048a970c561f34014892f01ea031c2548a990376193c1b883f1016e04e40a185d90ba61d3411340b7925e2a6420787cd0e6604dc2e980b6844f19dc0bb88b70ebe19840aa885d05ce126422a8b0d08e1050e09c8a99067a195438186c9029e197437c82c50a0a1bf205bc7e7016e0a4c224885c826f24bc315827100b60e8c32a865d151a050c05c8136837709c402d83d8818f1f3407a8a9704e2016c1b7864f07b1002600482d1001206ec3e680f515322a5c315827100b60f64327851906de0fc425480c70f9a148414785d309ae1b241c282e1044d031e063873285a30d6c54c41bb80122a6401481ba80131f341688009152e18ac18b864f0a320fc40638a98862f09c402d83d881eb24bc315827100b60e841d1865501ce03d432e8136818f24bc09c828f0742174c1b784a9018e135c0c486f908921bec42e84ed02aa0b02168c7cd001204e454c8029115a0eac0c48316801314a400485bd153228f425e40098a520b44294873300122a62168c92f0b7a2a5c31582710f9a016c5868a99051e0e842e982d109320f6401388830c9e112428c836f07e212bc485885d06520fb4209831100c3018432440098f9a016c2118421051e0e840048757059a0d7434a8a8c8013002406a8671151914a6294805b0e6614842a28a970c5609c41ec870b0c9e146449783f1109a215a294ca99143a257c01d451b822a0474091c123055d0c5e3fd83168a331f342858281095216ba288c87d1429101e0a184068a170dcc38a836d15160e8449d87cd0b35010638a804106d914063e685e889fb02ac67d871889d7126423644dd85c2117a26ac2e114fd0cde3e68336868f) (q (ReplayFast.packedGroup 6 0x3841d8402b89ea0ad44d78a5f066a1c8c1e5840d00561f9c1d582250db626042f881c912ae2a32075c723034215bc21d85ad147a16d44c8816681d32a3c3e589cf0da20d5c0b985b481cf087c145867c81c3276454640df8f8e1f7c3c585a08177016c3f280e113022a32057c4191326330466440a98ebe1d9a053c95f0e46287452f881481170554256408180b60c4a024c2e10175010600480f1086e1d9c49782e70ebe077c54c83470b690026315804900121f34391804114c626543e281390a4203fc04540418e4601240e28049093201040578275126a037c54c8811144e198405382e10102069a053c041015e09d4024893501be222c54780090e462a6416e821f000a198402784850932177c3e683f7015211240f1875f1396213449c80b70b7a108c1b2891b014e15344048a0d02720ba418c85cf0c9102be3918049038a2a341fe8723009224d406f80090f9a016c4458499151e01742428a99144e0b741a380af01f216dc16180a509da1bec0778319002223ea057ca99151a0ff402d821f0cc2013c22481e3109a24e42de842305ca086405381250c4e03ac09a40a784d61242027ca9912c603a2020c04900121f340208a63009e029c43e852114d9029e53187cd079e164409c872d0e5e1124084404f8e6206da020c049126a177c3e6805b1116126402080a3014e0fcc17081a7127202bc54c85bd056e204451388310a06013c0768107079a0d0c1cf40a78092039c0a080a681cf01244458a8f0932075c49a80df0012040454c80a9144e20443e6872d0e5e24a4224826b0cee1d3c084875b10621c1c10f8a5d01cd04060e2804911162a3c02080ad153224d406f80090f9a154c16084ed0df609f437c40e7830a14fa056c267048e00441008240812f0ebc38685448083012424c893501be1f3402082e101ce069c49c8a990bb616f444b4041809224d42a486270932037c2ef87cd0082176c32f86590b6e2a644088a270cc219dc42f80e9141a115a020c0490c4e02b449a854911162a3c06f85df00121f3402d8a8d057a0b0c1fe8273002213b4279840b012e1bec4a686ad02021be41ec804114ea1cb4324854d038a0aa449b410186320ec4396872f14ba28342978a4881df2a6407789630df102b602480ac81df2a6409c82c50cc213b445b86fb0d921be2073c23f151901260248a5f153228f40a240d180b61b740ea407f87aa1ac417083cc80cb06bc06840498e4618ac00487cd0092298c290859080930124032800909322a6403f89cb139a24e417382e1016e121a03fc04900ca002413a87cd0b6a01fc008841a80ff2a5c0248065125e1f3433685d300ce002454c849900fe12140dd84490a8a0b9c1d0805b0ee6123c20d83350412147451e40b7928a08a2048ca99043e287441840859532084c50e407f953209d43e68a8f00fe162c4e786d1027205cc33080850ae20adc403843b036a06fa032c0090f9a0194008841a80cb02442428dc30092016c5468d0f0a6e30ec1e4800b0c0e00240328cad023e109c05583d7016e039c09085b5151a0ff424c87cd109a24e4211854d013e1c2420d40e78092016c546809100ca2a641fe80090f9a10ec0f680a50e12154c09c82c30b4a13b427786fb0df204040c784db0f5e15ea05bc4851532126402d83fd00ba3afc4978a97066a1f3405b81bb05ce151453f8777021e39340c081ef041a0974714801480cb121454c805b125e00242c589cf0b2e03bc07382b700ca067a073c92f0f9a039c54683fd093209b4384880b0372027c211854d08bd039e07385530e021e32077c14f03761d942e9844881cf10ec10f81ed0bb205bc3b240918092016c54c8499125e00243e68a8f00fe162c4e786d1027205cc04280910022106a048c7cd15322a3c4e78a8d07fa0adc21d81ed014a1c2420d40858da21f342de8677053e11b42e982e70d7a067c4ba89e080932a644af8a970932016c3e6808500460cd4117892f0322193c2428a990092019c33681bb01ce03bc2e9828105ce11241b783f112721b2418a4049810a004400487cd09322a64497822f00b6154c01181910122012450e4085845e00243e68085083506ee0ef8b4903d1012609c8a99058213b437d86f90d92012445b40918932075c24281bb08a611c421182e70a9a088c048419195321f34547858b139e1b44193817305da064440689b3143a15820c8c7cd0395021654b8335125e126454c87cd0402257c50e81bd0c02277435a81910cc21d7c4e78b49109a24e42ce883108461534404821f08ba001404283b50c9216340e041bd95321f34547858b139e1b4408181bd02e6072e0e58502845f00243e682bd0022106a114c6690601048e08a8122844f332403141fb948a1a820c8c2b70322176410941f9824212ca0f4c1551139078e54c892f03be087c4068465056d077e0aa853483032a640d64051830201442bc40918f9a1fcc348809083af016c0f28022837b045408e82128377016c0d98022829324bc54781bf0292201c52741b794c6149c2c8418983120a1c4f041b58be607b20d8c3ab143a1cf20d6c73114be0072004c723001106a628b84fe834f0b84275419d85c209e20cbc7cd14aa28643f840ad925e18ac54c80df1022289c439875b06ea20c405686d4832b087425484c882eb0b8422341379b9604da0b9c153029a) (ReplayFast.packedGroup 6 0x994130807680b72a341fe805915321b444458a97066a12640ed807500b501fe3918a990da22a2c31587cd07660be417e8067074203841b4407787660be417e828080cb2a2c31583b3125e0b6c2e9822d149d013e54c802515161c8c368888b152e0cd424c82b91026251c1388a8d00b20ff40ed8075009e2a2c31587cd005206cc239892f05ce1fcc03b404f809e0b4c239805b84c62a2c31587cd076607cc19382fd074204bc0f8829a809f2a2c1d989cf0ba60522012c02514be004c54c4025984610646608cc9004a109c547871d195a0ccc4bf89490016181469c8999068a00a46e183811d7e1264545862b0f9a38a43918a5f083611041718271151a01fc54c8e8d02a2076c1fe8397063a11640ee81e500ca010c02d8e150f1a39344ef8e9d084a04646e581370c2e38cc1758e450c6a22640888ea71d6e13e411982f112f213947598ea31d2221a4150898f1bae377a023ca9915162a5c02385df009e283203fca99151624bc31587cd152e011c1c686270bbe289c506867710ee0622032ca8d07fa016424c82e10a3e03340d384d508e2108403240718432123c0b5816880db2a2c30e811d03f1018e04d839507d1016e02c849d09ce04ea029c6a9022d012e4438820808b2a5c547803d029500fe085811511bd003e0078a1d12be00ea009ca3d0289003e009800f0932016c108402b94be0d7c2a0402594a20b62007c00f0359005623689390b7a0ada007c31d1c2a2a5c007802504ea126461284190016343c29b86071d7e004c5458e29066a0e5c00a811502aa054c0a68595011a237c66a8dd71982370c6648993084e029c1bb8345070217fc212895b0c2e38cc722802b152e0cd417384d1097606c44268225071201142a6402b94fe11b40f784211d1a01fc1958e4d0b75005618e800f004a09d424c801300b6018c24c803f1b862a5c19a8e29184a10640058d0f0a6e181c75f82e105be0b947268cf9059a04a469c80ab054a266403685bd03de12fc0388053002a012c36889cf00560fa415980af0722036a036c84d0b69018e49c85b480a738a475f820d002900fe16982f508e1009600780f1002610543b6843d05be0b3401287670ebe0b9c24c86391516016c13a85b50006022c1f884bb01ea0cb42f88a8e804b003c21e82e706c618e41d7400f9516028c01f81ad00a6370c0098c3b184a2a2c20c82ff00c6109c055825d063a38545468055005604dc0058605068a0e042128a97004a116474e8e8d0ef638a419a83970c2e38cc0248e451c9a0cac31a8e2908b23a3438e8419084e02ac12e85371a1e3afc2688a1d14be1cf409e800f09d6372c09b82df1c660b3467c8d3906be32b4660822b050a0b2c047403f951e1f2c36880e50b2e06c2015c00f0842080a012c013151a10f43b38481082a00940d68a970932260427a833500da074c202806a804b126444580250056049401f830f0b25014e5458013151a0b4c0298485016e2a3c09e80f4816f082408940b58b2e06c2058c1fb025a09ea056c92d081d029e213837704b9027619a839b07d102262478423016a02240b6408d890a12641698a8f0f961b4449c8172810b0fc40e8408180221802015c811124e00aa009c013063900ae0aa814d0056121442a402b890a266c49c40258faa151442687e28027004c54787cb139e1b440b989cf06ae16d2009c02b151606b40098003152e016c24c80a30c7216540118a5f03ba00941f683fb121602041128084802700ac54580a3005606b4545805b0026108c25c808480272a2c01580ad143a1c8c426895f056e004c1094085893213ec54b833500460aac0ee864f065a0fa404d80a10c92153405840138026297c3f2843b0e7a28f428a85ed0f12224c291405188ea0144390402b893200aa02ec7cb139e051a015c08d00ba054c0a6802b0f96273c2cb8147027206c2015c05d035a029c726802b195a0212046ca8f0f961b442cb80e5143a03da042ce8d184a1c746eb84851b8633e422c8e9d152e0e5c7148e150216045446f853708320b6421380ab1a1e340c68b8a330bfe256c7198e45113204447538eb70016181c1eb8613084a185c175863519820ccc2e085a71b96377c4c7832310d23a447518eb30a1208cc183814312f101760538a9715160174210842301d2108c2de8a97066a1c8c31c82750fca0214330875f139a272c23880b705ce15340438a1d14be12e445b864d122e0414327882680bb2a5c3918a8b00b6287402e884d04ea16d202eca8d13b20ff409f805d013a297c39e8a3d044a0eac09c820b04e20f6440b80a50132023424b40e9951a04fc04e40e1895205dc3b086b7058d037e17081a7085e0f3205dc67b081e1032042c2750109029e5458a9706760b8424c83d500b60fcc1e6805d14fe1ac2040c1e1004a0df41d5402b805602a404084150a8a249c4088a8b11161f540458a17024a00fc2c984ed058618e404b402b81d2297c20a82b5093a28743918a8b0056061c05184f7015a14344af8179136e16e44498895116e04e44d4402b815210542a2870b014e2a5c24e8a1d0e462a2c236895f0056202436786c90bae02ec4c08a8d0c721cf44fc83ab0dc604e4092829101cd00ae24e841508da257c05485450e16297c50e805b0ade03ac001814f02aa054c0a68859125a248c06f840d00561f9c09c81330522)))) (q (q (ReplayFast.packedGroup 6 0xec05a84d104420222007ca99001a004c00780190b7a287402580170076011c010401380ea2a62006c00d14be004c54c400d80322a6426784b9151e005c0128247049a00342418044801b1cc400b80190842108c25084d1000218044ec8a8d0fca2a6450e873d112a09d451e82470482010426784b90dc216f403f806f01060034043851d0812013c0528127036211244a2893f0afa0b240b189cb071100960128037004a005c54786e10e621f9413a8a8b0f9a006454c8a1d14be00042de849900ce24bc2da8661127222dc36481b112ca16043a6811703da196c251402580322a6450e8a8b14be005c000842108462a3c3708731151a09b406a84510cf2009424c802a806f005c54786e115161f3427d820100322c3454c84230b7a24bc1b580670d02287401b866104fe22dc367821f000a2a3c54580170932004403184710c921534411845d0b1a0ed2010c42108462a3406a826d09320b4c15d83fd00b2026404f848f004210fc18d404f9532198410988b704fe2d2408287ef012100ae545892f0842108c54680d504da2c342de84b70576016404f83c50a9a1d7449c805301cd0066027849314be2a6400c802b12be01540158a99008204f400c82db016901560a2898d065e1d7c23a404f953200ac0078019016a04f416d404b951618ac03289cf0b1607ac0f982130dea058402e404794be1f2c53286f7016900e63af847480332a3c015870b008e2a3c00c8017005600e40ff81fd069900e600c80170dc200ac040884d00ce0efa00cc02b0e6228f424c801715321b8423a847d08da151400c8a9914be004c00b8209040e00ac1a6401994be0c7454b80dd0026010413a8123143a1cf43f2895f002221341a485b500ce091c4ec807702e20904137825f04c2006447a85590aae00e4052815d07d2216c258808480332a5c137825f04c2245c0af83ff07e2074425884e10f2622f400c83db0606056c09340498cc20872023c04700561c2c54740479532005c0158a5f00262a34547804713b2081c104834c808f005c0158a8f0a8a1b84545892f1532257c50e8a8d0056005c008884d096e0d2436f804e806f2a5c0238a9e80572a6403a4025951a0aec04f803680331ba4122400f8012003a00bc019152e015400b8731004a126431c8a99143a1b444af8049009600ac52f8945127e0f8c05d88b6809718e419883d505c20f3452f835f018a0304236848f11410126531800106be22b200cc88b002f297c54c8013151e2a6424c8a1d0e62257c52f802500aa18e41f1806b152e012c02483ad0002010403b8479002e2a5c50e873112be297c02583ad0c7225ec04e83ff0fca1a5a00bc49902fa00640ee81d500ae01ec050820f091e01c400b834c80f7018c1f4829700f60c24186838280d7257c31c8a5f0e62071443e806b1022000438681f70ebe151410e8431017501ae31c8731038a0004386819d012d015602480a300490126398804914be2a6440980b48093297c045804900aa01ac078408b80262a62035c07515310156398808b0fca1d4c13a88df153201d422c895f143a3a3402a8a97072e385469c85371a1e32b43fb800b0c0e370c1528a3d151e1c740248493004a38a452f803b01ba251c144841500ee02a4612842708da0adc0558cc11d7e1a4c4cc8333070225fc21289df0c2e372c09b8e331c8a0cac1708e4d11320444322806b1872170c4c182a110d23a447548eb709f208cc183897909ca3acc2f083510b9a375c2e5408b953201d44af8a1d00aa2a5c51e8a8f00921cc40128a8d14be00ec06e807700d501d653180010025015618e8a988093012402a87cb0429015603a808b00a901d652f80a680ab015454b83971c2a34e429b8d0f195a1fdc00586071b860a94547871d0092023474e80251c52297c4a38289184a109c05589990702109430b8a991d1a11640098cc11d7e0ccc4bf89df1b9604dc7198e45065618d403a8a9908b23a3429b8d0f1c52393444c81111d4e3adc27c8233060e25e42728eb31d463a4443482a10a0e0a9c67c85c080ab0c7454c40498e62297c0248813078e06c454c4049951e02342428a9912be01241e382d5100e20ac07a40499532116474e8e8d015a2a5c1cb8e291c2a34e461d83c9195a047c21380ab1332370c547871d004a02345468a5f0e62023c4bf89df026e38cc7228dcb143a257c6608d0f0ef6015461285c313060a841a981111d4e3adc29b800b0c0e0a941c084250c2e0cac31a804b009239344348e911d463acc2848233060e25e475f84e480ab00940468a8d14be2a6450e895f007604f44ca8271125e01fc5478a3d0e62126402c83fd00aa205c04d80a5013e001422d848f018e10ec2a2884d0a6902b654c831c814f004c54c408d94c600040098a9880d713d4249808d0fd601ac4c084930306101204dca8d0732257440b408f987633044ea408d88022a02045c029151d01fe52b80ac80ef12041284075866a08141ea80de80830104007405b9532273c37a86f708d1011e5458a970bbe24bc54c8047067205ec330404f81660aba012ca8b0c5600940278a5f0e620d7c4098a5f0e622a2c1e885d3076500b624c8a8d00b20ff4139807507b2102c016897a809f009454c85971516013c292804100ca00a424c82d31116273c238807f08f611fc4458a97066a2a2c546805b04ee) (ReplayFast.packedGroup 6 0x3304029842709fa26641c084250a423934243803f0082273c61c8a8f195a00dc38e89df0bca04dc3d4802c80432a3402c86f304da1bfc1cc8621019e032c129848f063e00e423a86cb122a1b7c07981ab044a221c54783ab004e079c36886bd12ca0384010402d8e0a387444c8e2f005901265458a950a4224bc20a80a9063e20ec01f4041819219bc33a86ee807f1ca454a8521151624bc30f80670b6227e42da82b71356239435a4011951600245498a91001f1c8c00688890f6e28fc01281c31531002600482e10a3e2a4c5458a9109320044548849900120b8428f8a931516003c26a86bb127216f4210842d056e01b449786c1055d0046546897300b224bc3e6862b001a1cc40088591021a28fc461833f14e6268c4d3893903ea2a640cb8294807b2a64545892f0d822874109400f8c4218743a840099526003c00440358b0e1b7c35c87b2802b2a642da859f093624e2004ca8d0a3e2a2c54889730f9a18ac00683d3002a0b8c0048a8f15322874368805a802b2a4454680d304da05d2007ca9315162a44497851f09aa126454c82e11516251c23689390b7a1084329861f00ce0f9435a82131439002628f87ad05c22a2c5488499034e135423880150842003c5488499148a251c2fc8653046e1e8436e86d90192002421a81ab01a2250c04a400f951a0fe44b980590a9624bc3e6862b0e46003c138826d0b2100263158009129500ce54585d3078500ae0ac8a8e801f2a343918131005602cc007821e805b116474e85c71d6e186443682eb009e00b2017ca9710fa0102016c71b1d2200b2008ca8d002209a40ba402d9d3a11643a4402581f603e4314853280430fc41d088a906d90076314862506f500664af8a1f0e5228f428840038032008454a8003151e148400e803300e900762108423003900660108a950a420c7c0108003004a2a3c54a82470332006402b8729124e017c22985bf15321d7c13886c30cca16d2012ca95004a2a3a00ec01d1529009601e802f0b7e073417b40198032008454a8003151e1484210842300be267a00cc021152a148454b833500422a540018a8f048e1bb402b8199004a02fc31e8a3d0e521e1c016806f153228741a484eb069a017c229803f0932017412184df08fa09c427086e907b609844d583ed00e60e2c45e82a906160c0c052841300c20062016c003151e008454a8787004a02fc54b8335048e13c427484c5096216fc1218a99143a0d34229803f109a11f40e8826107b60fc41b7871301c620244d081c70af100960108a9500062a3c123805f086900762508238800729c424c8021152a1484034806b1a1e14dc0058d3b006a370c1528ebf00ae2a5c70a839702e2393402485bf04e209b461c800305ce0c7c41a883314fe10dc00a8dd70b7a1084393899f09423a7454c8e8d0cca32ac67c843509121164368802514ee047c09487191a06184c4cc89df084a372c09b8ddf0c32263c1758e1d0c6a172444c85c71d6e1c6c759875309720b544678ea30d2633041f883a11d220da4436810700c9000e0108a950a4201242df8271152e0cd401a806b00ae1ca433280030b7a108421184b905aa2a644cf84a1143a2d2436884350912084c0ab8589074201542b6400380ae008454a8521009216fc138806b0e52199401a825b08a61d7c6eb8a990b6a1b4450e895f0b1222dc0018729003a17e452c807103d9000e7148021152a012429085bf1d1a2a5c0b88e4d1c2a01ac39482710ea6015c33288df00d2343c29b800b1a7600d46e182a50c2610941cb826d18722a644af84530ebe1b446608227084e02ac4cc85ff12b618641758a1d116e26dc2da811b08b21aec16f83351d7e33e468189df1b96377c4c78e1d0b9222640168e2f10da3a440258eb70e363acc7518e9d09ea0ad4474818302fe12840014065984a0d3a024c021152a148410382090d96134201ac021152a148402b80490b7e09c4136826f04be00d424c82d30d7600a42478a99127211c403b85bd017e0d2c368847f086a122403d8a270d9a235414e844b07421aac0b98575024e0294596806480f72a5c1ef8261010e0dc41b783f1062901de23d89be8093008454a820704120b5c01a804880eb030c172888e80e7250c45f406f893e01ba038c78b052619ec42c406f84de253a001ca95086a091c1298193000616fc11b839b04da1e4c3ca806480d31fdc1e48cab0dda30e2029c05305b1017e290820704121b2c2108072807b2a5410482070a42017c16b8921007a10841ac81cf00d101ae54a8201110101962aa86f10ad9017654a82070b7d015e0108a8d152a09b405c83790a421bcc10484d10d9501560b283888043008454c40538f3e0a0a027c41f0c89012e20f8ea8805b0444322400b8016181a011c02d1521004e26180128033008c00c404995d202da023c4950351011631286148083118c54b401f81f208f200dc01f003500fe2878076806f0b6405e402b948a02c2012cded007e20e441b8048804300340d6401983aa0e6436e82710f41005e54785890d4d004e0ca856e801f2a2c2c38052801b006400684150b7a2a6450e803a801b003454b8731003207143868731001a2a5c54c8a1f10fa04f454587cd0126177c4958a9f101e21dc23b817b043e1b3c3ac400d95320034023800f001a2a643688a1d0f961cc400c85bd151a)) (q (ReplayFast.packedGroup 5 0x600880150002132a00ac017002a2a54545801905ce0b8414c8a5e80332a4424c8011000211b42684017802a2a4c54a800d1521005600880010412081c57484d10a9a13ac548401195262a64002400f8d0e155a000c0011525002e012812a8013187c3aa82348003000454c895f143a00ea002ca1d07c10006002800114bd0016549851b15262a2c0028a8f0fae002c00089fd0a4a2a6416a89cf0da2203454887510c4224bc0f9828d002e087a002c00b000214944fe89ff152600140048a9115162a541e087c30ea2099c24c8253001e2a3450980cf091e0062007ca8b125e2a641f5846b00ce1ad41738449043e24e440683a48013002c000852515222a540088750800b2a2c0008525001600545498a99001227f44ff8a95000a2a3454583c1125e2a441558267001e010c17383ff123500565458a930002002c2928a99001227cc01883f309f60d0c031801b152a2a4413387c10462092c12483dd03b2126c24e848d0dba1d14475400b95162a4c00580150002008c00089eb002a2a2c5008525152a1bfc1298439152627f449780210de62a42011c52500462a42010ca991516188406780cb0041008e54a86f30a8a033c065848e80430084247884d00450056549800113fe2a2c546891113e627f450089eb0a4a009c00a8a99125e187c22486c10d9222dc54c8660802b2a2c54980010a4a27ac50089f3151a009c4ff891113fa00b4545892f002900b6243892f14a6296430f893f0d82087c54c8023101a272c38787910cc222dc364821b0b02247408b81a30d12095a00aca8b15262a3400a861f0d8100565458a93000214944f58a0113e62a3401389fd13fe087c54c8023002a20343af858110ba0d9c0d2819b135a0b842454015843e24443d682e1002a1e441ce40278dc609c42534023953219f410f880d0775006624c80508023036406b84a480171ca425a8a9880132a5c2ef802e80032a4c0008a990031000654c800b00122a5c0008a92801f12643e1893904a61ad401e400589f60cd4134804d13821bfc06780cb008e0e3c1c9889f140900060008a8b15220014310862b0ea100165488a1d00022a2c4978005001e2a42002ca950f86094c008833509f6008c03180670d6a257c157800502060ac41fa4021806a2a2a008ca1d11121edc43c80250bd5002e54c8a930e52004454a8a91093214845458009125e2a5c0108a93143a1ca40088a95152212642908a8b0c3e019c4af8a3d142a225400582e7089224e436d85fd0b69002e549800900222a545488729152e012451e8e8d12be2a2c30f84c7072e38a43ec8ebf1c2a343c61184190a6e002c6e18d3b054a) (q (ReplayFast.packedGroup 4 0x28ec0a28a988017002454a400380062a42002c01500f1000e0018a990009002600485210a56001c549852710ea2a2c00e88890016150446b801680132a4c004800515310026549800700022a2c54c82d3001e16f420a84210846291400480d50032006c54787d7089e2a4424c826d00b2273c1d38819019210fc0ed818b001a063421d825908e211fc009807d04a9004e4dc823b0e5608242668347051e0b3c33083a105f6004a00dc00105a62a4424c88668033003c2108423001203540038a45082a16f454c8a931516080413483a710322a443798651068e0064548849900020b4c4334019951e113c4e781db001a1182004ca9315162a3454c8019151e113c3eb89cf000e250c30f800900350066548849908ce0002007c00105a61aec548400d951e16143734009951a05cc0074007800e2a4c0028a98800f2a4c0038a91001a2a540008209040e0b5c29086bb09a1001e5458a911526003454a85210012008400f8a990da21f5c000821705a6273c35d85bd0e52287400384b90ac61adc1f883a1003224c41b4402195262a440068a950a421214000401f80022a3c5498a91001a2a54290848480372a645458729143a13643cc401995321b4454587d70ade1aac3308585022d005e39a8044802b03f400f401195161f5c2c5892f0065) (ReplayFast.packedGroup 1 0x1526000c0008009152900060028001001600a4548400595322a3c545802b0dea2a3c00380110009002e0058a5f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8048008006000008040000000000000000810008080000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8048008006000008040000000000000000810008080000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8048008006000008040000000000000000810008080000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 79, 87, 100, 107, 174, 183, 205, 206, 219, 231, 234, 243] 0x8048008006000008040000000000000000810008080000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
