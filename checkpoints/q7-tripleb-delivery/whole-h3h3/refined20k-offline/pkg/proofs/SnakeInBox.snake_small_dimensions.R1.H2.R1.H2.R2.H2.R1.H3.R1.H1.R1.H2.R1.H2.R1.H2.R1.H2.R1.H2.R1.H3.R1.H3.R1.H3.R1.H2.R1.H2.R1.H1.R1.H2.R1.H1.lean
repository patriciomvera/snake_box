import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2d452835)) (.fork (leaf 0xf21642a819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3346584d)) (.fork (leaf 0x10616d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc5a839)) (.fork (leaf 0x1c61ac32863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61dc39833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21c434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x102a03) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ca38c62865)) (.fork (leaf 0x15e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234466891)) (.fork (leaf 0x1021c436869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x118a2f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22844c889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa25449815) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61ac2582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17a2ec568ab)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfa1742681d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4c821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de39c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10e1b9)) (.fork (leaf 0xe619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc31833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa33462845)) (.fork (leaf 0xf61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11718f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0xf61d439853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6604c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a631c61883)) (.fork (leaf 0xe21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434859) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xea1cc32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1b432825) (leaf 0x121892))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b45582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15224444809) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc598a7)) (.fork (leaf 0xba1542681d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2444688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1942a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c69893)) (.fork (leaf 0xee1cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f43d875) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b454831) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842f859) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x10e1d1)) (.fork (leaf 0x1021c434831) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc51883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19631461883)) (.fork (leaf 0xd219c32849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3746d8cb)) (.fork (leaf 0x106a0b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16e2cc53897)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023f470881)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xea1b434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec39833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822e45b8b5)) (.fork (leaf 0xce19431823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc31833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x73066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21e434867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1422741081d)) (.fork (leaf 0x1622b4558a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1da1b435865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1922a444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea2d44a835)) (.fork (leaf 0xc21742a81d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023e47a8b9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1822e45b839)) (.fork (leaf 0xe619431823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19a31461845)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc48831) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1be17c2781f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436831) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8b9)) (.fork (leaf 0xe21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x133836))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219422825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7a0d40e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10e1f5)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc598a7)) (.fork (leaf 0xc217c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1de1bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce19c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1101ef)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2f45d89b)) (.fork (leaf 0xe61ac31823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea35469895)) (.fork (leaf 0xf61cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca35462845)) (.fork (leaf 0xf61bc35863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6a054)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0xf21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d81b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2644b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b435865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1101df)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xfa1742a81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f89d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1dc37867) (leaf 0x123816))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x114197) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f4568a5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61ac33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c63867)) (.fork (leaf 0x13625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43d85d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842e851) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5702e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62744d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021e43b839) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd219c32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xda19422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x128820))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c234466891)) (.fork (leaf 0x108a0f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x1c22844e891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b22644a889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1762cc5589b)) (.fork (leaf 0xda1a432825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10313d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc31833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043e841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619431843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3a473867)) (.fork (leaf 0x16224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0x1e61d439833) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x79072)) (.fork (leaf 0x1ca2b452825) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xea1941a825)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a23346588d)) (.fork (leaf 0x1da1b43584d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8d1)) (.fork (leaf 0x13623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc728e3)) (leaf 0x1722d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21e42c855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x19626c45883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc35867) (leaf 0x129822))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21d432835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b45588d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619431843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239c53867)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10317b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457891) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc53837)) (.fork (leaf 0xfe17c2781f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ca38c52865)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1e234466851)) (.fork (leaf 0x1021c436851) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x85)) (.fork (leaf 0x1c629451883) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d434865) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ea3544a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x104151) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1be2844f88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17e2ec578ab)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc217c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c48821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xe61ac31843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x104139) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61ec39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca33462845)) (.fork (leaf 0xf61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c456831) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e638c59873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e434839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1e23a472869)) (.fork (leaf 0x10f195) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10d1df)) (.fork (leaf 0x19224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ba36c668cb)) (leaf 0x1ea2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc59897)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x110a1f)) (.fork (leaf 0x14227c4e891) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345686d)) (.fork (leaf 0x10d197) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2b45288d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43d86d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c456891) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e859) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea39452865)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c428831) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a631461883)) (.fork (leaf 0xd219c32829) (leaf 0x12581a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021e43b859) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d436865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1541a815)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e2cc53837)) (.fork (leaf 0xbe15c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea394718a5)) (.fork (leaf 0x15a2744680d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e460881)) (.fork (leaf 0x1822844e891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xee19c2b847)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5589b)) (.fork (leaf 0xda1a432845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235462895)) (.fork (leaf 0xe618c29833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19231c61847)) (.fork (leaf 0xf61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x105145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc32835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x14227c1081f)) (.fork (leaf 0x1622b45588d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846f8d9)) (.fork (leaf 0x11e23445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1d239c728e3)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c23827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3945686d)) (.fork (leaf 0x16e27c4b817) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2c45688d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x10a17b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4568a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10aa13) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e23c4580f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021c434851) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x87)) (.fork (leaf 0x1c62ac51883) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b232463889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2dc59897)) (.fork (leaf 0xc217c2781f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e899) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x114a27)) (.fork (leaf 0x1b22644b889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe15c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1c61cc35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2644a893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61ec39853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xce19431843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x72064)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d239464869)) (.fork (leaf 0x16e2644b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1d439835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1181df)) (.fork (leaf 0x19226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc59837)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e639471863)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee19c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x117197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x1da2f45688d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xe619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61cc31853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214427849) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc53827) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1b43582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2844e895) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021f43d83d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842c851) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11318f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021e43a859) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba354668c5)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2444788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437869) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x20238460881)) (.fork (leaf 0x14227448821) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1722844c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2c45788f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61cc29833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61ac3182b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1622bc568ab)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61dc39853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c63897)) (.fork (leaf 0xea1cc2a835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7e0dc17827)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a23346584d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cd44b3820712d50e6e1b7836d04550e1e212892b13790e161a2834b04650df67e58fda85670acc70f4375856638721b1c2b31c350d861598e1886b70acc70b427b84f634e21abc27b1a6d0cce13d8d34865f09ec699431584f634c213ec27d1a550c3e13e8d28860f09f4693430384fa349217fc27d1a4509fe13f8d0e85fb09fc68642fb84fe342a17cc27f1a110b9e13f8d0685cb002c67f42e38522329a170c29119490b7e1488ca285bb0a4465042db833e3212145c28b18e90b661458c72851b0a346334295851a3192140cc57052a0a0462442d7852a311216acb270c5905ee590817a855b0ab446a8b3685a7106c09842d185d613b2167c7430f5d0b36599850b05960cda15ec8cb14c223da15dc2530cbe24dc32942b9826a2caa15bce351c6e0ad61668b328567384c0008e14856320e441d883d107e08fc48e892116910abe0e78b2c80672cac0988033026d0a4e049808c851f0c8c023832a85131e645de8796850f31f463f82838cd6028c59a427f9a060974682427d9a3e34840c9c74f165a064c3a88b3884f734b41348d2e84f31ad4597412199de33b46608b791985046666b811919b1002e0058ce919ae33640d0800b050a0a446748121192e329c65c800b0522067c674812119d6333c6688cc1198632d465282af192906866558b771959048666c8cd7191a2dc4647400b856204841488ca9050a326c1478c8b051631ec0d0827b04fa09fc141827900163f647eb8c0a8017002c60c427984f2309a141c287186109fe1418c3e84fb09fc627427b84f6317a0d0c28918d904861488285033e0a2c1468cbd197e32ac6568ca7192e32646468c8f190e31d46338121050209f46238c49188630dc0d08c348243315c6288c5302420a4a158c291050a067c6698cd51982330c14c8cb9194e3264157cc8518fa2da463f4299998633046558b7519590a5614a8c3304a230d214ac27d186d0a4e3768b2a852332741308c9e850b067c1478c88833f0a441498285050209f462c8c5b18a6311c6248c43186e067c61a4293851a31a2148c28b18ed0a3e147828d051231aa147c28b18f10a36630800318c50a2e637825318e10a2613d828518b909ee13f827b189909fe141827f18790a0e1438283185d0a1e14382891fae3f5460442898016305a143c27918490a1613d8281189509ee13f827b187509fe141827f18590a0e14182851faa3f4c603428580163052141c27918450a0613d827d187109ee13f827b185509fe13f82811fa63f4460242818016304a13fc279184109f613d8c2904fa09fc7e78fcd180109fe0058c0e84fb09e460e427b84f609f47e88fcf180509f60058c1084f7307c13ccb251835002e5908c0c801300245dd800a84ef00245dc800a84eb00245db800a84e700245da800a84e300245d5800a800f00245c7800a800b00145ac800684d300145ab800684c300145aa8006800700145a98006800300045a8800284bb00045a7800284a700045a6800284a300045a58002847f2c9c5918b4484672c945908b42845b2c8c5938b4084572c845928b3e84532c4c0054227961e002a112cb010015088e54e800a843b2a64005420d93fa002a103c8ed000d081647480068403239c00341fd916a000a0fac8af000507b6456800283d722a400141e59146002a0edc761000d07363aa800683971c9c00141c98e4a000a0e3c6a1000d071634f800683871a6400341c18d2a001a0dfc693000d06f632380028373191400341b78c82001a0dac63d000d06ce31c8006836318dc00341a98c6a001a0d3c605000506963008002834717fc00141a18bfa000a0cfc5fb0005067600385f70009066e00385f50009066600385f30009065e00385ef0009065600185ed0001062600185eb000105b600185e9000105ae00185e7000105a600185e50001059e00185e30001059600485e10015058e00485df001505862ec800882bf174c00441578b9e00220aac5b5001105262d98008825f16c4004412d8b560022095c5290011049e29380088247147c004411f885e002208ec42b0011046e2148008820f0b9c002410585ca0012081c2e300090406170800481ff0b7c00240fd85ba001207ac2db000903ce16c800481df0b5c00240eb85aa0012073c2950001038e148800081b30a3400040d785120022066c2870011032e142800881930a0c00440c785020022062c27d0011030e13d8008818309e400440bf834e001205ec1a5000902ee0d180048173068400240b7833e0012058c19d000902ae0cd8004811706640024089832e0012043c195000902160b480008107059c000408182ca000203fc0cd000901f6065800480f703240024077818e001203ac0c5000901ce061800480e30304002406f817e0012036c0bd000901ae05d800480d30224000406781060002032c07d0001018e03b800480c301d4002404b80e60012023c071000901160378004808701b4002403b80d6001201bc069000900ce033800480630194002402f80660002016c031000100ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x143427141d783ae2cb2316c26f111a223c5968b2b0a32016c15744eb831a223459644e389d62e7c271460787ee26f2292cb370552162423b449b931e262c5a4435d9652044c5ad810e867b2cdc154857908ed09be597833d04de2264596433d913a2caa172c6850df90b862928b3c85b72cb43a685e6853305e42f54291867a2cca142cb37087613dc23b427f89362ce213ec5190c5909ee1288606833f1d1441d882e827724dc499822c82332cac15c8b6f0275045e1f083dd168d036e745835d1d19002e338867304f609f41458d1d04fe0b8416d800b033e0a141488cff19da34046558299022e32b46558cef19da31f463f80db0d962ca208bcc85193204646568cab19de33b46468c8f022e1b7c5954119994e32546528cbb199e046467242db85b632d4172812119950b86172812105c2333c673800b1a0119ce3278d468ce335246ab42fd8c9e3512145c2fd0ce20b7c673828b05c23342338ccfd05be338466b8cd919f633bc5bd8cec85bf0a2c6668ccb05320a361408cb085170a0416d8cb685030b7c338867305160a3433782808ce70a1c64146718c8e324a337cb330ce219bc5958c530c523142338cb2d18a6017c628466f98a2017462940079c0a001c703466d9c860014722466b9ca20bdc72946559e161074786457d8afa2cdc7b78a871ee115f67b784f91ee112462488f9b0b023e62248cb3709223e6c2be8f988923124459e46519f7609dc7de42e39f8600247e242e185b632ec1718647050a325a16dc2e10ca20a1c16d46518c8e3252143cc7d050e2ca404f8c7e8c9f34ec59787711a79193604d8097166a273c594464b8e9a22344194649809e1002127cdb9049e36ea323cc8d016a323a21ccced19de1c7c38c823e83a71d344468438839f18343694089965a073c04481d28c8b0b1417982968c87184c3cd4641927a1974329463d966a18f45fb896c8c7f2cdc5198bf1146918f64b28b34839b2cb42f381cd0f5518ee76e8edf07ca269459a4639967a2adc5fb8abc8c6f01ac03782148c6b01fc03b821485a32cec28582d08afb15f4319c581166d159e2b38b3c885f2ccc1c2823300a210ba317c3cf01e60f52316c2cb092d18ae599841b0c4f015c19b46218ee22cba2c0cad10b022cf230fc70b047d1876195828f166e11fc23b8105017208ca30ac4f309f62d1a307c6d9165104561db8233007e0452305c4a9095608ca304c45508a608aa302cb33083a0d02301cb35119e272c49a8acd0bf50bde59d82f71665180659a896b17e225b22ffcb2b0dfe06fc37e45fd870a0c922fdc967166917e65178b36847308e411945f790f221f45948409013a042a2fac25910c117ce38d871d169117c65318a5f14ba298411f87150e2e2d222f7cf5314ca3d522f6c9a1134e08fa2f5c21516ca086227cc4f9167517a617b84e88bcf1e9c59645e596720b0c25485e389422e0424d450986ce142202ec05d1665178659a84b907262cdc568857f1579123e2cf848e874b0e9427245df8cba1b4a2eec7cf0f962d222ecc7cd0fa62d222ebcb2d166614b428984a7066e073c07785d5811208ca21ac94d0869174e597876d10c114ae2958879165d173e59786b310f21da444c88628b9b23e411645cb929623e44dc45c98d5a25344dc44919f323e6c2488ad5166916de28585b68b8f2cbc44788648b8b142c27445c390f221822e0c33b166516fe6b98d868b7b36e411e8dba8b6f0b2c1a145b5918225b209cc139165516ce597876910d116c64b78b348b5f2cec223850d0ae1119e57484668b5b195422d45ab965a07645c084008b53146419e45938e621caa2bac5751675160e3cf87a10f2915d62718baf09cd15c62718b3a8adf2ce457883ff14a515967c182731f090f9676e83e51dbd156e09d8b2a8aa30d9c2b2413596562db409a40b5816a1a1c59545499d5e3b122a3cf1704e23c62294cfa50a5114f65d285688a6f2cbc35988648a5b2ccc289833a8a572cbc353876908ad12362468fae8a5312347d644b989722cd2293ca5f14ba2d2220ec41d166514962b58b8b0ac1148e52a8b388a432ce45288bff14a9147e35186528a1315e42b245018e6e08fa27fcb330a260cf226bc57f03ee159a267c57f0acd11ae57d846a898b1acc4de44b987262e541ca44b38ed222243da87ae894f2cb42898400893b1ed43dc8b4889333d4c2568f5489233e642c58f9a891f07dc2b6448d9f5209d47d544838a162ce2237c3ff156d11ae3a6882a88c72524231446795de2d22231c947045907660ec8b2c88c31e9c5ef87a888bf1e4c5ef879088bb2ca443c8428840f081c59a445b929a1ab43294459893a2e6c24f4457912a218a21ccaf3105510d64a5822c885f2ccc19f8b9906750cfe19f8b32885b09d42db417982f21cf459b442b8aca2cf2214cb2913aa1acc3694427886613a2176c2ed05d208aa212cb3708ee11fc05c84a90465107e59681910a1a0aba1dec2f10779103e57a882a88070f8c1ef82328803074c59643ff9422284c11643fb8dae2ca21fcc9e713d62d221e1c98d07850fde4e689c516910f1659c8aeb11ba29ac5284207840e25ac1e1c991047d0efe36d8b28877b0bbc11543bb965a1ec45ed87aa8767111c59c843b08ae2cdc57083b2876f04fc0a08232876723345308a3087630dcc1b8822a874b11045078b36840f) (ReplayFast.packedGroup 6 0xccc738466d8cda39ca159cde105651e366f182b28f1336dc6e547879b6a372a3c2cdb71b991e066c78da08017002c6bf477f99ba0bfa140c77f050232ca3bfccaf19910b8e7d982e286af3ec4171430f9f663eda17ecfb11f6d06860d08d6885af06846b3400b8342002c6b5428b85ae35420d0c77f05fa0d5c18781a10516346a3bfc2d71aa91df616b8d5285c73ed4171448d9f4e1232248cf9709211de67ca84908d6b3e4c35a47719f221ad22b2cf6d0ac919567b585648c373d9c30d43759eca0dd21b1cf0906c50d8678383608a8f3c142a386551e21151e2a38f1c8ecb3a943b1ce8f0ec339e434bc2b71cc50cce71883328cdb38cc199432f9c5e0cba183ce2b060d19ae7138302856f001c335866d1c4a0adc71c466d8cda391a335c66b1ca90ace6fa82b285f337cc17c42dd9bde0b721adcdeb05b1001e3af835b000e37a434b8dfa800f001c704475f9ba61d766de875b9b4e1a4e6c9866f9b0a19466b8864f9aba0c561738d4a85ff33cc14a42e78c8e193c18a82ff1a2a33c4173464f8c9e34fa323ccdb0afb32bc662428798860a1a1becc41050d0b8e1be82e30ca23f02171c2e31f910df61be857d0ca23efa2bec2e31f8d15962b28f810afa3dda2b2c5651f15186e30d8f7f0afa3dd230dc5651f110dd61ba8f7d0afa3dca1bac5651f0d0d8e1b186551e290d8e2a38f2086c30d8432a8f1286c3151c78f433386660d8415b8e4086c319b472743338cd63972197c32f06660adc71f43338cda3932197c66b1cb50c1e183832f056e38f2197c66d1c950c1e3358e5886070c0c18382b71c750c1e3368e48860719ac72b42b385660c0c34b8e028607001c70842f986ea0be434b8e0085f3001c70742dd86c60b7434b8dfe85bb001c70642d986c20b6434b8dfc85b3001c70542d785ae0ccc0d08d19060d0b5e3278d42852b0a54197830305f2345a14ac64f1a810a1e16e8647050e0b6414a82d70cdd113630d8041165111062268b390882282459b46619ef214547bd418b9e023bfc0c58eff08163c020c5c9d1166905be12e81ab031605ba329cedd1dbe18ec349409184a61984329408d84a602440464687965e225434646459672166c343464380021912320c7b70c8502b612980d1015a02322f9c2530c8114262848b3c8b2709742c945f194ba297c2f985f0852f000414f8437052d1d66129809306d202322efcb290d56177a28fc2530a3d116e129845a8eaf0bac59942bd800a0af2271c4e316751d561ea8b9b07ad0aee36282ba8ea701b403e83d28ea30f645b783d28dab2ca436a8bc5077d04d609a8138896712cc59640cf84c2033a3a7c7ab16591cfe3d88b2c8ad315a459e45618ac22cf22b5c56b1679125e24b8b388e7b1ebc596438f871e2cd239cc00111711cd65188b368e67294459c472d94b22ce2395ca5316711ca613a8b068e4f001447b4725949e2ce22e8ca57167109de13b85d0821f043c59446d38da62ca2391c6d516511c864328b2e8e3f2184597471d92da2cd238dc96916691c6600082968e2f25ac59a447788ee2cda218c25d02dd0e361c68b3487230e4459a439387262cd21cbc397166909c61388430872b0e5459a471584d21d92386c253011904260848b288227044c594410b82162ca2086c10d165104460888b288e17094401a41d583aa2cb223fc47f166d11d623a8b3688f711ec59b447988f22cda23ec47d166d12862508b38893f127c59c41d183a22cb203cc00300f113962728b3a89d313a459d44e789ce2cea383c25d0e550ce619c8b3289db13b459d470594662cda381ca35166d1c0651b8b368dff09dc586434186822cca19bc33716651bf655e8b3c8013002458a46f9956e2cf237bc867165d1bc65168b368ddf2aec59e46ed95722cf2099c133165504c60988b2a8ac7158c59e46e98e022caa372c2530ca51a9637e8b2a8bb71c0c59544b590d22cba257c863165d0bee42f8b2e85bf00242ed428d895e12d45a341a185f6068467b8cf919de33b409082df034233dc0908ced19de33e43878cd919ba331c1468cab04f232b216fcb29028e2cac66b8cdd198e0a3465586c31959068635282df19b2335c0d082df19ae1ba435286e5051a332465782dd0c8e0a1c16c82950cde0b5c6208b5d18851ba616f8cd70d4a2ca46618cc70dca0a320d0ccc1198e068414646e59956035465646e39bce21f46f246df965e21845f188648ba72cbc43c85d28db70f5420183e107ba078c0f38b468db30bcc17a822a8c732cf457986388daf2ce42d28b39032209f2368cb2910ea19a41fd46cf965a06ac0c582ae8d9b26dc5f989bc8d132cec34484e88d9735b43dd8d6e887f10fc1154137826e2caa167cb2d0f660b3a0e6cb2d077607343db823e8d7b26744d18b4886772ccc19b833b057e1ae603082328cdf19bc62a42df85be3382248c4911f3d1ad62488f9c8d4b0b7c6714287850e3202323c64719210d36745834d1d191a8e6dc88411b751a8676e89931dbd108613784210df604ca34fc9ed16551a764ea85cb137223ec116469b864603f4192469985ee26e234bcdf904de37da34acdc71b722e346dd4693933e2d22348cb2902162dcc084468f912a217a346c6c110bd1a2e43988608d130bdc4db45158a2a2cca343c2cb094119e61958b5b064d19d60418081055d19ce154838e8ce3))) (q (q (ReplayFast.packedGroup 6 0x1de230dc37d0c351f4e48687d28f9f24343e7436183160d821b1c18b1dfa0d8a4b6c90d1e5125ae4868f2a8d5f1aac357822c92d3063c21846bb8d7625344db468f8d1e2cba4aecb370466182c152847892772cd4116893b118217ea320c6410c261edc4ae4967871609c45a3493d8e362fbc38b493b927624f411649658a1a063415749638f3625765eb879492b707445c281d892b32cec28981ad0ae123b64e788ec92af36e41268dba92ab0fa41f88b4692a72cd404e85890719254659e8af50df1253e579874d10652526677870f19d922e659a8eb507ca22e242fcb2f0b8e223c5f0885e928f1fcc11688c71471243e3f9890f045925167ad8f5d0bde3d0c7a3492f9ea610347aa492d850e198418a85bf0c621b2c6ad4929939e1ac44dc438b868e0d245a34283855a0e2c14185fa924f027404f85fa924b23ec4e589b892472ca40868b65022124865998e9906992476486818b1e622cdc73b8b331cd639fc74d8ead1d823b547748ef706c23cac79c891d1e6a3ca42a38ef51dca3b4475e8eab123f3a541a6491d86fa3d3446987db0ef2186c48dc48d0ee214a44854281911e0a0225eca65097a2ce2489c879013a2ca2488c2b50c09243e59b8acd118e17e2005c6611a922424005490d96763c8c2208f248cc334440bc8d1286fb198459d4287850e11341be490b9f720b8a484c28b034123f628584ee91ef1afc312884491eb2ce4165837b8a16125a1bbc37b06ee042a026c04d00721c2a13ec27d1671103653c8a77047d1016202840d168d16a659982cb0b5123ce20e89ed07b123c616183df0ea1051e677814719d9081610285d081ef1aec35f822c81db03dc076838e91df1cbc3c948ed8cd217ea475cbc50b61147e33f851e89f313e459b48e98542239e163871891cb102c4f18b3488c3118459648e38c161162102c2050e4920fe7558ec31daa20fa1a9c3530465236e2788b4691ab1ecc11f48d39eb63d7424c8f411e8d22f645e873891a335b40f48d6e919736e44238dba918b35dc6bc88bf8d96356c18148bb9af2352418148b99d7a0a567688ee4850319fc41541218502048414a42d79ab60b5c6be8d631a920a2a45bce691cfd1f266b687c91add010e0878043021512e659a809907c612e21facedd07ea3b7a3a1cb2d0e8617440ed873c916b2ce413f8b99093d22ce79a8f4683632cb416d874d036122c66c88d98915f0ad41ec48ad82822caa425cdb9109636ea2f6cedd0bda3b7a451c0a7019d06c60d8873c907f1f2c3f787cd1dee1f3c1b088a2907320e441f415d99de33b40ac815d046522ae383822c907f20fc5a448a99daa3ba20dcc1b903661cfa453ce210556388a452c123168d06d63c981b50f31228e3ea8f2b1132228679c889d9e963d6a44cc6550c3612343b882fd0a520d5a449c83d047d22263b3876b0459220e6cc8dac90ff1f443c8443f887e2cea436c65b0dc921a659587090cf61ba2433cb290cd22204369486582562d1a431c5130ae1218628284f109d921763a6868515f620aa319c87910b116362c6863285570ab41558b3490b727244ec852690b31da443545818af2160242bcb3d0b3e0b823bac2fb17c21c823b9c7750ee608b2428cb290be2206c30986d4909f16bc596484d8ede1db411648458c2209ea420c18d086120d61928b930651209e543828e904b1db42c9481f940a281c116481d91861ce225ac8730c4212d2025c045009604420eec1dd03c6100a40dca611033298c11f48178c42170a40ac4410866111c59b8acf0dd90286050880f85062ca2406c26f0e4116062c086ec887f13945c284ec887b10f421f480b95e62ce2340c0b50d020f4a404c29d0e312016164871890072cf42bf81fb0acd200659a857f012a0e3a26bc4d716791fee150871888a31144227822a8bc702741c7458b8bc62ce22c0c5810b162cda1d2ca03074a13dc59b47f7807a06b438547f5813a2cd23f9ca0b141a08b23f8c9d108162cd23f7cee91dd60f947688eb31d791fb659a89cb0bf51fae597876910e61bda3f4cb2f0eea1b1c17d47e7849a08423f2c4f7167610cc16847e39652044c5b3810c8fc313dc17584e88fbf2ce42d2818f092d0b6616c8ed28fbb3ae4769477f9d723b323b2ce911d4d1d8e0038e7a8ec3399473d466b9cca3a021adc35b0cd51d7e6df8dd48ebb36fc6ed475b8c8e36a234bcd951b511a4e6ca8dae8c6318c46c3468b9a9a3592173c2e71abd0c0e6a68d5e85b30b643b28eba85b30adc3b18ea8856f0adc3b08e92856f001c34b8e7c800f0adc16c8303000e38a215bc2b71ccd0b6633782d90ebe37b2337c6510eba375a328c64f0eb63702327c6470d2636aa323c6470cde365a323c6310ca23622318c3150c9e35d218ac2e7062a3582149c25300260e6c14942e785fe0b9c6a745ad965e06bc3454035801e0034128805705da00d22bec41d13e1159612986770b591476450863083e314740f8417d8a3a05f2140c2810efd0a561408cdd052a191c67a42ff85020bfc2be8cde8923159424847798aca1de232ac6550ef11f6e7a88f608fb33d3c7b047d79ea23d7a3eacf4f1ebd1f4e7968f3e8f9f3cb479e47cd9df60d8a3e5cedb1ddd1f1676c8eee8f833b6c77647b19db23bb23d7ceaf1d8d1eb67588ec68f573ac476247a99d0e3a723d3ce891d391e867448e9e8f1f) (ReplayFast.packedGroup 6 0x2ce42858b3282472cbc36286c7166a24d40918a3315a6283c59c83ff15e62b02091cb2f0d662ca406286c116561b2411983b7007e0d74088811d0fe2048c1f981650a0a2cca0b2c255168d048e59786b3165200fc363825d0d8a08b43608b2b166a24d4452816515a616c40f582ab08fe11dc193812f024602040318b4706422942544c2b514a52a1659b871d055605d423b45b5966a272c2da4a7d932e04e253cc0b50166074a529c41b14a528de5998513083626a451b8b2c94ef00ec08c4a7582ea084a535c431090a11f2533c003047d296e59c8183086202e413f4a55883a230447c893507fe1ce45998981056a294e4d48a37879e02d40e94a0f8a1a28dc596416584aa0592452cb35118e2b342d84165966e05d410a847d02aa2292062c0ff020619e2022cb2f0b7216ec02280c502ca1acc36486c116562ccc2828513165a2ca41f0899714b60d720b2c0c509b6011459785b90b7614d42a9855902ca283c50b8b2d0a262cca507ca0f165e0204109821510fa031c5298b2d0dbd283e507877504de22344478b2d1656078c52a4a0f9666141408b416584ba299c2018a17165a05fc2188173166e283c567816494cf28cc2014a5d966e0aa430e4a5b965e21f43b48a3c94b3237c39c4321965e1acc5948a5912120c8412a8a37042d296659786b30d92010c43e876914790c8645686c10d92031c061832100620ae252bcb2d0a262cca52ac04f12b5294e283811694a32cb4027826503b1293e5678ac0941f2cbc4398a0882cb28dc596850d16722bcc50740c5818a011429a85530ab205941758b32949321cc0ba815a947f1acc36488ad1445288646f8a20947b2cbc44686f69473016c5954a37965e22343f54a35965a07545af81d6946705c4218808b042928c659786c10b8d28be3598a2d93aa26e2514c05b0bad289e0ba8476944b23e440e4a23965200fc20481109443238424b4a1f8812269250ec62109d128661ac8b46942f2cbc43986de82cb2cbc27481ab01062cb43bb888d0fd61bdc43e821282b7096410940c5808a2cbc2dc85bb0a6a154c2a1855909a613340ad843107c2287c0b28a170eea1acc36486c116522cac4cb8a190162031420180370231286650c80c10186099450e821694332cbc0eb81190ed21bdc43e817114321f8a50fc3dd07c2185250ec9b5165928660188402942f28540ee888d16592856137888d03ad283e5018ac093f72cbc137877482b702045078b2f10e6202c20184f709e62cdc0ad89fb13c9283e10a8213018e13cc08b4a09965e10d43b7871e94031da422b49ff91be238425049fd807e08ca4fdc6b3165127965678b2f101621cc12e87750dbe1c7c4f18b2d0ede280c05084351581012e35986c9009526d64f28b2e90172cbc0bf89e516590c8635986c9115a044a050c18d1015011619084cd09a60dfc1c18b2f0aa615644898045165e028404e845c808b027459486b3136a217c59584030cc22cb402789d700c601144bc49e3965a09bc59c84eb12ca075c24b803701e608ca324c267055d056e08b815b13c619242e38b2a93c72cbc36486c113c5192659787750dbe09bc59681e30c91278e595811713c62cbc0278b2d111a1faa4f1c11904de09944f149f996660a441a0860516c21b343608b2a86432cbc1908913165e028404e8b290c3210a222ecb290c3211724fac88d0fd127ce50189f195e22b02456c6b30d8222b459449e5911a1faa4e1c03703ad0c862a985591386279427084d906fe0e0c2a9855913e22cbc1908045006221e44eb4321965e0c84031803b1226275a4f8c9b50805279604e8b2893c71fac59649df81e6041c23f8a030941276e059813293af14dc330826f0801270e1bf838306560a3c0818233136a027459449b5965e1acc59788790e3e1b7c3108b2d02e205fc21846c38d8e10d2019c9ad006618bc11940d581aa1b0c595446395e2118c56049b195e61be24d6cb2b027e02a409b49ab821601cc08649a9883602cc1e7461f8e12187a4d2c2a909ee0c8a4d1c213016e085a4cec2a30655266e0c9874d04fd265e0a18145168d26360b881830861261e1b282c91011261608382328a4b2a1c27382ea80bf017c59944a9966e13dc2924475966e12a4152847488df2cf4579846e90072cf44c28455100618224c2cb3d0afe15a42b581f90735200e1cd880292f7048417f814719ad25e61908b9f065125de59a89770719254e59a809d12a616244bbcba3071d243659a83670afe0e3a484c7f1083a2702475cef70faa0d8432a896b091a3ce44858f4b0a523d6c30d877088af1b0422b40c981920304200489984d208fa41fcb3511d61c6a330cb2f0d661b7a1bec6611211062e1be818b121a3a6c7568e95107d0b5e33082d68f9b0df444c477d83161f321bac37d06e9151e0c5854686b719843be4287914e0d6a003c661114e0a1c0038e80860f229c18346518cc20a1c3288dda865f229c197478f914e1e3a145c6610515068633081a08ec70a1c33088a70ec51d6e33082870eb5193e33082870c9d0ade1438661114e0adc75342e7850e1984173466f8cc20a1c337496f850e19843288dd48c6319841438630862b1984143831485ff198414382fe8243198414381208c8f198414386471b5d1e06005878085b31984453828705b119561be865489230df4248477986fa)) (q (ReplayFast.packedGroup 6 0x2cdc50180830eea05c444685038a062ce22facb2f0eea17d40d5888d165917d659a8935165e10c40c08b3917f62cdc27b8b3508ee11f407f82ad015629c45378233000608fc4d3871b107e199c04f86591652084c42685f48b8b21d433486d282cb05941758b3282cb00cc0228b35126a2cbc29a85530ab20594040808503022ce430189cd138a1dd42e2888d1659180e0228b35126a00cc5978b33137a10740b280850eea09bc3018b2f006622343ba4603965a144c42f8b2b00b6175c29680630801027e04f880e89671b7c25945fd93ea2cba2e2c08101422b044438891159a2b1459b8b4909ee29a423e45b5942e0ea4259c0a116591216040808b101617aa0b2c033165e154c2ac8165086206ac596888d0ee905960b28045166a24d40ba8b37159a078a234c873109a1c7a232c60513790ea65698ac082cb154c2a1811d91ea2cca060c033008a2cd429a85530a8615642ab80c1023a2ccc0b2808511ea01140608b35159a05ac0c487f3126a078a1d0cb2f111a1dd20fac73517ae1c020b2cb3305ee2cd456688c702d606243f9893502ca2ce40f1caf3158105ce00183ef0465059628587e109d22a1c2fc81790301047656688c702d606243f9893504ba2cbc4db89b90e7210743f889cf13962ca408e841d165e06ac04284e109b62cb45108a17056a125c1e780b5166618140e981e30709047608e808102f205940bc89cb0fe2231c0b5818904ba237c59982eb02e60bac15a8acd0fe6243c39a8a8714f6290451d8a5f09d2144c59684b314a60fdc4f78b2a82cb059423488b51665059659c816b0312243c5438b3305d6171208ec16b03121fcc218811d09a2133427b8a870bf2279414c808b056a07d4599411d88622cbc1d088df056a2ccc1e782eb016a03140b2811c87432ce4275877482e711c42398173070a0caa0fac385068106062188b2f09d61dd20b2c17f0302074c59640c18066011459a89350a6a154c59b83a9018228440fe8b3913721fc44e789cb165213dc0ba847d0c1612ac01f804b1665030659b8045166a24d429a855301820bdc47c81f5166613dc0ba828508fa03fc0b280ab0326021411987e100061454242852316721c945378a71154208fc4d3883f0b620e8459440c1966e00cc0228b35126a14d42a98559136e26e439c87f1139e272c59484f701822cdc27b8081050a11f407f80ab046600fc0258b3281832ccc17580c50c3a16d459982eb08ca10c40d584db165a285c2f582b5017e03022dac47d02e60472281cb2d0a1a278a1d4cb3702ea0cd21d0c7f1007e012a0b2c033008a2cd449a8b2f0a6a154c2ac84310356136c596876902ca285c597876909ee2ccc06285eb017e0e14119803f00961fc44de841d0b820144595868e82cb2ca443c888d095d055650b8b2c823b27f402540c1870a1812025c2eb0bf900ce0228b35126a2cbc2a986c70d8a030401983ff1666012c0428af315822b3459b87e0809714d40228b35126a2cbc36386c500660ffc2ac85530d921b04359804b16662cac2dc85bb023a2b345798ac0823b2ca459b81750bd610c4269847d020e02fc11983b700a202fc083823302aa2ca401f8385124601e408e8164866b0ab414241e382e208dc2f54165819a2192025c93515a62bcc560403381822cbc02285b90b7614d42a985430ab2155c59c803309a616d4275818d00962cb43f5404b931a2cbc363825d0d8a08b43608b2b0d662ca43648b35126a0204275818d0bd62cb40aa88a5013e13dc59b88c7159a1c6c279899707de0c84119403396722cbc363825d0d8a08b43608b2b0d662ca43648b35126a00cc4638acd0b6a02040c184eb031a012c5978b3909d606343f58b2c80972cb4281810704660edc190809f0c0500ce59c8b2f0d821acc59486c90066027c1d0804b09d606343f58b2c80972cbc35986c90d820e8459b8b391656127c097860b094a0594041804b165e22343f5404b965a28d402581e307510596597843103562cb444687ea80672cdc59c8b2f0d822cac3598b290d922cd449a817508fa11dc083812f0c161294156833509560edc042849706422b4c2f5803302ca18f219ac12f020e2cbc363825d0d8a08b43608b2b0d662ca4364843112d2064c0c184eb090e0edc27482f700062ca459a893506422b4c5518aa10bd60cd439c48a5965e180e0ad87690ded16d647a8b328a07191459943a9823a2d1a1d0cb3716722cac594817508fa084c083812f0c1612ac2528255076e2d1c08e8923007d030e0c684968067264c1f583a907422d1c0618032866b20ac41980b50382211c122823f168e235c08d83ce86432ca42fd81658fe2048e01f892281832cbc3598b29008a16e42dd85350aa6150c2ac855709b613642668123013e0594363825d0d8a08b43608b2b0d662ca43648b35126a180c3f988c7159a03142fd871b0fe226bc4c98739056a0fcc1f58a3716562ca459c8a5b0a0608cc1db8b47007e043419280c114ed059659b81650d662ca404f86c704ba1b1411686c116562cd449a83ff06422cd43608b2b13260fcc3598b290d920cd42898b32866b2cb42da83a907422ccc282833514f916d65298b32864316d454287f1135e187415687391666144c59688df1511059659c817514d5048e0918b35126a2cbc363825d0d8a08b447c89cb13821b045958a5714aa) (ReplayFast.packedGroup 6 0x28e0228b2904ba07d421a80330a6a154c2a185590aae18fc0228b2903ea00cc59785350aa6150c2ac855707422cbc59488790bc21dd438f8175166e2b345648ac302f21c1453d878301460e4c04f86d3077e27240f28891169117860ba8164874321e41d081ab0c422cb444684ae87432cbc43c8a31165610c40c084b3167210c40c9825d086a1cac15a875111be08b436f8b2d02fe1a0c37285f3013e17843f889bd0d320e8231fc5b51016273c4de86f304ba10d459489cf0d322cbc43c871f0dce1c8c0bc81750f0618fa405cb2f04ba10d4594839707221fc404f89bd0d3221e41fd86e68e6b2cbc594887904ba10d41558b3302ea2cdc40582ab013e1cd41c8480b85d6202c59489cf137a1b9c1fd480b872e1fc44de83fb0dcd1cd632e88c704591b9e20e8b330a6e1b7c13786e710151bce59784310de621e425946f38862064c12e8435165e21e40c08a3116721cac59582b50ea2237c11686830dca17cc04f83908b6b01145948b2f0aa606ac26984e109b62cb450e8879111a12ba281c3d5172e0f4a1d0cb33083a064c59785370dbe09bc2758b2d0c7a1cac289823301fa2442022c503008a0e84155817502c90e8628181f504ba10d459785530ab20e840d58b2d111a1dd21d0c18103c62ce213fc2f70c790116022850304ba07d421a80330a6a154c2a185590aae09fc04080830a0609740fa8435165e2b0439a877484ff09fc1d085b50302078c59c45b5810a134c27088af16b60c9c1c28b3284ff2cbc12e843502aa16d436689cb13720bdc56087750de609fc269862108ee1c7c467882684ff2ccc57a865904fd209e493815a84ff0f6415f823282ab2cd41cb8b6707210116281825d03ea10d401985350aa6150c2ac8557083a1b344db89bd05ee1fc40aa88650742011445780850302078c59c4045810209740bc8175008a1c0c59b8165104e07ac4af8233045a1b940778105158202d41e98af104fd22be21884d309b60cac147823301de078c24b45b58b6a285c242c43103562cb21d0cb2f0a6a154c2a18559090a2b04379887302e21c7c310843082ab09740fa84350a0614d42a985430ab20e8456086f303c605521d0c25d03ea10d436682ab137a1fc4281816509ee0a941d0823282ab2ce40b88183086206ac0aa46f382e217ac579808b017e127c26d8430874300fc1d0450384ba07d421a8033165e14d42a985430ab2155c550890f15a62b3459b81750bd61bcc457841d0d9a26dc4de82f70fe213dc152877508fa09bc05f8233007e0c94281803b00c6021426d888d03a122be597890f0eea22bc5668b3702ea097421a81ab086206040c98b390ba2217c39582b516661454595840b07b2016c1168683066e1b944b08698915f223459646f38a6a155c019890f159a2cdc0ba82848817237c45741f5806614d42ab897903ea2a8455285350aa615645698acd166e05d427b8285054a102c5978925166e05d427b847d0bd602fc119803f0eea140c0d5888d1659102e594880f125210c417b81930de6102a4bcc90f165205ac0b385c2921f2cd4204809d0725170e597884d0b85140e218818103261cac2e88b33056a1454175838500961fc423241f582d6059c0198b2f0ab2155c29a8553109a1c7c0fa89350a0624d45608b2f0eea020c04087348a07140c0d585fd1659219659a8409072d11a60b5816708d22cba39acaf3167218b459941f590f22ca459a891303e91bce59784eb031a1fa4596450388622b0405085fd1659102e27485150ba10ab602d852c81472cd42058b910da6028c1c841f588120e641c982ad055205960fa8b36823b0ad416580c596721cb45ed872a818302cc1ea404582ea05e459b87350e060ab45438678806703040198045166a24d412e8b2f0de600cc0228b35126a2cbc06286cd139610744dc82f70eea047432c81ab111a2cb208ecb2f0eea09bc599885f111a2cac59681ab1451031608e8033008a2cd449a8b2f0a6a154c2ac8775018a05943f889b9137a0bdc20e850316662cbc3ba834b165e217c4468b2b165a013c29645038466121421881ab111a2cb20b2c0c5006615642a98535008a04740b28b3510ca0ab42818b2f00661dd40d5888d1659140e59a8431090a08cc01f81811672140c27b804b1665219659780330ab2154c29a8045023a1dd459a8935050a21940d5888d1659219656681811672280c0f146f39652273c4dc89bd0d32203c432841d16662cbc3ba887904de1bcc36f880a90cb17cc11681a710f21c7a407cb2f03562cb443c86de90172cac347cb2d0ccf18f4514465984de1074597888d0c7b2ccc59680530a26170403184a68c07014409a4503966e2b3450181f48743012c59940c58a86154c29a8045023a2cd449a80ff01e6041c1428acd018a13342508a0303c5031608380f301fe031426c89df03c6128208ec1650066011459a85530a8605d408e87f1139e272c59a8b37159a020449a865902e22cd459b8acd1652180c59787750102020c119863d055a07d4501888d0a05047659b8179166a2b340408083126a26e417b8b33023a280c3818a8709d2144c1d08b2c8cb303cc083827f1406078a31ec28f007e13644bc80631429180e5978775166e05e40418a870e06280c0b8888d0a0517d61c2832682cb01140b28b2f006603042ac85430aa614d455185f502ea)))) (q (q (ReplayFast.packedGroup 6 0x23e43608b2b0aae150c2a985350066028c3618559138207d45058b3702ea2cbc362825d0d8e08b45058b37057600da0fac41d0e722ccc0fa81e50816064c040808512fa25fc59c896909d620aa231c9cb0fea04021e9c2a304650e86566890e806f011401985350aa6150c2ac8557006d09fe5c883928303199411f4037806e2cdc0ba8037165e2ca4359880f086221e436f8721165a09bc0bf81808347144c3f04181966e0a1415482a5166a08cc49a89cf04fd00de5978b290d66203c01b825d034610c40c08879096628245604181965e2a941d08b2f0d66203c0c0877508c62ce21d0c879165e1acc59989b905ee131420e880f0dbe1c84596826f04fe175c02d85c71655068e5978b290d66203c04088790dbe1c8413781a3154a2b34564817107a60e8459c846304fd0f4e1378b2d16521acc1198091034e0f4c26289b9083a08a417b8b330be2175c02d83fb1656027c47980eb0721068e5948037034611d45978b290d6621e4390826f0dbe0204407825d07422ce450481e288eb05c41194463910e224442d427f8d6613144dc841d04fd0f4e59a87f1072e0a8a1d0cb2d0a1a270c4b243359672143424b41a3965e1acc43c87210dbe2cb438f808104ba001404881a714c6068c15f8b3283470cd40d1843508c62b041ec8751044e107459583a113790cd635981e312820f643a8833507a50e86445885a866b02d420e8b2b0c3e176a0d3cb390a1a127a048c4bb14ca2ce201bcb2f16521acc0d3880f010221e40ba86df0e422cdc596826f14062ce42868965093e075c25d80b9006d011659785350aa6150c2ac804501222ca4359880f034e020443c86df0e422cb41378175166e280c59c850d12ca127c24b81d7017203d401bc0370465069e5948ab11546097419a8b37165e1acc14282ab05522cd447689cf050626e42fd821303fa197443e822d034e1c7a19acb2f0d66203c501818116710c8636386c504590c0659a82a702a90aee5558ab1154600cc59785350aa6150c2ac855705762cbc18080c50642027c59788730d8a197c3668a170eea1c7c59a815507262cb431082a70fe210c44dc817f05ee1964119432187fe2ce44da81bd16590c0618086c50dca1b3405a841d0d060f52180c0c507fe2ce40de89b516590aee15d8301165e1b1436686df083a292404e809f166a24f437280b512e20f52180c32101460c0444688a48643097459786df1492027404f8b351396249449d42bb84ba2cbc59681bd1672284415d822d109a1b1c38f89250fea2922180c09d013e1fb215dcb2d035610c40c9816f165e1b1414086cd0eea2cac20e826f057602d4372809f020226e417b8b330cb228a215dc41d16562ccc02d81ed82622dcc09941bd83562102080c7f113960e4a062cb2f0d8e11a2048c0450aa6150c04880c5020206f2048c04515622a8c59785350aa6156404886c703da02442fe41ed965a06ac218818102fe2ce45018b37050a0a9427b82a9055608cc59a803f124a1dbc234871f02b6249c3f8804b166506f6597888d0ee9040659786c70d8a1fcc0ba8b36818b2cbc06286c70d8a1fcc0ba8b36818b03145018175166d0316596808101062cbc59c850d093e125c05c80f504661dd413789c30ce90246022825d165e14d42a985430ab202440d5808509a6136c5968777018a1b144468774818b1a1c5958ab115462cbc11683ff0fe607b459c849f166e0cf423a84ab076e031459b860b165e223459786c90d661fac37b815b013e0c82062c88d0ee902460228033165e14d42a985430ab2155c2188091020210c40c98ab115462cbc36281810eae2ce45018b37050a13dc15482ab09d22cd428a85211666144c59686df018a06f44ba871a82030ffc3f98b39166e0a140c1818109ee257435986c9115a040426d8a6a820300fc274830112450246218819315562ac459781010d8a060459c8a03166e0a141548b35012214543f08b32812314840f282b516561a0415d809102b628c2080c43103260ffc3f98b39166e25a427584f7105611f405a848707a5031636282bb0122056a022c03304ba2cbc29a85530a8615642ab80450d861acc36086c70d8a2ca459580a3166616d42ab854300662cbc12e80450d861b0459586c70d8a154c29a80a30d662ca40628335121d031659780450d8e0974362822d0aae150c2a985350066028c36185590d662ca43608b2b16660e84080873905ee03142ab85590aa614d40198b2b0b7216ec5998af51582243c1d48acd0bd62cdc15284f708fa02fc0a4860b094a0e141db842f00a200fc03c84170905031659c856f15e2064c06284848b6b1d4428181e5059602d40598b3903a62bcc596890f0e5606ac19a81930861120e0668b46820307d446f88d711c2064c04080851672296c57a89690a1613ac4ff840f020219f44198233000608fc41d88470bd50e862ab85430a6a2cbc019825d008a1b0c3608b2b0d8e1b142a980a30d662ca40aa833507420a1456683bf95ea2b021d0cb330ea20b2c59c81e3159a0a1219ac25d045a2ccc041808103ea1ce417b83350a2a142c59c8af30e590cd627487e1166e05e45668a87128d07d60f28a2111be120a0f2c2b50ea1028e363825d0d8a08b43598b29055605544638b3702ea0cd2022c0330a6a154c2a185590aae07d40228b2901460aac2da87350de5) (q (ReplayFast.packedGroup 6 0x1c7a0becb2f012e2294594417b965e008400c8239042e1c7c04b88791651055e0648b2b165e223c17d40cb80ee21c2064cb2f17c2219459580a916560324125824316662cec2dc85bb0a9e2cbc3b48b2d00b62cec28982eb143a032c20b861481972cec17585c107150326597876901962cac5968b3300b6032420e874081932cbc3b48b2d1676144c06585b90b7618843f685310aaa153c4de86890c9a13cc10b80cf01922552084ca731ea903e66b685d91add032e0658b2b165e223c3ba40cb96761fb42a785550a6214fc2ab8f8f02ae01a42dc80cb137a008400f83b71652273c1b38b3481972cbc03980f900f62f84010801f019604241db8b29139e0d9c59a410996562192065c41d0dc6373c6c88d81165e1da416b8d8d1b3a32b442082ff0e6a362c6cc8db30ade377417c89570f021e24159832f0cda352403e8edd00da2cb47b18b3b1e5e2cdc0bc87ed1d463bc44dc82f7166639dc2898a1d019604fc5958cd713da24b476483d10d260d9c1658dc31d662ce46ec85ef05ba0c1c7378e830f4224842a48ead0f623b043be87cf1141032e0658b2f0ed22cec5f08621003e0064594825b01ce097c391817d03e21dec0bd84f303de02040eb880c80d3153c599806916762cbc20986210ed22cb40d140e782961c3c59540698a62155445785550a6201ec3f68109137a1074599815702ea153c59d85bb0b7201a404b806b0eae2ca2034cb3b00f626f420e8b33042e01bc12582430eae2ca41c5835d115a01a44dc82f709b6119401680e6915b22b43f048af80ee01fc10b48ad8a0a11d44b340e781ce08aa3abcb2f10f21d5a03dc07300f6085a452c8790e3d183e59483fb177a183a451c7b711a91d06597877504de22343a048a19dba3e8476483d11daa0b2c7748f4111d5222e16b86cb1af5220602b833e82132cec2a78b2f021218843b48b2d03462cca432c865165d042632685550a6221c408485550a62193443b87f102ae05d4209836707622cd401389cf021d0426440864d10ee1fc4209810891031fc44e78b35071a0aa2438cb2f00fe21c243bcb2f00f621c610b887d0e3d076e0ed823e81f33304661807b01f2085a24fc021003e006424f46e38dc62cba24fc239093d219644787209083008400f8cef19da05740a58b2912922caa3edcb371e5e3cd47a687db0caa123448585290ee2251430d46c9911e2caa0abc5310aaa210410a807b0426055c3648637165e21f4599841d0ead21060ab841d0d9215542988637012e01cc03a8b290432221459987568dff2b6c37f4413965e21f438f41578d92155429887ed0a9e26f43268213042a031c0ab824b167616ec597887d10ca1c7c59787ed0c421da45968841168e104c59948658c9a0854597821310fa01ec31b87571665210627985070d111b262988555108215542988075042601ec31b8b2f10fa1b22420c5eb16521acc597482785561ce2407c7f11cc2272c18e838c90170ed476446c9965e1b04364880b0ff62cca405cb2d0fe91fee595841b00b604e23facb2f0ed2223437b47ed92720d9c59a4783945e173647d85cc8eaf2cbc39086df04de1d064478b2d1656016c0994569967a158c5d385688e6b0d6c6ad8d6311751c6e597888710e21c82379cb2f05f62f3c37b46e78d5a196c2f946bd820608ca35bc21300ea086234acda50d4636b46e146819652330c4bd46738f1e37743d482f90a920cbc3d88e6d0efa3a0c3e78e990faa3ab432a8ec1091a3b544858ee90a523bdc3b883610c36197e4b588a08cb31adc516463f93822f444db449f876e228a11cc237047103d624b80f5093d18b659687b30e821cf2303c93f128608b22f9c9430d061b92275c4eb0c5917861b6829d05d2239a2e5cb2f045a1b1417d428d8286051414683b689831b0426045b589ea236a2b7cdc90d2a36946d6455396660bac1664521939624d449285cb0459131e40d85d0898325044f686cc89772ccc1488b970b8112ce16283650ff512b65948881090509ee3b5860d04f51296465884b047d120e59489d50c321c8a231c9cf1371115e12c83f788ae2cba193c32717220c921d0c4d3099a100219ec3ff13e10aee27b804a81471fc44e7867316690116057870c806f0344069822a80670e8459b81750aae15642a185530a6a16ec2dc8b2f0066011401b83a105760fdc05186c116561b143638b3709ee0a1423e833d054a12b426584c1098e2cd411983b7167200fc1ff8b3308c60e14028804b15a601e420384830bd5121e25684c9167208cc5378a6688eb101c5a343f785762cdc27b8b2f07ee05d459b43f7850a11f419e82a5095a132c59a82331672000c5378a6914e229b411f8475165e06ac3ba888711220fdc30389b905ee196223acb2d0dbe21cc0ad809f0eea21ec43788970d7a0fdc54242bb84ba2cbc36182ba8743155c2a185530a6a00cc022803708ea0e8404088f516650e861d08bfb03c624d459a8409013a0e4a242c96b1e7111d62ab8535006600dc1d0804504ba2cbc2a185590aa611d41d081bd16722fec0f18935166a102404e839288eb2cb423a86c30d821b1c3628b2b0fe6118a23acb2f111a1dd2231cb331582078c59c8af508170b2c3a842bb966e09745978935166a28244898a4883eb21dc53f86fe8147155c29a80330146118c01b40a3965e1b1412e86c7045a) (ReplayFast.packedGroup 6 0x18a24f8c9f116723e8457e8fa293e33e842d38fa28e2f36cc2b742ad855a2cca0f3c26f0e4107760ee81e7022d16062bc8b3d0b1a16045ff86ee849b0934124823288ff2cd449589cf0e2d11ee23f8b7d08f5257e772895e93cb12147a54509967a167c28449e3966e298438049a9881226a2142cb3705520a123afc75f050d0aee119803f0575277e59b82a90af211fa4e1c2eb07162d1c2828340935f0aa419549a9807e0cb24c9cb3714c205924c6c40306ce0e624a9c40912a5261e4bc8b2b19b2051c18a497f89fa139a4bdcb330836016c34044af8d6612ba39cc22d0c0e1ce2340cb330a260bac19b42ff92f20bfc34049799956035465647259b3636b439249758c7a3a0a26bc59f06ce15fc2158bb309ad25c621d8788929302745944243870a090c1c542ff85fe04844a48cd88b632cd44e585b0895f21e4257475791f61d5a061cb3908a20b2c061485d913e21724a9cb350552254a44cc3ef134222624b6cb3704660a9c21245a5859616944d4475587c602a43aa496b965e21d436f496985ba370c6ec496586ca08aa4b0c8430e29257e0658f3492bb0f3c5d183d090e3100c47883d505f302a41194077871e01dc1cb42dd8fa60b72159c7d30f0a36cc1598dc70f1e37743d482f90a9218f43d88e8303e23a643ea8ead10e21f32143c7d3050d256e3e982f88f1b1f4c3c649558fa60aca3b1c7d30ec50ade3e982b6928f2cd4119840305460e5244cc8990465251621e84f709dd24f659c82cb0c8a02ac24b493b9676111c27446738fa6367c3c28db1056612f433943bf92820efa117c231045e0aba19ac74b03261d1c19a8b2c8f570f6403883ce8aeb144c2ba465f9cd23a1448887a11d5a1eac76087b11daa07c477487d506fa197c3e649119d0a2482487cb3d12821be2046c1fb06e602bc046490b966e05dc255847c91ef3af476b87cb03e21f5432a848d121614a43b8861b1eb63d2c242837d1dd21fbc458c6a11d9112f66e3856f0d4622c2048c091097a08ca220c44116751cce6b687d11add1c962de8dc283b706d40ed879884ef15dc13b444b96721c945fd873286a73d4c7aa8a710895036e7458e8d01b60d4a479c73f0e7a017428a833691df2f043cc48ed90de21ec5a4418183022cd21fcc7b50f720fe2475c005047d01ee03d80c891cf2ce41bd850b11c302ac25048db8a16128a46bcb37050a13dc452c0b908fd081e12c89a283030604103449f812e127a1bdc37b16711d9e0b4816d0ece1cc43a388a489ff28342c9423b96660e1427f4235847608d45a348d584b21bda465cb3306822d8414848c796661464462c05b066d2306594813f019111d6208847491771d2c38348ad967a202c37c47d39bce09646f241a18fa606844538d62834306846bd48a79ada35bc6ad8b871ab10dae7518ea106d624e459a444b9ea6112c7aa48a58fe622aa389cb370e76233c378c6f117f617e2388c7110e2608fa063c213018e0852450cb890421222e28a850b0ba1221601b829290fb1974372487780f622bc0bd80ce90e33b047ad8ed51e963ba41be848488c704ec231486595f20022427c8c102761ce2407c6a710d52036065877f9dca3b9c3508ec90efd017e3d987370f31017602f805d1655202e1b5893516691f3e49a87ce83cf077c0f384028fef36e41248dba8fcb2cd41ca8b6b072d1f3e56686ec8f132cf42bd85688f0b1e243c28db91b7636c45c68da483871c8c0e186d28f5b035438f470b84a21c2c116804111dd1df63be87ac86c70d8c3d6430786c61f3a16ec2dd060d1f4e0d08d7c8f5b25ac3e9433392d63cea197c32f114e0ccc7394775865e39ba31ec32f1cd90d8677c836084b309644428b288baf18f42eb42d7802a0b5a088cb29028200dc08844b38db208ac21e84b28e871d0c59c476b883a106c3198b2a875324d41d441a383462cea2f1cb350b12178a3abc76b11ed1d060d58964886f10dc47447358ed21884427470f967a2b345018ab88bc31f8459d42f185e21fda149c00d0525113e22785e0890f0bbc22489868897132c24341bd889606f233bc95b1659195e32b86770dc91b8e3ba8b2e8d171cbc3b687068d131f9459d466d86b61a2a22dc68308b518ce4e786a9137918a656986ee8bb32bd4377455b8892112c115454f967a18242b145478c121c62298c6b309cb22343194465888e2ce2210cb3b077a105e27b84e486fb3bdc1b042d788a2239a13ccb3914c223743954205840a08fa12fc057027106a60db81a90e7d096e22184450455035606a8279165104de595813716be04e20f8c77d0f9d07be2f78b3880bf017c3148b2c82fb2cac09b8b610ab505ee035806f042d0326594809706b901a606482fb00d22cca0abcee5019725b477a854680d31b8c6e789571b2215546c08d4906fa222c6c68d9d0a6214fc0648157165e1c7c43e817b1b4a36c46e38ddd05f20cbc656884110f2330c17f828b0d1623146c58d991b5a370c6ec82dd060e39bc4478cd9125a1a5c3af82871cd63a14065817d0fda21dc10b806f111a2cb40f787f10d22203c3358e9b0f021e24159866d0f423a8c75687ad04de3b740348f2f1f423bc42ab8f8f00b604cc40583670f623acc3be834d1d821f3c74a8ed51d563ba475e8ef71da20d84772896b1dea3ce42a3896d1ec61f6a0f7c9bd1666016c21041d790f2))) (q (q (ReplayFast.packedGroup 6 0x3a0a056c1ff01590a4e22984550c1200dc0578292808b0ec40224ad58c121042455c773115521964f78864944b207c512822c9577199455d49f7959a29fa28ec51d13ed2b4e596874d03621cf43de823e891f15fc1b3848e8183167c0604ad18b1a2b342b44acb81aa1b044608b2a959320ec403444b959a078a1abcb3905c2169c3a6844a85fb0bf41ab4a5b966639dc1a68a5a8f7f02345138608899f0d9c26743bf959a0efa34ac6950e191ef63de87bf16912b1e0908302958b3a0c55fce9914512af62bf809d042d2ace0468410952f19743c1480d8fba2032542c4d71d6529fe50181e2924f249c1094a3980a201e24ffcd911b321a4c54b49559dae3ba2143cd910c9e1d7c510828690fb09640894243848609041c546ab8d5621f2442cdb91b76093c4ff40c38026003c061484f80260054442478d91f20654427415382ce054a3b3c1950ecd0cbe3c6832e91272554197478f8f1a1e3a246c9550f1d0c3e246830e85fb123417e47af91261eba516c8931d8528a64498ec083430684516495b9bbe256a507cd791451169e2d38afd167119ce00586729387270c59949f594fe2cba4f0ca85165d1a363468b2e8aa3154459e48ad915a2cf226bc4d716792096599841d13da28e42e047cf8f9e2cf20f3cab3165d00d6069803481a303540f3408d81a2023222cc45916711d063a08b2c8e97281c3a5882492f325e445c492d80fe27d2392c725141d1c465958997125a2d1a235c683111a11aa301cb2b0282180a0aeccef19da1c440ae4989876e0ae24b7caeb1311023e052808e913b278437f428792de0a1a264c4c91ea521ae0f88ee91139029e59580e7014d1c9e446886a80132bdc00446518786206c393823e85bb194416e45c58b8a2ca2265cf4116722cdc79785ef09952aee4c8871c957316fc34946258c4a179a1bac4851e6a3d2c7a38f5b1eae186c1ba4ab793062604225472791ba23343934ab595f61a1444f874d10550a5614a836094633a5c5184ab38d4e223c5424a6f84de1bda3a1c6a31b851ad616587428a5301fc1e8414f99de053c676437589220dd424686b5061e14a41714463883629ba0a9c16d08c50546676815102a52abe1d883ce8e23001438841ed83da2caa346c88f0d192a9e1998f4a954b113436942d580ba0b5254fc10504652a767308b331cee0d3451d4a9b8b2210aa54cce7f14e52a5e50785bd1b852a562ac8535042507160e28b2a9527035417d4a9192aa1e3c52d43f39dba3b7c1f583f3168d2a2e6ee895a95133d4c0488f54950b21d43904a7f911a1bca53ec0630d7929de6bb8a28933b0d144ce42d785da0b5a537c37314dd15462bf855085af0ec416b822a94e73a5451843c7965616441e38997026d29c618185be94a307e40fd822a924301bc03f85028d5b10744e044638d5a118a48fcf311242224c7608ec91daa1f2c0f88f411672247c48e8a311dba3b7c1fa8a51134e0d4a537c0af079d13262648f5494db16fc6cd4a6b8b7e1a5a44ccedd1dbe0fd444c4a699cd639fa44cc9a71131299e74a8a311d79299648f8a30840b06c410245239036148a030c06107a1297e59982bf068a0cfa252c9f1000a129252dcec91b6212f46ee895b0c7a36b46e187a71d06376474c82dd112639a43d78e7f0315283e6cd8a0e8873001421c4a5785ba366c6ec8a0f9b4a1a546d68a0e94a33b247618a508e1b376416e408f811e1c321ecc3d90f56261252ac2c5079d294676a87cb0fde07c444ec37d0faa12147a58f5b0c36246a0a9c153168d1c6616287188e871eac1c2466f8cde0a1a102c7430409132e3ea8485113a1f32264c4c9099608ca206cf53081a3d52524c7b30e6e1e5a4bccebf1da21dfc4bc8ee4948302a409b4a2780aa034c178492d84ca0ae2208c92d045500d601e803483db02cc0f6427784ae104413b4765966e15ec51347638ec61d941a64a3b8ec21d9244bc1ed1655002644b8008946f05d421848bd91b222f2416c7470e0d11ee23d8b36839b0b3c596823f0c4607320e2c997023106fe0df81c5105921f6341887c94670fd41198edd07de3b7a48fce77166639ac73f891e82e73b7476f83f502e617b228fc65d0a3d278e59b88cd13c527c66dc824d1b7525e61f28eb2925b0ec432147718ee214a2319c92b13da18ca32fc58d159a11da1b5c36b13e2197a47bc9f111ed19ce1b589f10ce50ace1b589f105651f6e4f887da83170dac4f8818a923b27c41b5891c8fa7360c4bc892c8f9b27c43e6476586d61d92003cd8312f21f4c003465192f2360c32847af86d61eba2a4c36b0a911d8e4bc8d830ec51d6e4bc8d830eb5193e4bc8d830c9d0b9e4bc82e68cdf25e46c1866e92df25e46c1896e8c6325e46c18630862b25e418a412192f204822dfcd830b7d191e6c189790c8d1e066c187808017360c0058d8f1b450b661b58d8312f21f4c16c448d93e21232294c9f10a5128c61b58eaa945b360c6c64a299b06362a449c36b1d5920ee41d8892814f029c09942b79b060dac4bc8e77056d246e4f88779123528862de8da4881b0244130840c942f16345048976942b064c47a4a0f9b8a364434b403180620d0a504cacd013a2cd24ffc245168d1d763ae82dc93fb2cf456786ec915b1bbc5fe88ac93eb041c05f823280c301f403086bc8833106416f45b1919e16c2314cb3d126a) (ReplayFast.packedGroup 6 0x263c2d846cf84ce1b3a2ccc59908460b7a3cdc25911411c4e3db87968daf23b43cd45dd931e17722d1cae10b45165e3538cc28a032cdc40d870313c614021c5c38b0c2a0caa048c2eb0122165c22087cf166e10cc31c8b388b472cdc54187128833168c20c45978122165c36b8b030be22ca45778b370d66144c40b87e090ef08e443b823296071b0442f48f79e8223da2cbc0910b2e18845818aef166e068a581c5130b2e2f8459c82cb16061b042e34b039656016c20d83368b2f024459e868d1656016c20d8b150c72284c508832113f6165c44b8b031651165e20d805b0a2602d405780a903a6165a581c87916052c56595841b00b60b3459c480f90f2203a2eccb3d0bb12c0e357871e83c3078411945dd93160f0c30b85dc95ff1074262486b9cd224447428a290f423b543d787cb10d52286450815a95932d1c11a8255042d26fe05c8210926729bc0984207840e1bda3d1c7a30bad1646595841b00b621cc2898af90dee1eb4594826f112e02bc4da83b51289107e133841e896b27b436086cc82a71b0444784b48123164404882f7139e1acc4dc81531266170a048c59110f2024421d851317262874359871e8f4702a444b4591937e2cac594808d012210ec14f81a3076b06b4581431789fa13a2055c0ab017a28d2170c1930f460aba125c8730ded038e18b831d1245036612582470465024617589bf1656016c28980911766036443c86b309760c1450e871e81b30364048c2e101c626fc5958ac916520d34289805b08362c5466c8121012239dc1da8053097627c418483051cc21642071c2e106e6038c1ba4ac986e6038c3df837485c30bac17089bf16562b2443c86b30a26016c5d984bb060a287438f4ac985c20362542cd490ff524f613786e290a32ce42cd893c81b326fc5948b2b011a289c5d9805b0a2625ec25d80d9060a08ac0d584e88be32cac02d826712f1165e57f81ab0bad163e2c78187096e128a138c14504e10de67b1861a8637061c0d342e185d626fc59582e10f7e0c6c289805b08362c541a68cd9024202441558e7712f6014c25d89f106120c1473085910d66273c43c83c91256111c59c8441166e139c0d686210c12200c0db81fb1576159c40d83788b233b243df8ef10d6621e459b8447167217bc7a08f2f06b606840058f8f1ec6139c6a481ad0c421fec3048dcf036e367c0fd88990f0a0ecc6c88d99152215f61598a851b490ece43c8ae10e760ecc3348ac88a3b14742be43798b1a05920dbc6130daa06dc4b1436b90a217c4332860e863726fc59582e11652289c046860885c30bac04882e11e5e2cdc4df8cd902420d6c0d0800b16563e3c289859b0b22165c42b8b391e8236942f78d49163a1fec06c83c9074e367c7648edd0f0a36c425e8ef109da0c6c27984fb1cc205443c78f6306ea373c0fd808d15160de4660863d1d660daa2eec5dd0f292c7620d805b0a260d0c18284ec821304247a94b1b812e044a512c6c70d8a289243bc09710ed2c6659c859b11e90ed61dc83b5066d2c3602e84ba961707dc2cf842a94af017402d86a48ac707e40fd86d88217096443c810a86d71f4c52b836a87130ad4148437987120de42b14b0790e61c7a4dfc6c11313223c37148bf939617344df427789f609da3fdc66d14ee22fc50742e5911e0b92048c9350122111c21d8b3913ee2cda19ac41d0bad024649a8513160e2cac048898905d62c1c59580910eda0cd4190800101aa18842898571144e1fea4c4cb29139e1acc4de8699083a28741568304928b2cac044898889ff272c2e686ac866b24d45838b2b0122188402d851305d627ec2b88a1d0a862e4c59b89f71619024619a8b0b0d66035436386c516522c1c595805b05e20bac49a82ab0a26106c04684ff128a09bc59b86f7159a27dc3f98259167219140b28acb059602441a58342962f2cdc0bb85eb017e11f2061cb390b36030a58ac0eb01fa0d0a585c335160e2cac49a851305d62c2c583833513f60bac27f4b0b9652273c4de841d055a0c1427644ff9656289c02d89350a2602344a28b3713ee2ce42cd8b0c866b2c1c595854316161acc06a8b29144e1fec00080d9053e0c8459b833509fd1fee595808d045600cc09f80a90ff52c4e4908097027e02a445780ce962303ac07e8338846f08dc5804b0f81d603f44654b0b960e2c2a586cb39165624f420d82cb112e0d0c0548384961727ec38f82fb10f2223459482eb1656016c289841b011a225c054803315ff2bfc19b4b09944e08aa4bccb2b083607b23f7c6210ae10dd62898959160615c21b0cec912f21fbc065836106e92c1e360885e80a7014c582c34b0975251614f8945160706ac1154b0182ee17aa57fc0d9045606b42eb46ed8dde2ffc3764afd8e3e2f4c37b4af990ea2bde359871e95df2cf450186389537370c4ad45738ae62a6a576c75f15da2b92562c63d15892bb61278150923f0bfc48f413d932e2d1c132813c95d316342b345158a2a2cea4c3cb291986261a573ce990f5d2b963af86a3050d2a66143875b0d461d7a48fc66d14ed232648f8b36907f233c48a4421887610820c0c83f03011f0e5998e77069a2a6224dc3c30f86126a41fc8c9107d043e4cb810e861f2cf43f987ce85c70c3c1714ae3815204e256fc3ff03c505460a88cee95b31a8c3ae4625965a225431241ff8eea)) (q (ReplayFast.packedGroup 6 0xcc1de432580c61752141c325064e1fc459a8935159a0a0a326c233070a0b0446543d38fe22cd4201827f072e19341e940f3961e055408180f311950d3e1a7823492331b7c390826f0bad245e4cd840e90732ce43a18b3316720b2c41c48ef8eee13a2468cb2b027e2b8a462c0af109d22762ac88a507c62272452c0af109d0c8e1c78323013e2a9230ec0770c392276019822a90d72b3c43548859666106c462486b928227ca433c64b167120e65998b3911ce142c1668233007627e23a4c7491155205e54085a28d9f0a8c4c643f3811a2c2219cc93507e62cf217ccb2d0a26016c36742b1973a0ce203ec2f9122e0ac2036c07d00da0f5213fcb3504fe0e42407cb3500fe09fc03a47e79b3236cc25e4669803e0064054840307a901ae035807107210fee5948669139e0fea03ac07f00ea0e423dfc3e3015204fc067479d85520e623c7c1d316591d0e16587aa8c8f0bfc1ad8d6314ee366c323874305b91e1e7ad861b12351d7630c8a830f39193e3278ad88e232cac09f8a408e172cac66c814705cd1bfe599833917420cfa36bc49d0ed21b5c47688ee8daf1da424e86d683c335b46b786cb165a23440f046ed816a1bd409846d1967a26c2340c087016228d2339cb3d15e2243a32fc40302a910862108b3a8c67330c5948b2b19b2051c14345a3939a1bfa16ec2ff06b6358c53b83030b7e27fc6c8864f05ba28843ae45418c2e258a1fec7f702b9024604882ea861f168c59b42f99072246415841d381220baa053c60b05821282048c2f9014e024422084330c722ce2048c541014e144c0488b2910f213dc50e871e812302441fe8b2b0a8227ec02d897881230be459e83fd1656150449a80a70122144c0e984f7143a0c3c376865f034605dc0ba881708262ca433c8385118200dc162897a861f2ce41fe8b2b00b615ba0e9c2f9167a0ff4595854113f6016c49a8513124a106c19b81d307fa2cac02d841b0599074e59c863908de284c129830f112e02d40e980a9058a1e3a30ac177095611e22b7c41b059915061fe8b2b0d8e1b1402d82f9167a24d42378b3908360b321fec6c110bd0fd611b8876848b22141a7824487e724e449a8b0a878f05d42f540a596560edc11980a502f90ee64528476862f0c5c385408f811e08aa1d9c3fd07310e1e1ff88ba811f294401b808e86d705dc1248210868f2cac02d8a6f057103be2e080ef066d0d0e16084a285f3029c21d82f90c42068a187cb29152e117217cc0a70876144c2f082e10d1a2ca45958091014e10ec0d581ad15650b8643c8af683171acc40b411d84de0b8206bc0970fcd029e59b80a7167a035c08e8b2b00b6273c49a8aff059a1f3c5018b3882c72cdc4668992823b035c59b80a7167a24d4447851f061e1dbc40740d7966e029c06b811d08821f3a08ecb2b0836144c02d8b2915de2ce41658343068a0d2c59e8acd0f9e24d45058a0d0dde0c842d389fb11ce0be444b40d78d82217a053cb370a26058c594811d06d62cac02d841b070e17bc0c585b9176616ec35988791e5e1c7c1a486210ed2287427980a707ea0fcc13285d6814f144c5d98b2910f21acc38f8a1d1656106c15683111cc2016c1668f411cee330417f8d490ff63d8c7c787690c42273c6e78ef11d920d6c0d0834d014e398402d841b059a3d0473b8f8f1b9e3bc42dc85bb1d92144c0fb85550a82369449e867301120e842eb8eb301521b6a053c0d706ce3acc3398da504ce175c03480a70da1035e595841b055a0d1c02d8bb30b7615cc49e86150742175c06b80a902650dae0b18b290d662862121c34515c1062e59b851302c62ca408e836b1656016c20d83870bde1acc43c834d1de2273c1a483c700a61c7c59582ad19820bfc6a487fb1ec618843b484e71ab60c441818e611b9e297c4f88cc105fe0d6c0d0800b1b3e1e1473b84471d922ca424687a904861ccc30985bf10ce366c6d9856f0315090e3c28e77088e3d047c78f2f166e0ecc44c8d911b322a441dc8242878f144c0b18b290d6621e43f7871e877307dc6d243878aa62ce21b5c16316521acc4c44349926a27da127c5490f6104760b18b29139e21e4359892b137a27ac59b824f0c662cac1c3805b0aa62ce41b5868113061aac08e8a05109a1c7a08ec2b500b6144c08e872b032609d640b89e30dc5093e540889c82a31f4c2df815104ea03e20b1cb1d049e2c7466c812106b606840058b370a26024459587bf011a289c20880c30bde07e412e8dcf0be2369420d814700b609dc79780d50d661b1c661813b13ee014c4bd82ad0aa6297c5428f8f056a0d241a38f4113e2367c51287871b6239847b187a3091a371c6a485bb1de22a2c3e98711078e18f439281630ae6154438683f307723acc764886a849f024459587bf011a289c20881ab0836016c1274b1d911e1b0437142778b7209da58aca8d11d91e8e00980170f4503661a2834b01b12c0e3a0803694b715fc04e840907360e6250cc88f0dc51e8e22a83748f1f0ed42eb435584720d5411a424f8dc609bc44687a2848b36e46dd824f13e209141aa8a188afb24ac25a418b96722cdc2f78f2f1e823e3c4ff895b0c7a3a0c74c87af031639fc7348dcf0e19090e73b8ec90f0a36cc2b7878f1f1e15f452d40d981b2090a34fc05b0d3d2b8615f834093c709bc15748a184de225a3f0c92b15ae) (ReplayFast.packedGroup 6 0x231404e807f0f7e00cc084407f8a6a005414285570a86045c407807f00de0efc2818b32822f15640318b2901f223140198108822b2ca414e82a3006e08cc1db8a2282132cbc5798b39090e00dc1158a27007a2cb42fb87f481f3018c59484090a6a0054142804d0aae1564527809d02b62b04566838f053a1fd41ae8b2c818f2ca404e84090a6a0a1402685570ab22b045668acf071e056c14e87f506ba2cb2031c5570a6a17540c48b2f10f214dc13782e10c4219845d985d5002a01342ab85350ab216e42dd81130fe20a1408a80c7165e013443c853704de198417086210226150c29a85571766175400a8285022a00cc2dc85bb064e018c5d985350aae013400a8b2f10f2175429b826f0cc20b843108113050a0c9c04a89d913921fc401986b3165a16e42dd8aa10e36078c2338b3914f6121c286822b143a015427b83a1025217e2031c10915822b0c59788790a6e09bc33082e10c42044c4ea8e611b9e352414581a11b22367404e8cc105fe1fec3f38a8b0c7a356c181809500161e1424689d913922cb42ea8eb50d663bc46d2885f0e36224466c8b4901f209cc2df89ff0d2e1c345768e690cd624447428a290f4215240318b330a26016c044823b0782175a063c27f01460e3c06382ab022e0bac5994117965e21e43308b2d05c2079455085f909fa2874283811683cb2cbc43c853704de19841708621022627644e486b315822b0c38d8891169209cc08b418981360f8c13f41098a6a2cbc43c8661050a2cb4084805b166504260268b2f10f214dc137866105c21884089832713b22724596841f031222440844189965e1acc38d41099672149c599826f165a144c044811d070a0e2439540638212275473089d913922cbc43c86b31ec614dc1378661165a0b8476483e51daa1f04774837d06c6050c293806300b62cca031cb2f10f214dc13782e10c42198459686b300c62cb4597850d0b5609d40ee84950ea1018e03185150ba21cb40c9818903c9018e29b826f0cc202244eb83d300c612ea0c4c1dd03b1050e5968b2f16723d0c243850d11e21f541158a1d00aa13dc1d082751e5e0c940ee8e8b081629cc73a8a3b06c104a60ee82ab0fc9045659788790a6e2b3c5608115013e20444034115844e27644e487f1165e1acc051838f055617e40b28223044a1c6c5a44113965a1acc26289b9083a2ccc17b866680872cbc35985d30cb61e0a012cb370552235a00acb2f0312044c0c48143022a010c00a85570a6a009404e83e304fd009601980370049044e59486b309c900962ac85430a6a027405b8283114a155c01285cf02260f7c1788391025203ac07e86fe804b0a0c2ac88a5013a155c29a85430b7216ec5d989ad006608ac012826502822cbc05a80b314f22ce44da87f5111a09644d183b710e20a34161891684cb0bc41324025965e1da415c80250fea0b8443e4113876e00cc119822b0072044c12c87f4816f2cbc3b480b7147a0964439821685e30f7c1c880eb07b50a0e20d8b3284cb0edc05b89b50fea096455e41bb965e0b820c4c1150086005402685570a6a2cbc2dc85bb165a06ec0a18115002a01345978265031227ec3598949147d06ee178835d16521acc43c83b3012a026c19383b5006608ac02a81bb165a07741c1837f0cee0e84191828f010e0f4a0ddc3350fe21f941c582a907a62cdc01c8283090606ec03184ba8907129c5994283855e19dc266806305050ece2ab853504fe2cb41ae8b2905e216e42dd83b300b62cca1d9cb2d03ba2cbc0c584a716650e2e04380b10ced0cd619a84c486bb155c29a809d144e0d72178c5570a6a2cbc4fd8b5f0d66035459482f1013a0d7644e827e84cb0054021811502862cb42ab85350ab22cbc2dc85bb071627ec1328b5f0d660354594809d114a0ed41ae8b2d0806045c283868086bb0e44599841b0a261c44340835c871701340c4435d962208ca0c4cb2d1666106c289805b0cea052c05480af076a1b642eb414b9666016c5978131112e04cc06a8b2910f227540c584830d32052c48c4143965e1b0442f4115965e2cac360885e808716442ea85570a6a156459785b90b762ccc0e98b2d0ed21a1c595870704b221cc48989a3022a09642ac8b2f10e614d448989a317662ccc0e98b2d0ed21a1c595816b031206542ea804d0aae150c4e585210b9a13fc3c680d51382010c15a89cb0b9a27045958b33159a2cdc0ba898103ca118c52983df0db220e2021cac112fa07941c08042822b04544468a92822b0bac594840911820d7408a814502860a8c1d9838a8e0f2cbc0e987f5165916462c886e3165e2ccc0e9888d1659010e02184028bab2cbc43c86610f1e2cca2c8cb2f0d661b043628321109a1c1c12e8b2b16520054597808d0456164412c86f7111a2cb445d83b500aa2ce4286811c8b232ca404e8b2b06632ca4204803d0d21081e5968513083a209419885d700ee0c2a00acbb3053a2ccc00b8011002a1042026c5350ab22cbc49a8ab11296253459a884d05c22ca4026820710e6244c0ad8179111a1b8c41686c2840f252c4a6804d165e213444686f6809b2cbc4a5894d109a0b845948935166a2cb404e89410aae14d42a185591666144c0268b2f0d82217a026cb2b00b6106c452866900661b640798337058a00dc2c883b504562514026826f040e08ca193c0950136))))) (q (q (q (ReplayFast.packedGroup 6 0x31e00b80110762167c1e740b7950e13e2053c41d137502863bb8b2e812f35645968d490d9629c203ac8e1092d01c61c582110176022c33b406391862962001cb2f00062cac360885e809b280c59b40339672029c11940039666106c5978003165a1da41708b290aae14d42a1855900c61fac37b82590066006400f8021027e02a44578097162621dc1ed80cf0596093457a886680672cbc0018b2d0ed2018c37b82590dc61b143f58a930fd20b84594808d0d0e2ccc02685570a6a150c2ac8bb300661b640508071016e006c4d18075122608e41fa8b350bd62cdc043834911e902de599841b04660edc02882cd027229e459c40a184b2023420d80a1083602cc30180c107b60b2c15f8b3904720fd419e821714122cda050c07501420b2c16282bf167208ac1db8a7904bd028620d875107b602d453c8a15081d01d612c89a312262cd403a807f96720b2c4734075929e0d241248b01166d01c659986d908360afc07f810311021042031cb2f000622345964043966e08cc152842480732ca401f81410219000e5978003166a074c599401592ae0782001c5570a6a2cbc5d980c700061b1c35986c516521fcc204809d166e009451f84030f39000e2ab8535165e000c204809d00e200e401980150006102451380c70a6a150c5d9804304a608ac1de829d00c62cdc50184871671010e01c8033002a000c20480c70a6a150c5d9804300ea00e40198003081214d42ac8b2f0ede031438f825913461a4408a803f131901d61ff87f316722cdc01282a909ee018c4b682ef007e0442038c39303a62cca01cc00301322cbc01c81d3166500e62ab853507c609fa001c9fb009a155c29a8543165e2ecc59488790baa0b840c58661008601d459485d50aae14d4001803301360f8c13f4003802a031c59487f100e20aa459b8a0316721434797829d054627644e480430a6a155c0268bb30baa00e46a4828b0342330417f87fb1b3e2cbc43c86611ab60c0c75a818b0dc627ec5558e610a86373c2dc85bb077a08ac49d805509e60c1420f89d7011204746d28281112236c466c8151097a1c94545870d0c7a39a44888a2900060f8c04d83928007175475a8dcf1a920a2c0d0800b05fe1fec6cf8785091a3a2c6d28db1097a2a2c31e87a70a922cbc1408cd90aca0ef443c8f630cc2356c17089fb1de207841198003029e24bc3ad8ae50cd629cc75e8ed70f9607c40a1845b013e077413f4075898a1724089841d05ee2ccc15686690a26016c19b8a1d060a081a038c0150a6a155c02680c71766175401c8b2f031621e42a185b90b7601dc1cb8033077a018c59b8a031672143440281dd045601544eb406389ee2974195828f1406040c11140438a6a155c02680c71766175401c8b2f05c21dbc0c583ff0fe6170c59c8b3703fa143415484f7137213a43f883bd00ee00ca01ccb2f05c21dbc12987f30b862cdc0fe82a913721fc44004015809a00541298039008600542ac88a480872ca42e9869c807300542ac8b2f0d6622945944015809a155c29a85430ab22cbc00a8033008604fc01c86c701aa1b043628063021206ac0268559176605bc0de84311672064c05083ff15be04a43fc8833105e09bc05a817d1665018e12e85cd165e00cc07c804d0aae14d42ac81008073010c59786cd13f6107433484c11666016c0548896802b2cbc00a809f013a117200ac5570a6a2cbc031876903762ca40388b330db2144c07985130db22ca45978769009a155c29a8559176626d43fa888d00fe17f412c86e3152605e400a80b7042e1b1455187f3076e2b7c59b87e3167210dc11583b5007213a4119846d00e9040608486370c6a04dc08086ac821305e400a81750fe62cda021c1ab165e2ca422e86b310f2275451786190376010c36689fb0e460bdc3b4841d0dd62ccc0c4851300b619d207cc09f01321172038c117165d018e597811703ca01342ab85350ab22cbc5d9821500c603e41128265166e01c429a8557009a079410a806304ca2cdc59780f904ea2ccc36c851300b603cc0848b3300b61b1c36283ff0ade2ce2084c9fb0296175c035810880e32ca422e86b3145e062c02189fb05ee089c59980710a2611b42f4406b854201aa13acb37035a12cc5994265965e03e45068a0b14060c8459c89fb0a1a099413a84e1076a2ccc163888484eb143459986d9110a03cc163810884cb27ec07c8b2f165227540c581130152052a112c09f013a117210acb2f0476089410a81790e762a5413286210825099611282150a6a05e439d855913f6079402680f9044d08ee04f809d08b9089e59986d9031108960bc85350509088e59c82330c160c6a10acb2f0d8a1b1c3f980c683cb106c59941899666016c2eb8637029501c65998391083601c2084c037045601544a240c7825205e429a8559165e0a1439d815b03122cac59982eb018e042459780c703122cac2ac8535025205e4142873b02b616e42dd8b3301b20bac3308b2d08360ab2084c215013619841708537165a1884137805b0836175a063cb3303122cac094853502f20a1439d85570a86156459480c70532231457a8109124200ca0c4cb2f0d82217a0adc2591226084a094cb2f00c62cac360885e80e32cb4599814b00b601c42eb411781222cca07ccb2f0d821b3437d86e280ff26d40ad87f480c7018c594855901f2) (q (ReplayFast.packedGroup 6 0xd2459b413583ee02cc2cf800315e603542b6837106e61b041d086b307522cdc594823702fe2cb43a68b330836180c09a8515067605d429a8681047104d6599841b0c062cb44468b37046e04d4119813900ba118209ccb33057e106c59b80b303da04e437f826304d608840a280fd020a040c216847a86772ccc20d822b0db2015c468833b027110b621685b4826b234402e846080932cac11983b7009204d20bfc5f1166505c60b8817f08aa10c23a4cec911710106020879288db3ad459a87dd08d91cb659786a710bd1c9631084e6898f131c59c47238fda1c6e4058b3c8e231c4459747198afe159c00184470ad9145e5188e770ec10b7e211851705bd1c4604889b516591b3e3678b348e131d7c383c2890e66129210acb3508120852382cb350d9e29420c8cb2d00b614640c84701967616b4431438b87161e5a1e7c59b079d1bee02d84a683af2cbc35981d68de3064c3a6846588ca2c622e2cb290d661712345cb2f02521a2c36146ed815a182208ac513012204541cd8b34887f05ac0b38a830c2210fa375c3851195109659b82a909ee10cc1dc8425070a26a2374cedd133e3b7a36fce7716661ea41a64591890a1642367c409040d0d461a8834e8d7310d423746ab96660b1435546ad90f22cba355c2f3066d1aa600e86ce8d3b2cb46ac86cb0c9d1a6e3f38a8a85a302dc16845678ace2ecc215409b8806026c1194097812e1a5a288c51112b91a6617580528d1f25fc59d468185d6090a33dc03b04650f661ec84a08b4b250440585a48ce71e8473b8e828cd3016c28983368ccf08ac1d88a548a6f2cec2898536818f106c05982c5018d0c0e17f830281f703ec08c46618d662782324c6b312d5064659681910c91197e011801d0cbe2cd2327cd6314ed178e2f18b368c8f1aa4661464594022cba2a5c88d10b114462d3880b0a9622b2086c10d0d361442320c6f1166d18d6204863481872ce428c80c28c6f36c46e345af85ee16ba31acacd142d18c659a83670afe09fa317c3bd1011188e4e689c50939187e2048b350fe224d44de451f926e147a244c4410a2a1224396448b8882064c245872a8bff09842ff838516190b2659e859b0591185616288088bf3169c37c42af965a146415745e98c321e42281c22d0b9a140a160c7370eb90a461c282c10521146e28d82de86530d141944207966a02742bf82068bc71c045ec87048bb726ec5fc89b88a4b144c29245bf88822cf433989410b7d176659a840304fd10e642087c908720782277c4f70a2613ba25ec3ff0979175630c8792882f105c59d45d18af629d22e7c2eb0ed22cb428987ee851b0a3425884b7132d06ee31085708317062c5974099966a02640dd412992962534597884d025117263398b388b7f205459c45b185d62cca2bac2eb0ae916ae59787690d0d16467a587d70f0d0ca61518328884f13dc213438b97c21e4202acb2d035a01541c54573965e1b04371456f82ea005c528857b0d6d15964a98b348ac32ce428584470c89096e12d822b07620a7e14f87188ab3223417d45578042008c59982eb070a0b0428588ca838320cc0e0882a8a8f2cf450189fc88cf059c2e684668a872cb431187b7077514f63478b328a6f2cec36c85708a6b07dc2f5452196561a144f6888f0d821ba2288c9ab0d7220d2283c7f313f9140e303806289ff0ffc33944fd8b360d9c47844f98b1a15e42ec44e5809e0462267c5070a222d1a262cb3308360b2c46344c1967210cc47140f39d7a3b5c3e581f10faa03cc3e644bd95e21be2241ca731d7a03e2236c3e51dc9119e3b7884488b7207c455444b877a044a036cb2b0b3e02cc133862f026601b4119443f909a1e4a21bc88d0b650bd659d82f512b1107e0488b3a851f2ce416587de84eb0ad41658275051d025e17f809688232ca401b88c086ff2cdc4858b9306fd103e36f871f0e422cb4137805b0c420aba205c50b16750f8e353866513ba1c2430c88790db90f6e0d08d4905150f4e32782dc878305a43a44181966a27740c043bf8c62191a1c3c169070d0ece0488b3a86eb0dd459d43a1926a112a0e9c1d316690e2e20f8b2c80c72814031415b90e6056a121c24316650e262b78b3287071e8c59d437f8c2a2cda1b0ca19165d0b861708b2e86bb2c2c59e433d8ae62cf2172c2e516550cd657c8b2e80a7014c599432791362192192c4cf16790c8e3598aca86372aec59a4009951e0022178c5b116690b2659e853d0ac102b61b780ac857302643df42b184de1bb2156c7e116690a6657e8b2e852f24c4355428f82d61e3204dc09b04fd0a2600e801903c10a0e011801f03c10a0659a82a307be1f9213aca11167100ee1a0803b066d099627b828e840f081c59a424d8e6e0a2211acad715b62d22113c87907ed0896155838e84472cac30f823f0cf6176a10ccacf0df9085659a82a90bc5081e14e838e83cb07dc11a821883a7026c0ddc3e307250626164829682df2ccc28c805b0562231a0a8c07714fa0e5a0a7c8790ed219020a5c76900bd050e0488b3282532cbc5834117967a25042ec8bfd12a1045659d81ab08aa138a089cb3b09ee10ec21f41118a8e08aa056c09301590426595841b0265040659a8409007e251a07fc4f7135d03e676b87cb03e21f5432a82e30ee2186c079cf5b1e9612141be83e51dd1033e2c6857f0df9) (ReplayFast.packedGroup 6 0x2a2c3198e6b0cd239dc73f86931e6210b4336873f1f1a00440078251001a3af476b87cb03e2112c76483e51ec62472225cb2f0d0e2cac1ac888d1672112c17d47939b9e2cbc4398d91035a3524145869d1b322cb43658d5910f2330c181869f01421a1c3198e6b0f851e46594813f16351e1e0d680a10022003c128800d1ec635246ac8b2f1b9e2cb436588731b2221e466186870c660a2c34e8d9906061a7c2ba87e7151639ac334842d0cda1cfc59583591d661e1c59a444b8d8a112a2e4c441086617223c7c1ad014200b401482510f1e2cbc2fb478f966a2ccc2858b39167a24d45978b2d111a0bec362846e8f1b1a847648ed08f0f2ce45978f8d0f0e112c36282ec8f0f3bc44644783921625b23c0c39702aa0e44594809f11ca21d436940499656034c02445078a0e2cf23bfcb390a1a13021accb330a160d623bac3a91b221f9a330ce690cc1018602e8060832b05b40b4881f03290f5e1e88ba707ad11b6735866a827304e42364765831a1d861b489648e4b2cec50e8bb30e4906be05f89be814306bc0508b2c89c3138459747438b361d0a3aec34d1665036e06d8b328e7f1cfc339475b958e29aa3acc6970e7f39dc73f472f91461cfa1d0c345074107362e688bd0459011e59688950ed20732018c04700611c6620e89c08deb20c408e882e850b05e439d8b370af20a12364cb3d03ee13b2272cb2b02821392357cb350276180217fc2ff14ee283c45383028d3f2ae44b485f50c4b16f43a845e79a920482224cd4909fd0dee595826713b50b1e22482c706f516ce59986d9098913ae59982cb12f50b2602a8b32837722343714167965a077451a405596760154175406180b6179a02ac055166a018459d850b02ce292c522844103762cbc0488b2d111a179c02e838880ab0154501806108820b2202ac05514062cf405a81670c4a1a0c40f825114a2113a270c8790b65118e2cd82cb08c50186030826f140a281c59783210dc5124e3ac8b2e80c301845028a070d3e059c02a8493140a281c59783210dc5124e59780b5111a2cb402d8493165e0c842e144939652106c44b4061940a281c59d8b2f0642059c129806105f6124c17684c51659126e4c787bd0935124e59784e109d61b62030cb3b05d601545028a0716762cbc190869f0a16059c05a86af04de2f8c4298b2d081e016c24a8493030e1a0c20d85b700c20422357ca05140e2cbc19086e28d3f059c02a86f50ae518962cd841b059625720b3cb2b02ce207c33f805482cf2ccc5028a03165629145258b3b167a09440b38b2f109a18940488b35089e16761b3859b14a21c620e7c6af10f2073a02ac0551496291c597859d10561cbc4478b2d098a2caa313c69f14ad16765998b3b05d50be659e859b0aa101565978b331676280c59e8627111e22345958b2d00aa0be4048859d1669189e5028a0706421b8a2cec39b0b390d66165841b0c4d0d5620786c90e410d3e1a7835904710d3e1a783548c4f2ccc36c862704551ca63948999132a08fa2cec59d03ee1c623acc84d03ad0b4e02d82d28ea33694535472f911a20aa2e3ca630f8e258223ecb2f0d82171a23cc47d172611e2215cb2f026a0bea1cfc39f075a10aa1dcc9df07722612386ca5109d90ce649a8b3d0af60ce2090c12114ee283c4538ac68df7108c34e469b9a921b2c48f442d8f0210b219dc33b165517fe2ff8b328d2f3a6c51446939d3628b2339ce9b0f5d19b63ba86728cd31dd4742463d8c7a19ca330c63d1d0918566e2895a8beb371438645b59b6237221edc3db1b39165e1ed8d9e80170f6c00541a1834236722bac1a11b3d15be0d0800a8ab31f4c34944ff8fa61a5a26fc7d31b350bfe17f866c86b70bfc1ad4121824219b2212c2eb084900ae26f84d5087a00ac200409b81362cd2277c1af0ded12f625e8b3c889713fc59e43d385d613ba125c24b165d0f062258b3a85db1564597425b85da096a1dfc3bf07a506560ca83c0836f06dc5944171835605c22b3c6fb165914d63308b2e8433086459e429f85d20a7a28dc575167507d656e81f489db25c459e446782d2119a25ac5671679123e007856e888b181c25a406391f224fc03144318b2e3362216c7850d36224a211c12106b50d966e7848d07b60d942118b2f111e15ca211ccd902422a121efccd902422a121d4cda50d4618da1c3c16d0eda1cbc1c343a1854a19e21b2c00b1b3e1e1218cc3650c290c061ed8d91001636743c242db89ee235c2fa423783ee08da166c6691665098e1db81188493081c115422184da108c28d4205888a1d9209ac1350d822caa09ac1351675078e05f85ea82ff05fc59a4135826a1acc594417f87be0c020a2c249106504d609a8145144e2cd42048367011a02741038a51076a08ac51f863102e2100a0a2c135166a2ccc17580d5165a29e41028003028a1454276809d166a10242bf89770632078a0a2cb330006035409a8b35165a29e410285cf05d6106c3a6888d0d8a1b1c1ff8af3028a05fc0e042058aba11542298759045600f40f1c5f70fe905fe09a8b350006123a09ac00315e604d40bf8091166505fe1a486c50d8e2cb459b83ff111a1d3421d84f703822cb44468b3308360bac2e781450a2a13b20a2cb2d0e9a081416d805d059904e63ee877e826b04d45088a13064104d649a81350b1a078a09ac1350876))) (q (q (ReplayFast.packedGroup 6 0x19f441740fb94e61a4a079c037014903a62f1858d0449039e06a871e81bf2cd420480930381032e0ff859080db39a403640c194da10e426f4077966a0aa413a80ff04ca01dc35e40a794da2ae2051ced5089501ce59580a901ce04ca036c6690eb101961ff8638804f223c013402b966a3ad407940279676009c3d2802b167a0bdc359826f00ba16b419a8b2b0d6621d4599833d0a26106c59a80890976014c39285d706ce100c182830b015204241ca402b911e01940368b3b0d6616b4094802b166e1b4422081a3166501b6595802705ee131459c4065804e2cec35985ad000616bc59c81a505ee044c59b8acf070e10d453f4027911e01b40138b3700572cf4567873b0d6621d42348129044e141c32d886d1026201a013cb3b00da2cf435987a504de017419a84690252009c2a385071672094c06f40278f4a01b459e86b30252017423480730182029c32c89b911ca0cd41bb8b3505522cec2d6826f00560da406f8b390b0225dc03284dd004e10f2032cb3b09ee0aa410784768057239432c8b3b09ee2cd4154826f01d2160405180650196135426e802b0112054407f40e996762cac2758b3881bf13dc219850d01f62872065c61d08ee136433a83bc81832cec27b8b2b0b5a09bc09882b1015e21b42378b390866143407d84e8814f2cec35985ad0a362cca013c027134901ce20e863e80db223c1bb86b30f4a09bc43a805d041a2cdc39d806d13aa1864541843f01be176c4dd8229036603a448a406d841a3cbc59d86b30b5a1e946ad800b1a92336409085970f0a2b1c7b18377166a0f9475a826f00ba398403980a7029a000c77885db1f1e373c19a8ec900da123406083a90d2a2a2c3368e690a9219a43ac87b11daa07c4774837d090a1f6c06587c30e9105363598073041a2cec2d687a506ee0b5459c8b3711221a8c2f78f410d6639847978d5b1a9233640908597158e3d8c59a83e51d6a373c19a846907963e3c060800b1de2176c4dd81b31d923a3473b82b281d3186415588c30b86196c36980e91219030659a836714da35bc14482830afe1dec20187810546026a039cb3b0d6616b43d28b2b06ee2cd41b3826f00ba239415385b90b760cd4039841b166501ce59984a70a260bac0ee85d70a5a1c94054830500e604ca036c37b0b7616e4595836701820f841ee81dd080207642678185029a01b2153cb3b0d6616b416a8b39041a2cdc6a48b2b06ee017419a84690eda221c448885b07963e3c2148441072e0fec3038afb0c7e0a9c4c0848902390fee75a8e610016336409085970f0a373c24683a9151618f42a48b3b0b5a0b547788f2f1ec62cd41f28ec90f6207c4265837d1dd20fec76a4429866a2cec2e78b3287f72ccc73b834d15890f2e567812914fd01ce0398394872f20a441182a685ab2cec2238670841b2cec35985ad167610ec0d18b32836706cc106851d05a90dde59d809116650cf65998b2b083614f40548897067a04ca1a9c50d12750cf607383fa81f71d041de40e981d203ea084c07302110cee59e859b088e15aa10ccb3d14060862153c72b056a25ea13acb35055215e41cb4227967a086437781cf929a1fca0b7cb330596106c0b740f183ee135a06fc9d50d6609bc02e809f08521b7406f80f10dc204620e0cb35055215e41c741738fe227020b5c70d1679036e0b4816b039d00be49a8ac0801f10ec2238523166d001e0508007166e075c5948564800f02840d68b2d1ab2001c0eb83810d0d001e0d68b2d01421a1c597868d005200b40038eb30bed001e0d68b2d06ee2cbc15382750bf207dc7b1888d014210ac7c7874d1de21a3443c8b29005200b459582590f2233646e78d4905161a742ba85bd151635640058785065e089c1ea866d1cd619a439f8d911e622cdc017800f165a2cbc446842b1f1e369443c8b29028e330c6e78d4905161a742ba85bd151635640058785065e089c1ea866d1cd619a439f86cb00361fdc26480070d2e172a007c0db001e2afc28a862d02e61f040f8833b1de22bec0e085ca86773b2448e41c183820d4a007cf631de2003a153cef1165e1a3443c8b29005200b42fc8b2b04b2373c0d68b2d1a920a2c34e85750b7a2a2c6ac800b0f0a0cbc050822707aa19b473586690e7e2cdc13a857b06ee10ec017888d08563e3c27685bb0b72134c26d8b171ec60a9c759800e854f2ca41b387e3067a0a9a007cb2b0022003c006835907960cea346c1ad165a1fd2153cb37076e265c15384bf08f50f2e31583cb119117e60d689b51659172e008800f001a29941ac88f6844f2cbc1818ac71986089c66c45bd8fce26d46c84591957e0d321eac6cb14da1b2c6e789b507a915062de896888973ba40f8837d0b210f566c8869e827304e406543818d96373c6a489b50c650dde59c8011001e0034050868d06b22caa13ac1ad165a09d43fa405f9506017c4518541047d09d60d68b2d005a00a40508275001a003c0088b3d0d0e2cac1bb8b2f0bed0dde59a89350e1e0d6459c4275805200b412c8b2f10f22cf40d68b2d01421a1c595878f165200bc008800f04a2003459b8b330f0e244c50f810b0f263ad449a83770702112c1ac862b04ea106c4468b390b9629e450985f907a91e4e59788790f0e3bc443981ad165a028434387931b9e36446a4828b0d3a36643658d5919860c0c34f85750fce) (ReplayFast.packedGroup 6 0x2cf207cc205166d028e39b80a281eb11e459b40e9858e2ce206fc1f902e102b6056855881a30ba418c40cb8d8e119a05bc0cb166502b617f84de81271eec3ca407d8a921f0202ac6c1111e1b8a01bc59504da0b7a015c9b500e6045c01588730e7610fc039809300c62cec5998513006e1d2c02d84450c0e0c8436685ad083a0154133820e80ab01cc01588730e7610fc049874b167600dc031822d0c0e0c8436689eb0b5a195c3418b3300b62bec2898a8303ea067c37a807d015a015411f88dd12e60af2056c1d50802064c137882a81272ccc01b8b3b1672030c04685b280ab185c43f402b967600ac01b8b3300b62ce41758388808302dc274403782122caa015cb3300560344039886b167a024459a844f0812289c22382eb0a2600dc3b48735143a04f402d82eb060a16a201bc07301222cd4204873b10e6016c175851310d62cf40208055015a01cc4358b3d01222cd4227840910e6016c513844705d6144c0d58153076a13bc4da839b006e024c06f826f01d202dc168899d0b7616e42d68a3f014a04640c381d103be265c165858e81d32bec39d8873036a03a45308a4303b620ec07f404186a6042412587ad016e26d4137804101120ca413140ad80e621ac59e8091166a113c05683b5136a0642068c109165500ae599815500561d2c0398afb00b6051c0488b351d6a352414588731e820d34175851310d63e3c59e85ef1cc20d947788f63022a2ecc08480c501a213a40d18dcf07be336405b8f2f0aea17c410683a9151618f42a480f500e61b142f986830ffa1bd207ac81f045a237c07a86b31986061434a8e6900da03e43e18ebc81eb373c6a4828b0aea0ea45458da510e61fd46ad873b1e8217bc2078721032609bc395881b0e6603d45368cc30d2a2a64734806d03790456599807315f6016c5138091166a102439d887305d6144c4358b3d09c61a3c28d8115088204cc304820d012603a4530813703b503a60748702805735241458b3302a60f7c2ba89b51ab6336443984ef04de1d2c0398155144e024459a886b167a06ac1cd8dcf0c42016c0a384091d6a3d041a682eb1f1e17bc73083651de23d8c01584d30f5a1c7c0eb899d0642330c000818502320ed438b813f015a037c54581e11b4a1a54797863d153239a40368549037900ae7b18d4905162ccc0a983df0aea33640aa8a2701222cd4039886b167a06ac1cd8dcf0c42051c75a8f411f1e17bc73083651de208a4797814d07522a2c31e854903ae330c0c286951cd201b43e1802a837b19ac241414d944e2cd4056814c82ab0424595413d966a16e42dd8367027a02bc0de413d845604f42bf8154837b2cd4049884f06de14cc1c7414d966a10241cd824882872bac39441299652273c2e240f5829e184c2b387d10715034666c8987158e1acc2a58d5a80e721cc23e81e9166a21cc0a180d100e62cec59580f5018a05345678a27090e04a42ce8b3a8253089c0de850d0b5a04a440a84e2837b1b1428387f30405053603981e9166e159207acb3b01a2000c4398143018a081c567822701ea110440a894d040503d65958207037a2cec03980d1028607a459a89b5013a088400180c5159e089c2d3814d144e143407a823301a2081c5678b3b029a000c06282270b4e050c0c388f51665080e4a5868b109a208437b41bd80e607a459a84091676289c0a182b90416080c10481d3037a1d82110c4871656013c51f89fb1606139207ac8f10eca03d2103c07303d2159459b41e996760244599418d84660b0c1ec4167815e25720a6c00304e9050e0b380d1167201cc59d80c5070e053459b8143026a10ec2d683d31665059e59c8b3b01a2000c039814384ea2cdc57986290ac904f628681ab031a059a068c0d1111e1b043714137944e2cd41b3851305d6016c20d83830b9e139c22982250c1213ec27980370a8a14e404980af044209fc1f083dd0279034659d8b3d00e62cac51380d102862cd4046813682872cec0488b32826f2cf430483670afe200c2a78a5103f20bbc404829d074e296a068c109167601cc4398143166a102459e83671656289c5d9857f045e0a040468207013a1544115827f02e20e8c1d68403076e013c09b80d1112d042644785728183105413840739652030459d807309d62ce2060c1e7165501ce0398b3281471d142e34073936a2cec2898b290d6601cc59e81290316151c59b86d108821782039c2a7166e2ca435983cb1f1e17bc39d8f2f1676024459a836707ca3ad4660835b0ade356c13285750f0a144c43a8dcf1d9216b429a82e103ce0d541378b2b19b2016c20d85670112352418180c105d61c9427d80731cc207a438b848d1e822a2c31e85490f62028c2cf823102121b6a051cf631676024459a83e51d6a3b2434a8ef1014507a6175859b0d6a16da039c0b716521acc43a845d095a17a418f809f00e607a44a342b185a62caa153cb3b0876144c59486b30b5a1782129c7c90e66094a149cdbb108e36e213acb3d15e60862132cd4905fd094e47581e0845f2cd40fc839b0e0908a606f83c083eb274c0fa415d85060572112ca27052505660ac8520841f08bc44b420d8cfa20f437a41d99a921f243ad41cd827607320d9c5171d79028e03680a2830b352426f41518df211040d1414d886a2b3c53f4133944e1bb2098c0270a6904262dd841881ff)) (q (ReplayFast.packedGroup 6 0x2cec175834d1cee04442f78f2f1d92071c44c8ef11a92373c2de830315160c3c19786df056222a410642c9966e2cec14882c9088e0b445688500862b2ca430981a90da90c3e05b8abf05be25d46c8830f1cc1071e59980511609036e59486b3139e199406d860f038e1aba0dbcb2910f2184c0db85df109904465948b2b165e21e423e4059966a0d9c2bf8b3b16660bac2898053013617641a282bf0546025425d805902210c2e4f282ba841b07c41be820c84cb0994798400b85e6002a182c3db00150bce057859685d3179c2cb420d93ca077c10641dd93ca083203cc1dd00f10b7e05385410ea217d2157cb2d00b6231c24a82ae85ab169c579832485673b241f28b33069a0a9a004c9eb001105b64f280fb02d906ce23681b2853f110c1b8829e85330a6445882b285a712647a088b2841f0aec0b8820e841b0aec0b8820c85831f54454818506fa0b0417e42c787ca0a62126c8a3049a08fa161c0a703550b064f282bb02a906261b8818882db0a1c1be416982d205b215ecf5d06f106467ad819082e33d6c0b842bb9eb60de215cce6b0cd106167b18184833f3d8c0cf41d195ce0742159c67303a10ac62a481d0854f2b9c3d842998ce61f02147ca731d7d0a0612c871e840b1d8c59941db840a2cba02ac1db0575004e02a8b2e801b004c006427b8d6209ea0bfc17f165d09ee306858304f50926140822c83032ce42238b3308c6031c285828f06b1053e59a814f10f21da4124818085230a445948b2f111a1da43794295803e006c59c81870efd0a4659c8b2d02de2ca4595872c829b21440a642879d920f9445442818e8e164a13fcb3d04fe1be20bec17d167909fe5fe86ee84eb1ae459e427180b61bd2136cec907ca0a52133cb2f111a14d2132c1731e5d098e1f2895484a7169c574424b951e0c9a124c7b3058108c659589ed10d108864ab8220845336446a48da509fe1c2414341ef96660a44119415182a22cbc59486a710f2223c390415182a207bc0b78b2a844f193459942258c160d0c11940ad9b22352417f8d99015a0c54112420590f2081459d422592d2255c6c8869f12d20886425825282a32ccc59b8151167a07bc5948b2f10f21acc59d820585d613dc28987250e3d026e1b3809a82a32ca459b81ef16662ce45798205165e1acc0eb85d30ede188421a81508417062c0d14205840a000c59d4205966e07bc599811396760bac08941ef965e2cb40bf8b2880ef3cc47b180771de2257a0f4c1a10369076e27b82eb054a0d14195416d82da11ba0e4ce7712e906ae54d86250c2903fe3b480fe83030f0c0c0417f8ed2075a0beca030da105ce24c81ee82672ca45968b2f0ed2075a08cc007084104261ad869c81e70d2c4d440a588e60292062c0f7136d02be6a482fe814b11c433c402b967600ac0488b3280ef3cc40ed8b3680d715e43ce406784de1bda015c02b166e01cc03381331675019e033887300562cdc59d81e91666144c2f0406780ce01dc039802b166e2ccc59d85130266031403585ad0bc101ae4a086c500d501de59985f100e600ac59b8b3b1666144c09980f3014a1784033807315ea250459d80030dde243c595813f018a2ccc43980a10b5a13bc03b80e70d8a09bc000817d045a02d40e487ff105d02960158b3716762ccc039813307a6029459d80af166903ce033807312822cd40158b3709f22ce45998b3b084902be0d681ab0ec102960398b3916762ccc289802b166e04cc4398b350416029403b85e0814b019c0398b3b12822cd40158b3709f22ce4599842480ef13bc13780f280d704d425e406782122cf40158b37167610ec59a85791666144c0338409004a0bac03b836f06da0ed42f0406780562cdc5998b3b00ce01ac59e843b034501ae20e8b2b1666016c59d802b166e2cd443981ad035602840738933015e12ca033c073167a00ac59b8b3510e6019c035826f0dee1b8c062876d0d8a1734303817306ce12e2035cb3300ce2cac09f805b00d61c8c08c406b80ce21cc59e8b3b166601ac595813f0042007c00c805b0a2600ac59b843b166a01cc05282a10c85029606288730232250c49f8607109a097407380a504561b6418b41198d9a035408c406b965604fc0158b37166a15e40d681ab014213bc1cd80e704de05f403580f38356008400f8019165603cc1da4067967a2cd41b38b3316762cf40158b37087621cc033826f09de068a033cb3316762cf40158b370876019c0d18b3b10e602843d684e480cf2cec59e89b516562ccc02d851300562cdc59a857902fe00ac59a8b37167a15e459d8b331656016c0398205167621cc05087ad035606b40158b3716662cd425980670561081611084b482ff02240bf823283b7076c469861b02aa081417142219656106c1e68896841f0554171420d82aa0bf2105c2f311d10826768875d14cd081e6a48120840b1244101c7d903be12647a041f59e6a076a0f4c6210531078619987d683bf12143eb41db890a3d320eaced71dd5074676a87c4837b3b5477541b58ade1e12005c00b0f09067e7c6865483233e343bc418d9f1a1dc20c2cf8f0ca905c67c7877882ab3e3c3b84153813e1b920a6c18d1671003e220800e808b0d54597400d801a0112032c065167904f64c5849a826f10dc59741338876172208ac351069d03fe2578b2e81b7036c59440f181e2) (ReplayFast.packedGroup 6 0x2ccc57985a700f6004c595811316762ce4165841b052202341758b390c56090c217845100e9044e579840b1671030e05c81e28103181446586bb165501ee5798b3915ea0b2c2d3807b04b21fd40098b3b165a2cac001844701860bd4054841b155d01ee579829104ca2ce457a82cb0b4e2cec2858465088e01ec0898b3b0006157c29d86b705d602042b8802d0761044e3d5841b00262caa03dcaf316722bd4148826505962ab42d3811b0abe044c03d411b95e62ce457a82cb0b4e1eac20d80131655044e1b3853b166a22bc0bd876b07ad01ee064807b0a761d4a015c02b165d0446096816102350106515814e804f2ccc597802716520104331826104162cec175800b166a26444e7892b025211fc18d8601089a16341558905166e10ec16d40279652099c020800b16760a445948b2d0a26009c02d81131676082c088800301e1044e57d883d0cfa062c37a4027833a065c0cd8b290d66002c118802700162ca459589ed04450446594826700822ca4359800b16760a4459685130222002c596820b02260a4459b886b01e22cea088cafb107a04c433e818b04e1011655f8a67048901065948b3b00822cd40488b2d05a1010659486b310ea01043b487268083082c59d8285023a2ecc59486b310ea0bac0058291165a144c57d86e703ae076c0f389e1109a062c0228b37165609bc49f88df140a01042b381930222206c39585e3055e07ac20e89b6823b2ca435988751676047459a8091165a1da4393411d823a1da459488750d661c9a08ec2c704162cec1428b290d662cb40898219166e2cec5968b290d6621d40c5852516522cb459d818b00161b9c1488afb0416111c220805b0a262784249840f04de047446f84a704f2122c0888818858f2ca459586b310ea0b1c595820b1676002c148843b166e21ac16980f115690b4e5948b2d0d6604c2163c2190c8a2cb210ccb3b05d61c02098c00b165627b4098420b967a0b1c596829100162bc410c8b3716762ca42df820a858f0b4459442bd85760b4c15e4245858e098c12242d18c922cba167ca6905810b2673b80b6858303ec1a641d191520df44f282bb02aa0b8c0b887d503e20d340e842b58b76143c2cc42b384b21bda132cb2f005626d459641bd850e06f20d8cb2d00e6226454781b0848b07c41be87d513ca061412240598faa067c4f2805905c5094e0038034848b0aec0aa82e2841f373c17485bd15162afc73b8974837b3b240de40779da2003c2f78076841b29a4104c34d14cd03460688b3a8237046c5a3410d8d8216c430f810c8403242401c41e9828200fc1a58a3883130bbc0c441dd8f761cf20deceb300da22dc75981bd0411076656382de83ab041433d41bf815214443aa41a58c2e1c4a0bec50b0596232a0b6c9550f1a07520b2c4271675057666b8d49158e076466b8b2b14d605742244163920e240c4e0413180162ca409882e48223184c43f40d18876105a039cb2d1dba3b7c31d86e90ca6269c4d08a8d15a5002e0058b3d05222ca40a8817d129a252c249405985760632029c2bb057a0994459400b9d9233041ad8b3b05222ca40058bb300062cbc6e78ef100a601cc6c88151034217bc02c8b351d6a0f940788da502fe075c6ad8621015e1f9c216888315162ccc73b86df05d6068c1278d491e5e0c0c0f880db016e22a41be81df030a0b8c0aa82bb13ca3d0426280131655016659d8b2f00a60244599400f9da207541be800e80a72ca40bf8b2c801f0d8c0ab81e1154e083a005c00b1666044c5948b2d165e1acc44684e080173b24660835b16760a445948b371e5e17bc00581fb03f207dc1de8b2f1b9e3694359800f00e636440d081e900a62cd475a83e5166639dc02c834d05061fdc31b8a8b065e1b7c1278879026e35246ad82ff0606220c06d8a6b016e1d7c4548a69060e299c13681df01a2111c2ae8f4103b9036e4b4870705bd0346068837480a72cbc007841f1665003e5948b2f0d662cb444684e080172cec088800b166a15fc0078b3312f60bac20d8513057e014c04d801f165e2ca43598b3b16660bac298818b13f614f2007cb29165a2cbc298400b96762ccc0058091165d002e59489cf166e2cec1488b2d0e9a003c2bf836705aa2cbc359834910f222343b480f1067615a418a8441001614542638665037e183a005cb330222003c1b38b3b0afe0a4459b83491de20cec7a08cc102120bcc07887751b4a002c20d82eb069a39dc2f78f2f0486071c4f88dcf0e222a2c6c8832f0dbe220c4b481ff056607c43ea818505fa025c0aa875f057629a40b6400f85222cb43a68b29139e2cdc59d8b2f0d661d2c43c888d0ed2036c18a820d0a2a0b3c230823f02c60dcc49c816515a2110400786090402236412886010cba09220b2cb3705221d2c06d823f119a206c59489cf02ca17ec32e881f034a24a20b1cb2d165e2234148874d0ed2083428a8b370e96036c59486b310f20c54167823f0bda044459980611676143c28282c91e82206c1a48eb31982002c179810908360bac73b85ef1e5e3b240b184410ad2215c1ab85771b4a1dd415a8dcf0e220cfc5458d91048a0cbc36f88831de2093c4b481f1016e0b020b1cb3b0522222c1298162841b2ccc59b8b2f05221d2c06d8b2d0e9a2ca43598879111a1da418a82c91e820d247598cc11ab2002c17986cb0212)))) (q (q (ReplayFast.packedGroup 6 0x25040a8829116522ccc175841b005e016c2898091031629fc59a80890b1a02ac077809a821f00bc59985130836016c355410d835e128a017cb2f165a1da40178151166e10ec59680030b562cac04684f7111a10ac59c818916660d641758465010a23f205ac88d0c9620c459c80b5079d00be0178b3506ce0434596876700062cbc3b4810f00262ce40748b2b0afe111c2cd8321011a15b400081f906b1033e59980d50646033a087cb2f111a04d4371410d965a2ca42988b2e805f2cbc59687690ece00bc505832101d100be5668005005d037606e821281ef0e1425d40e9965e223417d402784ca009a067c2eb0a16155c1138201085d00e6460803881870e9c1cc40c190f2175205fc1f3078d02f60a0812281772cb43658d591a92010c6e886c10d662cac66c8cc3028e0efa021cb2d0d963524145869d1ab2031416f8cd90c8e0c0a01ccb3700720dfc0214047965a2c5402340b98032007c01088768163336410340ab9666144c34c40a7966a0e6c367408b968e11d41af80c0808713dc02140879666106c16640818d4225545338ab7116e22fc730407b908608d2037c0a70235019659b80c302ee03d202cc7570a0500de59e8005126a09fa014c059006e00a459685fd111a26d437187f512261b1412c87f300dd016601b8441167600a4596888d00b21ddc17d86f30dee17f43628b2904b20ffc3f9809d16722cdc28584ab0b1226d401d845880b300dc0148b2d111a016403d8a1114260c843714059806e110459d8029165a2234002805900ca284450983210ed20bea032cb390a1615c42b185fd00ca019c4da8b3b1672142c04e8037088206bc01d845880f7001401b8b3b000600a459685fd00e22cdc0bb80650882223400f801b16720a4404e80670f0613c427a84ab136a004c37185310076084459580d5116a0904123815f080a043a038c7f3129a09fa033c2590fe901962c685890dde073c59b405985220bac1d2403780522cb402c8029165a1da40148b2d0bfa099404e8005019e223437b8259134606bc01d80370df210d43a3882d02f208443cd814480b314c45944037885600da01dc08b010e0842014c02b00522cea01bc55d0a9a22d2015c02b004d00a628980131656016c058851300262cac02d809d00b215fc00180290a26016c06a80648053019435981351672061c22380370076096412b82550fea00a42a6808100cd00a659c8447030e15fc28980e9034e02e405f84b709620a3405585eb080a248c0148a50807706bc01d88b480b3027428980131656016c02c80d500f600142c68589019e01343778b370882283459c8435030e17f422c80bd13f619da02cc09d0a26004c595805b000a016405d8059013a004c002804d00e102ee59c818700f616142c380cf088209f422c85a1096227ec0e240b19652062c044c6b30a6227ec0444081816202ec2f54067946a19dc310806680f7144c02d806593f6019444686e280e3144c595805b083627ec44b8a7900cb01c404486210501016636286c700b209d42378065101601ea02cc0050d8a1b1c35980131656016c59c8081128224d421a85a51b4a106c14a8b370fe61bf402c8e6105d618d418485b680b3007c1f28ec91d6a364466c84230342081c3f381b50fee220c54d832f0c7a093c59582830ece373c02c40819672061c0028513003e006c13f84c1166d01ee3a58b37042901be59b8589134501362c4804d019d00ee297854d13450016002807b01ee2cdc3e78b3501022bcc57a85a7167600ec0098b2a80772ce4599850b0596106c0df806f0c56232c01d855b00ea2a7c25040f781022bcc2d380f7165a2cec597888d16722ccc165850b0ed210cc03f86870dee0bec595825906461baa07bc08115e62ce42628013165503160908b2d1ab21b2c0ec408196662cec175406f8836059a002c005167500760378528800b2ccc17585a715e611045548005165e2ccc03f8b390a160b2c00e8b3316720b2c4bd801316550076596888d00662cbc06a8b3313f21acc1c2831106260c3447782b3135500165998af316720b2c0028b2d12f6004c5954005806602040fe8b3305d6169c579844100fe2ce4285800505960a4400e8a0d03962cdc27b8b2f13ea035444686f704b20c8c1198385038e00fc302810d1655020657982910b4e2ccc220807f1672142c0028aa9059602045068a0b003a00ca040cb370aca00cc04085e1165e028444688d50645020659982eb0466015401d89d10e3100ce597888d0dc500761908b2e800b2aa42208af316722ccc16585a7003a008c0108005068a2cec28582eb0aae00cc040860516562cdc3f986bf136d00165798b33167200142858b3a800b2ccc1a281fd05ee031459680050042008c00e844115e62ce416585a7092e00cc302822703de064c59b8b2b00ba283407b889f0bfe1a9433f88890e5d0316554844115e62ce459982cb0b4e14642c585e5020a2cdc5068a0b1676031417b88cb00262caa062c10516661464165855705d62cac30280c4802b06843f38637002a193a094ccd71656364416f896905ce047614983fc8237364454d82210355044e6c8842303421bec3f38d59165a35243658ac7058501661488b2d005636446ad83db19b2179c3f38a8b028e330c056806d050e3d0c00d829515123524797863303660c1c136805880f7) (q (ReplayFast.packedGroup 6 0x2440058147111a03fc66180ad03fe025c3af819314d20a643b4843b003a006c00381730af63b2477887f50c9621bc43d836b03620274006401d9672166c03f4019803a2ccc59d86f1111a1da40488b3300a2006400580f703d214540ee401d80062ccc20d806b004e002c046857b1676001c02481f900ce00fc09f80a9003a199c5288ad50762169c162847301ae02d201fcb3b166601242b181f90836002c0468233007e015c52f404996662cec378841b087615ec0af8049111a03fc5998027053e0224033404984660afc02481750096017402d888d16662cec23085150d01012e07586ff020a120426684d1066d0126599841b0016023436c803f00ae297a01fcad5053608aa00ec0d304bd000e599841b00d62cec21d80270af6002c0fb823702d6053c0ce85b9007e2cec013816b0b7210ec19c8b33033a031c2bd814f03ee05040058237083601ac0468007119e272c0248b3b1b9e009c6c88cd9084606840058b330be21bec3f38a8b031607dc21d81411d66031c0c0859f0af608dc20d8e77011a051c7648ef101aa1acc3018cc3146602b412780b702b20df40018b330836002c1ac82cb0a1602fc0c7801d0449000e7a08003038a0632024c06905d6022c02482330456014405f81ed022a087c2e084db146d00fe27b82eb074200fc11983f5093e0fa41f88255073a270a01fc2eb09ee009c2bd823703ee001c00c8603007e0d2c02580a501b9022e59d8b33033a02cc2cf802703ee106c00582bf036e0f4408183ef07da27e438e8505037d0036759800c80d71b0444a86e280cb05f4599400796762ccc597800716561b040358b2d112a1b8a012c8950ae5001e59b829f011616ec27b802702a209dc21d8025166a001c2bd808d034e106c12d8a51091e05d42e880f900ca0e1407a85eb013e0aac1528149076e08cc02881e90256033423a8b4700aa259c1f589cb0e3a24e40b083a70dfd022e59b815f03f62ccc14f811880d7009459a8b2f01222cca012cb37167610ec0a8809d0af613dc204802505522ccc17580f31319001e0a88007002609643fa8b2d00d607e40fd8b37167610ec5b2825504ae15ec0458b351666158c29b82f506ea06ac050839b02460a84073839101da04441a3409382da098c59a408b965e2cec0488b3280d72cbc59d82590fea2cb40358091166501ae0a88007166e155410a400782a22cbc59d8b3305d6001c07080e501aa009c59b843b0af6019427b825900d6022c0358b3302a22cbc59d800701aa2cdc29f821501222cb43b48412811705843918069070a015419682a9054a2cd4119809103aa272c5968b2b13721da40f489031202024a035cb37167610ec09a4007966e001c14f8b32801b06340074007966e054459d843b0af613dc5b2825504ae001c12c800d03aa2cca006c1511b9e009c6c88d49051606840ae8cc305fe1f9c545842d166e2cbc59d843b0af6019427b8b6504aa3cc47788b2b19b2051c056866d01160edc0af800d0b762ccc04882eb034e106c5968d59038a01ac11586cb1d6605d407c82c900fa03d42f580e303e2052473081b302da0df40838da5017a27c415b81d8800f2cd410a840909520aa44ef836f02ea0e3411583bd025e001c01e832d023e049c5a385bb01a107565978b3b0122191459640bd817a07a40958474820f180c11c406b82a22cdc15480f300d5022e5958b3702a22cec27b843b054a11ec25f81070986095412b815f0b76022a0aecb2f16762ccc048817f165901d62508075023b07541a040fd9b4a36440ae811c81d703ac07e86fe823b335c595875f023a08a20ecc80d1e622cdc0fa8203057a01da09bc259026d075e6d282d883a308445c5821a839f106c3a140b983ee02e20accec9146622a2047c0fb053101f615888b100f901ae59b82a9081202742bf80f90736023c1dc806a81bb039406e40c99182056406441cb86fa06120e2cb2d1ab20e020aacf2f03ea0aec0aa41bf813e2b220dbc41507ce0f5a0c2cf4116722cdc79785ef0309067e1be877d1e622cdc59c8f43093206120c8ceb5166a0f9403e4167860610c456340db9a920bfc18180da80c3106c37880610aa503de59982eb01ed046659d8b3702be059c0fc8118830b1f54185807681b7220c06d41718bce083a067c6b3019d029e01186a8813706dc0a84017966a15fc04d40118022005c053415582aa05c40c8407782aa06140cf40038efa000c03b4129815e04a20d7c769049106ae4308b3a80cb01940a840bd817a2ca207fc0ff165d01362bf804d1679069e1298150833b09ac15a419b84122cca0c9c2cf166506361068b3280df3644037418b885a1b7a062cd49018905560aa82e280572cb4015830083132cb40158d9107b505560c6800302a900a60148b3c80e301c459e4005800a2cf20c3c00303a101160018044801f000c0074185800606120b8c00302e103c600180f082f7000c1cf417780060be20b5c0030d91059e001816a82c3000c25a415f800613b20a7c00306b9051600185508283000c284413580061e22098c0030ad104b63618b3c8247000c401411b92962cf2087c94d1679042649a8b3c81df2cb408486fb1986336435683f68007000c59d4089891e1042017c2ab08e6249a001c0031656004a001c10f005e2ccc28980030112023451383b50c12138a044cb2f0016) (ReplayFast.packedGroup 6 0x1acc6618b33167602445948147001e3524089803b1b220a2c0d081b51ab2193c3f3832f0dbe01f400689b30d8a1b1c3b4804b000215f45958eb3004e33643658e770d66330c5998b3b01222ca40a3800f1a92044c01d8d91051606840da8d590c9e1f9c19786df00fa00344d989e713d6111c0038a830ed20ab449583f9003a00044d989e713d61b14363800715061da415688cf13960104476878b043a245200ec7990dae0964546801d019d012e025857d16562ccc59d809105d621543a7805d0711012e0208798809327040b185cd0e62117c3cb82590f760c8c0ca81e9003a089a023c5db137a249448188f907f21e5c39880250459010e003887b0b45010600380010e6227ac54188cf125617741788a1b13021ce201dc007000224ac01d804116522cec27b8b3305d600fc59c850b12760a7c0468465010a0d62020c0010afa2caa01fc001000e018c3b4874b06420bb201dca830ed20104060400d9de23cbc0f88185001a0df2017c00108d6006e00d8006803f373c6a48cd902421b2c0138d9105be05fc4c3401b8e96140a00ccaa70fb2014c03b400d803e006c59c8dcf1cc22ccc1a68e7700320a2c6ac80271b22031436587690d3a0c3c66c8303113e003200dce7712ea006c55f401f9666024c01d801f069a2cec378802e8077007c1a68a671672356473b88b7031a398401d86c1038900ee00388cf1396000457d888d16761bc4495802700761a0c2358153106e07dc0788137047a074410b81790b1a1904178890112e6270201dc001000e0e043a58058806339dc534402f8126299c00380011cee22dc73082970d662ce4495887915061d2c04085cd04f6140a00fc28b1ab2009c6c88dcf0d3a223402183d50606330c270401b869a2cca00cce77016d003666185430a3e001c3a5876915061d5c40f81cd07c60932000cb2f03762cec59982eb069a1da4365800d05961bc444680011e5e002c7648007004e364477880d50d661b0400c8cc3165633640588b351d660d6c20d80910342356447981b50fce1c2c3db87bb0f6601bc0f485ed065e103400d8e610c7a093c0f883d502e2071445481b306fa3b440ef815702a9006e36386c11656002c3b4841b1676223417586f10596024447987bb03d2006c04686c50d660354285859b088e001c03088cb0c560c24189830d05ae248c12e813f0642173403a8a05149a207200dc41b1676142c2cd8447000e24e409d81cf0e96053200ccb330d822cac20d86b3001a2cec28582cb0b36111c00580270afe02741b3817709fa158c0338019076e21c401887e2803300ec086400d801a2cca007cd591a92044c16e80b6801b009c6c8801f1ab20f6c0008f2f1de200340f88b390ed21b2c4468b3b0016373c0bf80ef19861f9c545818506fa00bc77880011e5e00340f88b39000e1d2c3b48025030a0df46e780271b22007c6ac83db01de1f9c545817f19861b2c3a6888d00163b240a380190d82336438580ad001e330c0058147004e373c66c80ad050e071415c8e770325003e59a8eb31cee02dc00788a91cc2006c54185cd1396185c0dc883e805f2cac66b824b07ee39dc437887b005e03c41438da5110604a40ff80fd032500be73b8ec9004e364459a8eb300e622a406280b6803f223400f8cd90d821b8a012c6c505d9007e0138d910846068400f8b3b01222cd41f28eb5000e2ce42f78f4100023cbc0058ec91de239dc012888d0d821b8a012cb2b028e373c0bf8cc3016202b43f38a8b03fe02dc0c3400d9d92003459a8eb507ca093c00fcdcf02fe330c0138d9106b6068434d818a801b007c59d800d0d820d82006ccd9001a00fa00fc88d003e336436086e2803f2cec048876916722234003801f004a00bc012801f1cc22cec00682eb069a009c6c8809107b61f9c3b48b390e9a22340058ec9008e3b2428a8e77038e226415389751b9e2a2a023c62d0e7a17b43dd824f054e07a475984a501e236944418a9b039100be595824b1cee00bc76e8edf0dd218ec2f689a71342028c023881700e500fe0138d9107b6373c0c5402f9cc20d340138ec9054e044c4ba4025803e398459d800d069a009c6c8809107b61f9c3b48b390e9a22340d48e7719de373c0bf8a8b198625d405688b7011d007e59d834d0122001c59c874b0ed21d3444689cb1506007c30b81b9107e23e419086e2803f001c3b486cb167222340008b3b00163b2400d824f054e3acc2bf809d01e210246d280a70dc6009c04e8d591b221acc3608a3f19862cac6a48113017627c40a3866f0571006e54188cf0e9a1ba42f68a630e6e18b43d987150c822a34547807a80331da4176400f92ea364416f85910379003604886fa80030004595802480070bac27b843b004e15ec0038237067202e402a83850fe2101c0528679137a079401789ef13d209cc11a400180161594001888d0032001c59d843b166600743a5800d00023d040358cd90846009c6c881a1036a36943fb86371b9e2a2c19786df1cee0244005814701fe330c05681ff012e1d7c0c98a69053235643b48283003605cc7648ef10fea21bc43d8d4903620814007828f0699000600f801b1666002c0468b3b08760b2c30588db03060d6400083210dc50036033859b1e82169c0358cd90846009c6c881a1036a000c6d280190fee18dc59d8dcf15160cbc36f8e771666))) (q (q (ReplayFast.packedGroup 6 0x2cbc59d80f11b4a16d400c8a9b065e15fc1b381611b9e25a433681f903f6007400380110bde002475a80031e5e2cb47788021083a2ccc73b85b30a26016c0ff8f410d562944128801b1cc20d3445b80448043007c0068b3506ce001c59780110e9600244e080210fe208b440f87e511be209a010cb2f0d8e26da00fcb3b001a2cd42bf836700120ebc0b083ab003a00045968b330ac6021a00ecb2f16561b0444786e28023003459a8291165e2cec0008b2d1672004400e86c11656289c2ce401d96762ce4148800d002200740008b2d166a289c2ce401d965e2cac44786e280332cec0008b2d001e02ac4f84015805e18c2004c00d166a002c204800d166a002c04e8367001e15fc59d8001165a074c486839304ee004400a8e61063a0c2400c83f3144e023406f800904660edc2dd804f00f100665958b2f111e15ca00acb2f0042000c7978ef1001a2cd41f28ec91d6a009c6c880010312356c00c8cc3015e373c2168b3b01e23694007835b002a2a2c31e824f03e22cb40058011144e00742ce806d003d0086595888f0ae5007e14381ca803b003459a8b3b004e03c46d28d910002356c00c8cc31b9e036a00ccb2f0d6600640008b2d001a2cd42bf8b3b06ce002c008809d0726074c00783f308aa07e406f817b028a08cc1d1804f00262284371401980262caa007c00d001e002c59a83670afe197c151400f801e2cbc342888f0d8200840118b3b00022cb459985130c4e03da007c02300422cec0008b2d16562ccc289805b01ed00365978001165a2cec0488b3280132cec304800b0afe02741b38409024604c40fc8a51077a0a74061880880072cbc0018b290d66000459681db1665000e5998003166a009c04e8009167610ec2bd84f7055208bc1758409038203cc01e839a80132ccc59d8001165a06b421d81a2800700045968b3307662cba000cb2f00022cac36080328003000c0008b3b1666024459740038012000459d8002801305fc5944003944e08bc01a400182662cbc0008b350022027400e803480032ccc3b480091676000c223800100320bac285852b08ae166c165856100fe106c1c4811d024a0322004c01900021a1459d80190b62000c44a87690a860034000892b0d8227b44de89cd138a002400387b30f721ed409e8623046a149c0208142801b0eec02e83888007006459c864500021b0443780270ed2115c0078b33069a398400f8dcf1b220f6c6a4828b0d3a1f9c545866106ca18f401d8b3b04ee39dc01f88b7033a03c407d80031d660032020c001001224ac36089ed137a188c424892b1146188c46e896e807f2ce442e403b800207dc42e40199b9e003c6ac817f1cc2007c0138d9107b6336437d87e715161984599834d1cee22dc07d83650c7a00b400f800f1cc239dc45b8b33069a33640138ef11a921b2c3198a9d051e024c1be8363198600fc597801f001e398473b88b716660d3414786cb16760bac0a38001004e364477886a100763acc00c809d16762ccc223844f003a05da00ccf41030a006427b83a10552055c07980f113e2075a01fceb50077007c0078e611cee22dc599834d051e2cec175802704ee001c778813900323d047a1850b0bde078403b82bb03ea3cbc2bd868902ca16ec0468389053e019402b835914a2036404185ea805b0a640c8401f803e00ec016403d871a05d42f5892d090100ee3608b2e806b2cd404e83671676000459a86310afe00be1d78160805b2cbc44a86e2801f2cbc0078b35167603c401d8b390002010c01f89d3000e003c59a857f15061da4483802d0012271c24e8aeb0082292401a802f007a0f1411f867d109220ba021c03b1672003c0fb802f111a094436384e1045e2ca2020c03b0e9a2ce201fc00f166a000401d8b39167600fc2ed88fb01e200ba01fc00f00762ce459a8b3b0d8e03c4017403d800e2a0c3b4800f166a15fc06586110f3e00b201dc00f166a1da411d803b111a1bdc43c8b290022007459586c1037500ee0078b351676111c0bb4035832e00d2016c38b005a258a00ec76914a2223437b8259003900d654187690332069402f802d82f2056a00ec8790661003e01d803f00022ccc007801d13da2cac1488041006a00b401e85f70fe901060078b3b1666113c2ce403b807e2ce200ec01d1396000449589c11202240c47c80011256001c1c58731064226f200ec0011256272c4e089031202003c599801d013a102401d80430076000449589cb1382003c59d80f10081010e59c844f08be1da4446804314a22cec59c844702ed010e01e8a930215010647c88fb0002001c235874d08b500ee000892b1396270447c80011256001c3988321137900763d980011256272c4e088f9120623fc0038b2905221acc00e8b290d66272c43c81c2803b026c328400d80fa0032007c001000e2a0c3b482ad139624ac02180470002009c6c88d49051606840da8b33167602446ac86cb0c9e1f9c2be8cd902260cbc36f8b2b0076001c54187691d660bac73b89cb12561acc3628b291986051c007807d001a111c2858049000215f45958eb3004e33643658e770d66330c5998b3b01222ca40a3800f1a92044c01d8d91051606840da8d590c9e1f9c19786df00fa00340038a83125626cc00e826902960964067401d8002001c1568a8300860fe42be8b2b1d66009c66c86cb1cee) (ReplayFast.packedGroup 4 0x35643198031167210cc59580d50126066c759858900ce003a00acef1033d004e1608b32801f002c2048038801b002c2b2400180022ce4009816f1655000600f800b000a005c59b80190012001c006801d166a0134426874b001e0a0404e84090132005408080011665007e0098b2a802f2cec00b85650015005e0488b32802b0b843484011802a00942fe801680170544008800a80030004014401d800200da00dc00100e1001600080048033000413f4017800209d200ac00102d100460008116801f0004096400d80021c6a004c0010235001e000810e80070424000c0010006003c013800d1ab636440038b3b001a03c459a40079b4a220c6a4828b0c9e0a2414180168007003459a8367001215fc59d800303f6025400a40038012001c59780110e96000c3038251001a2cd41b3857f1676182400c80090006250c597893f109a001c008874b0642003459a89130e3d006631883ab075e05840fc862f14a1000e00480030792007459d8001165a25ea001c01f001a002459780030d8a1a0c0a98630800700040158189001a2cd45978b3b01e236942da801915360cbc2bf836702c2373c4b4866d03f207ec00e800700221d2c2f78eb500063cbc5968ef1003617347308b331cee16cc1a68661116e3d04022401b800200ac0c4800d166a)) (q (ReplayFast.packedGroup 2 0x1dcc0748001165a000c59b80050032002400386c7003606ba001c001165a1da4074800d003a00045968769001a000c0088dcf001600046ac80271b220c141ed8d4905162cb4365864f0fce059c037832f017619b436086b30c660ae40188013005a00540058001004e364405d8b3b165a1b2c6a486b30d82) (ReplayFast.packedGroup 0 0x165e000c59b8001165a001400c80070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008004000008420000000000000000000048020000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008004000008420000000000000000000048020000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008004000008420000000000000000000048020000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 77, 87, 90, 173, 178, 183, 206, 219, 234, 250] 0x400040008004000008420000000000000000000048020000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j10.mp hpred)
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
