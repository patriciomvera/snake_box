import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4566)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe615c29813) (leaf 0x12222408809))) (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc31833) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1131c7)) (.fork (leaf 0x101163) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x185703604)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf617c2d81b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021f43683d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b43584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16ced229c)) (leaf 0x1ea2d452895)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3446688d)) (.fork (leaf 0xce18c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023045f8b9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 60 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x164ec2298)) (leaf 0x1e22c456891)) (.fork (leaf 0xee17c2c857) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21d432855) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b63346588b)) (.fork (leaf 0xda19422825) (leaf 0x121892))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778d1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bf)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239452865)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844e891) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x152874)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1b21e42c857) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0x105147) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e27c4780f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12c828))) (.fork (.fork (leaf 0x102151) (leaf 0x5702e)) (.fork (leaf 0x1622a452889) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1616bb296)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xea15422815) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d232462889)) (.fork (leaf 0xda1a432825) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1161f7)) (.fork (leaf 0x1822844f891) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x172ede2a0)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b855) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e434839) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124818))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x168eca29a)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe15c29847) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3346584d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63d479873)) (.fork (leaf 0x117197) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10f1bd)) (.fork (leaf 0xc217c2b84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19226444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1101a1) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x154878)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf617c2e85b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb656a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xba1642a815) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39833) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x188f0a2ac)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14227c4e821) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3346284d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2844e895) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10aa13) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c69893)) (.fork (leaf 0x10c16d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x165ec4298)) (leaf 0x1762d459893)) (.fork (leaf 0x1ae1642b847) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6985b)) (.fork (leaf 0x10c175) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba334658c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae27c4c897) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234466851)) (.fork (leaf 0xe21b43584d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x153876)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b21842c855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f81f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca33462845)) (.fork (leaf 0xe619431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1d239c728c9)) (.fork (leaf 0x11318f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x72064)) (.fork (leaf 0x1d22c454889) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1626bd296)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439865) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19e334658c3)) (.fork (leaf 0xd219422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2b7)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c71863)) (.fork (leaf 0x2022043c871) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f821) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x176ee62a2)) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b819) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2444788b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x87)) (.fork (leaf 0x15229c52889) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14e86c)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae15c29817) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22644b889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c629451883) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15587a)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021f43d85d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21e434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11620c05803)) (.fork (leaf 0x1161ab) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5568)) (leaf 0x15a2944682d)) (.fork (leaf 0xe616c29813) (leaf 0x15222414809))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39863) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0xea19431825) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1568fc)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635c69893)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1656c3298)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1ea1d432855) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1d432825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2d45683d)) (.fork (leaf 0xfa1742a84d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1a233464851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227448821) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a6ed2a4)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xc21642a849) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21c434867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4781f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5d03a)) (.fork (leaf 0x1d22a452889) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x161ebc296)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2b3)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21742d855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f879) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1a233c66891)) (.fork (leaf 0xd618c2582b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c48821) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x173ee02a0)) (leaf 0x1822e45a839)) (.fork (leaf 0x1b21642b855) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2744680d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba354698c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x85)) (.fork (leaf 0x1ca2d452825) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1696cb29a)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae17c2b853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219c31847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11e23445883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110a1f)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1816fb2a8)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1b61742d853) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1be36c6789f)) (.fork (leaf 0x102a03) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619c31843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14b8e6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xea1642a815) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31853) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a232462889)) (.fork (leaf 0xea1b434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1578fe)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3785f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844f899) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x150870)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3746688d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a631461883)) (.fork (leaf 0x1021842f851) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15a2744888d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c69893)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14d8ea)) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19a32c6284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d857) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17def42a6)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1b21642a849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1f61ec3983b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10f1c5)) (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c436831) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2102202402803004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14c868)) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3746d8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0xea1b432825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2744a815) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2bb)) (leaf 0x1822f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ca38c52865)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128820))) (.fork (.fork (leaf 0x10314b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e899) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1776e72a2)) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b849) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xce19431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x4f01e)) (.fork (leaf 0x1722a453889) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16bed029c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae15c23817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1cc2b837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ce1a433827) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2781f) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1962ac45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61cc35863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1a228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61d439833) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5294)) (leaf 0x1da2b45582d)) (.fork (leaf 0xe616c29843) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc39863) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1151c7)) (.fork (leaf 0x103163) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239454869)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15687c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x116a2b)) (.fork (leaf 0x1021f42e83d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61b435863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f86e)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce19c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023045f8b1)) (.fork (leaf 0xbe15c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x164ec2582)) (leaf 0x1622b448831)) (.fork (leaf 0xbe1642b817) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1d432855) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4778b1)) (.fork (leaf 0x10e195) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea39462865)) (.fork (leaf 0x14624c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1528f4)) (leaf 0x1161b9)) (.fork (leaf 0x1b21642b819) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be344678c7)) (.fork (leaf 0xe21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619431843) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0xde19c2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x5a034)) (.fork (leaf 0x1722a452889) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb574)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b434865) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61ac3184b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1181f7)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1736df2a0)) (leaf 0x1822e45a899)) (.fork (leaf 0xb215c2a819) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e42c839) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124898))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e821) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c63867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0x12b826))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5)) (.fork (leaf 0x16a2b452825) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x168eca592)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe15c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21dc2b837) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13225c4a889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1da1b435865) (leaf 0x129822))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x1141a1) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1548f8)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a473869)) (.fork (leaf 0x1a224447889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3646b8d3)) (.fork (leaf 0xee1d439863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b45582b) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b866)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235c6a859)) (.fork (leaf 0xe618c29833) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61bc35863) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1706d929e)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x106a0b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19a3144684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x103145) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19631461883)) (.fork (leaf 0x1021842f85d) (leaf 0x11b806))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44688b) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x165ec4586)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf21dc39857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1538f6)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642a849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21e434867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe619431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10213d) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437869) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x73066)) (.fork (leaf 0x1d22e454889) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd578)) (leaf 0x1622b454831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439855) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ca1a432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2b9)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d2394718a5)) (.fork (leaf 0x2022043c841) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844e899) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x176ee65ca)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b21842c857) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4e01c)) (.fork (leaf 0x1622a453889) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14e8ec)) (leaf 0x1722d452895)) (.fork (leaf 0x1ae17c2b847) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1da374688cd)) (.fork (leaf 0xd219c23827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1422644a889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1161bf)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3a473867)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15629c51883) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1558fa)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43a86d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61d439863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12620c09803)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb6294)) (leaf 0x1da2b45282d)) (.fork (leaf 0xba1642a845) (leaf 0x19222424809))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c53867)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0x10216d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1656c3584)) (leaf 0x1762d4598a3)) (.fork (leaf 0xb215c23817) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63746d85b)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca19422825) (leaf 0xce595242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba1542681d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c234466851)) (.fork (leaf 0xe21b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844e821) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17aeee2a4)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61ac32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc576)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2b5)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043e879) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c66851)) (.fork (leaf 0xf61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844f821) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x151872)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21642b849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea354698c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb594)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2d857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15623445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023f4768dd)) (.fork (leaf 0x15629451883) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x181efc2a8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x104a07) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e31c61847)) (.fork (leaf 0xe619c31823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16224446889) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1ab) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x160eba296)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b232462889)) (.fork (leaf 0xda1a432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18bf102ae)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4c821) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1508f0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c2a849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43a859) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3746684d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c631461883)) (.fork (leaf 0x1021842e859) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2744888d) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c69853)) (.fork (leaf 0xe21bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 50 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1686c929a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da3346588d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122894))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f63d4798b3)) (.fork (leaf 0x115197) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x10e1a1) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e6f52a6)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c428831) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1762b4558a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c8e8)) (leaf 0x1822c456831)) (.fork (leaf 0xbe1642b847) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d439855) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2bd)) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742d81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d2394628a5)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10614b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1422744c821) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1776e75cc)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0x104147) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x5602c)) (.fork (leaf 0x1d22a453889) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16c6d129c)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023045f8bd)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635469893)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1857032aa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021f43685d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x18620c21803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 60 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12fe4c28c95131112ee5b58b6f082912865ab8ca916a5122e54a8a9705d912164ca898f05ed097612e8a9705d9120626d861288fb1d5c5ed445d940e1172201c403080a0baa238c27d13d6117650482f688b31d6c5ed444b87020baa21cc14f02a20bd2200c40107fe0baa13ecbe713ce09f44f5443597b6129c04b811c8867424c851436f86de3b92216c36f1dc510a61b78ee0884f0dbc76f441186de3b7218fc31f1bd9103e18f8dea88170c7c6f443f5863e379a1f9c31f1bc90cb61968dde87e30cb46ee43ed865a376a1f0c32d1bb10f7e1968dd6865f0cbc6df43dd865e36f21ecc32f1b750f561978db887a70cbc6db43d1801636ba1aec35d1ab50f3e1ae8d58878b0d746ab43c186ba35521dfc34b1a990cae1958d3687770cac69a4331866234921dcc3311a450cce1998d16864f0ccc68a43219a0e0c841938cf8876f0c8467a43b197aa1c821d7cbd90dc50d6e5eb835a875b28d464e8a38874b2fac5c388fb15ad0e8e5ee80ad0723130c0a0438b938629bc51943899756222a1bcc3fb05d50dce0a28bdc86e33bf447e8efe86df3b640008eda86db37043e98dc286d708cc5f0436997ba0504027814686cf0c144db89cf17ce025c049436587ca113c1a6844686c734b469783498e3a2f8a197cdb3061e36d2196cdd31baa06f60de8be0865337046178dc2864b37bc6f881f183e22f8218fcde10626378a18ecd9f1b3a35cc6148d7480173584005834b06ba366418e8d4b1ab635b4005835d0656366418e8d9b1b02360c6b98d751ad235641b18d46863b362c6c48d3d183634fa005c36506ce0d746ae834b1a9e0d2469d83311a560cbc18f832506520cb418e800b2142427c65d400b8016332218ec31d19ad0cb61968ce086530ca46774325864a33fa18fc31f1a1d0cbe1978d1c86cf35846b8436586ba0d2c1958d851b0e35cc6ba8d611ada356c6a683639a6a34b460a8d2e86430c8467182f919c90c861908ce686bb35441888d5286970cac1a48d3886570d2c1ae832b064e0c846848d0b1a0633dc67c8cf319ce0624672435d866634621a5c3311a4d0d261a48333065e346a1a4c3311a510cce68880031a250cc668f83051a410cbe18f832b1a190c7e192831f19f90c96194832519d90ca6196832919bd0cb6196832f213e427465c432f8016331a196c31d19a90cae18f832719f50c7e192831f19d50c96194832519b90ca6194832b213a426c65b432b80163312194c31d19a50c9e18f832119d10c7e192831f19b50c9619283272136426465a43278016330a192c31d19a10c8618f8cd906420c9484b909519610c960058cbe86430c74666431f863e0c8484c909719650c860058cc0863f333c18ecbd71995002e5e98cbc80130024637800a86370024636800a86330024635800a862f0024634800a862b002462f800a800f0024623800a800b00146038006862700146028006862300146018006800700146008006800300045ff8002861f00045fe8002860b00045fd800285f300045fc800285ef2f645ea8bf285eb2f5c5e98bf085db2f545ec8bee85d72f4c5eb8bec85d32efc00542e79776002a15ecb9b00150ade5cc800a85532e540054295922a001a142c911000d09f6487800684f7243400342799216001a13ac909000d09c6483800684bf2414003425d91a6000a12dc8d1000508fe467800284632334001422d918a002a10bc7eb000d08563f4800684271f9c00342118fca001a107c7e3000d08363f0800684031f7c00341ff8fba001a0fec7db000d07d63ec800683cf1ef400141db8f76000a0e8c7b70005073e3da8002839b1d1400341cb8e86001a0e4c741000d071e39f8006838b1cf400341c38e76001a0e0c733000d06fe382800283671c0c00141ad8dfa001a0d3c6fb000d069637c800683471bdc00341a18dea001a0cfc6f3000d0676378800683371bbc00341938dda001a0c6c6b90005062635a8002830f001c3598004830b001c35880048307001c35780048303001c356800482ff001c355800482fb001c354800482f7000c351800082f3000c350800082ef000c34f8000827f000c34e8000827b002434d800a8277002434c800a8273002434b800a8263002434a800a825f1a3c00441298d1a002208cc6530011045e3268008822b17ac00440fd89aa002207dc4d1001103e6266800881ef0dcc00240f586d60012078c369000903b61b3800481d30ccc00040c386620002060c32f000102fe1958000817b0c9c00040bb863e002205cc31d001102de0e88004816b073c00240b3839a0012058c1cb0009027e0e480048123071c002408f838a0012046c1c30009022e0e08004811306fc002408783120002042c17d000102060bd800080ff030c002407d8182001203dc0bf000901e605d800480ef02e40024075816e0012039c0b5000901c6059800480df02c4002406d80fa0012035c07b0009015603c800480a701dc002405180ea0012027c073000901260388004806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2f842b68ea70c8e2a047eb8e271bfa37bc6ce83d1065e357c680832106660cc419583bf06ba35b46b98d8106c634cc6a483cf1ad235f46cb8dab07ba3744196831f1bf6383c67983b71a0a0c9c1dc8d311a8a0f146b28d791b2a369c1ec8dcf07e2103c6fc8e0b1c4a38e469e8d410782358c6bb8d911b460f546e583ed081637dc7038e231c6a393c70a8e1d1c62392c73190790b2e3c9c00e8f0b00063c643268beb20160dc41388be100060bec5ed8bdf17c2191c2b6864d17d62a0411e84d109a606f409483c9149e186c0e185f90ba6179c300856505ee23d410687ef05da1c3c5f142719d220bec75a823d09a2163c16384d3149e06f409483c920ae2f8c728828104ce09cc8228fcb0c6e422c79d836d0e361c3c38a8e5d20d238fc7328e791b8e2f9c7bc848b0a8239dc7238e711d163a1c1f08fef1f1a39647508e9d07ea12e462d84ad1cda3acc7588df51b123d947418ec11d7e380c6c68e991dae38646d08eaf06de38b41e98ebd1c8637147698e5507be10b473483f31df639fc6f98f091d2a380478b8eab1c2e3c9475d8e2b1e6e3b3c7208f4b0852394c7b08ef71cce3dcc7838e7d1f123c547498f9d1e463aa47998eb91e8e3b2c7ae84271ee23bcc7c28f051f323c4c7da8f211e5e3d0c7ac8f6f1f023e547d88fc71fa63f7c7f58ff704e22c2458a8b0f209e42148168ffb0bd2401c80c8651205240d4820904b20aa4174833906f0b9641fc84490910866423c843907d0c2241b4832905920a6412481f9031204a40548018ff51fd23f747e88fc30ca63eaa138cbe317d62f7c2f382710aca0bdc47e87cb0422110c4048adf08aa205c40c821317062df44258b630c4e161c327465b806a2f6c01b8bdf0ada00ec52785948caf0bec2c74655923628ea329cfa108aa3e8a328d01d203e2bec57e82f68c9f1e1c54245f997d62c2458a8b170b36173c54c85f88c9b2f840dd85d70471191e5ee830b029518fe17b88df13dd05165ee8c17028918d65a98c8d16b118367b98f888c073f8418a8fe28bc341b4308423f97d623d411f861e84ff09fc0298035004e2f6c01285f70c6a170a2bfc5c70bcd09fe17c8003004e00940158029006a00ec02a8053006e17dc5f0863517be1784183857f0b0a09fa2f0c5e1004e17dc012805314ea18d22c2cbe1060e13442e785dd0bda08f46198beb09a606f45ed8a4f17be226430d81c30ece1d8c2b288f511e20bdc2c28bdb149e186c3b387ef10e20bb40df86028b0b1614106427f97c20bec11e827f058d178601a8003004e00940158029007601540298039006e17dc31a80ad0bc22f8417d45e197b602bc2e48a4f17c22f7c2bf823d09a218340de8c330bba173c2f0827f058e186c0e185850bcd18de48d8a3b195216222c2cb09162a2c5c2c285f997b6186c3c3878517d618242fc45e78ba6179c30085ff04220bda31acbdd182e0512142cbab123628da138c271050a187a2e5c5cb20ed18462e590748bf316dc30845f38be62f9a2fbc5f70bf200d45ed85c28c532e945e0462797062df45fb461f95ba2faa142c285052a255230dcbdb11321d52138c25f04e225522fcc5f714f217e230bc97112d625622fccbe10bf20bea308cbeb17b62264304875503861e143c382f717ee23c45be8af515c118363a387788c1713642cc45f9804a00ac5f08055006e00a401a8027007617dc2fc803905f208f426881290bae173c2f0860d17d606f45ed8a4f17be000c44c875503861e143c386090c222c2458a8b170b36139c305461197be22645f581bd149e000c2e9860105ee08442ff88f5041a1fbc176870f17c5183613f82c68c17181c2db82f68c132e9c5c188b5178116de3028beb17ee16dc57b8ade8c0b2fac2ff8ad715ee1812303cbeb11e217fc56b8af50c0b2e0c5fb420d97be2034106880a8c07246c51f421184222f7a2ffc5ff17d518065f588f1050a17fe56c8caf15b9171e2e38bde8bfb18845fa4211842a084440445f9806e00d45ed803b17be293c2ca88a117c517de60c8bdc8be71064625841a8bdf0bdc242891911ae256a2f6cbe10bbe13422f5d01d0abe407a2f4d0610c4a418a2f3c96512de25622e9c957193225522e5d071063241ca2bfc57f17b517263ba8bdc8b8f07d40fe88088b8b293c2c445c38cde19cc52785c1923616222dbcb7d157a161c5fb8b0910322ca22dac993161225622cbd039162e40ea2cac75317b516465ed88990ea514ee48d853a8b1f0994163457f949e15fc44c8500847b08f45f0458994ea28da0e4c1c9041e0bda2c3c99113262fda2c2c4e70b3515fe5ed82cb115a1d4a2b7c8fd17d515b64508be28ad7072c17b452f8a5a312c2974545962e1514632859a8acf39e414c8e7a8acb260c64c89808ac32f6c44c85008a8b2c5c27f454397be20244ac8213090911c62388be68a832fac24583a48a7f153c62785508a77270c5378a3c8a6b272c176452786321952287c30305a1140e27383a48a032f6c527875289ff13642cf44fd81361c7c5f344fb97c206ec2eb836a88970e1c22544f9861e20bc3e287be89ef06ec2a444f5905e13ce5b58b5089b7114c22782f489ab1144319844289a72c74268c23717c1133e5cf8b63162a2ee2266c009174a2c6c5c18bc089972d7c5be84a089932f8c4c88993108a21345b18b5f17ee214c260c8510909) (ReplayFast.packedGroup 6 0x1a4e3ba8bdc87b31dec5ee43c580121a4a026c04d0dae2f7a199c3d9078a369c6d48d9f1b3a0c7439383c51b4e0c746ce8d9f1b521e246c58d8f1af23584199472797b6055c6c48d8f1af2358419943c5878a1c9c39683c51ac20ccc6bd8d6307821a841b183b9064e1ad41db8cf1181633ca396c3c51aea35e46b083328e4f35cc6bc8d6106651c9617e82d284b73e8412d8fa28e43111426d8451089a094412a8bf4843308645ef471f94960eb238ec38d07260baa38bcbeb0c8a2fac0dd834a8e1b037c06d82ea8e172f6c449871b08f91c265f081eb036a0daa382ca33193628e2360c5a10b3e2ec462a86c08e072f840d7824104791c065ee830b00c2050237fca751236262237ec4e505d51bee00486650d25051e0a38bdc8df3168462a859e8d6b1ad46824307860e419a37bc30720c90f161e28d9486c70d8c69846a18d42350237ac0ad06160a1a379cfa114163e8a378c301098e1dcc0a146ef949e009c51a892105d91bb61b482f48dd3249c1c78a348dcf0bdc371c00505e91b8675b83011d691b667448e651cd91b367a789971ea11b165ed811d183e046a360c9271465176658e85d917d51afe0dd8550810b0214040836a8d7b1914052828680d301a43708bdc8d7729a45194697890a1a5c17b423b84762f8235ccb6316be2fda35bc5a118a2166233dc0ad08db191414343d18bbe07642d243bb84de09b4175437388da282c5f3434b8bc619ea197c2f90d7d021e2d0859d005e021c06182ea865b2f741b98c1902950ca6228844d17e90c7e51b8ca11465002e19486b7063e0cb41988dd1065e002c6b083bb1ad20f4418e8d7c80170f4418e834b1b02365c0058db08d6f0c946fd43299c22383c35b8dfd065237fa35bc3311b9a0fc420783dd864a37e2198c3dd0d6e0f146cb83310696360a35bcdad078a364c6c48d8b1b56367c6158d9c878b0cc46bf8d6106670c846b2433186420eec6b54321878a1adc35c833106661ad419046b986c634ca35bc6a11a851ad635a8bdd1a021b8468146b59a0201a468146b39d86001c76246b19e16001478646af9e32249c78d46ad8d5a2f747eb84c71fa91ab67ea8a811fad1aae81c85b320750f3e841831b21090d76845800921190d2e1dd8d6f06ba1a841a58d4a87770f3c355836307751aae3508d4686c734b45f18d2f06c613f45ed43719dfe0dc45f583591df91aa611882ed124628ca353cbe316ce1f4442246a597c2175c35184db0362090411d46a397c2091402d84d08d4334f40578d3e8d3f36746cf87a50f3e0bda11bcf491eba3d7c7a78f511e86315c79d423397c208cc04582368d3b1b4c52785d28d370c4417a469986a60e3419a469791be257a34ac98b130a09e436e82f68d232f8c3e88be316ce2294425468f90962f8a346c7d110951a2e57d8ae08ae740742b9901e8d13267417b46878d06214c2c3468390ae216c2424681814a0bd233fce791cf6217c5f1437987ee0de233ec43f01e2111233dc3570a9119e64068bde8ceb1e0c17b46718eb22f6a330c1b9050d01a60348be08cbb156c2ae82f48c9b033c06982ea8c8f26944d582f68c53279c5f346178c3a138430946078f3a2fda2fbd01d15da407a2f4ca1714360bda2e4c1970a5d0e561ca859e8b6f1684629859a8aa72fac1a8855b0a9b154c619854c8b0b139c2cd457f97562734519456d89ce1662151ce79054639ea2a2c7a70f522fda29ac821103a2fda13fc81f104a2fda118c9cd0a6900ee48f82ec804f272c0134035a0d2192483540298462009e48f8a34804b0094014803517b6170a012c03b00a6009c012827f0291120e4e68a34860f418483185e916da2f9a12dca13141e0bda01dc03b005200d45ed8a8109060caa035cc31047101565778af517ed00ee013802500a617dc3238be080732f6c3c08754806f12144ac402b9c5a390a014c027004a014c13f806b029200dc02a803b006a000c014802b05f200e45f08bdf162e16742ef854517d62c745ed8a4f04b615fc3b187670aca23f447d8be1060e08f45ed8a4f17be15b42ca8585058e2f8c140871b088210fc62c8be68aff2f6c5278be104b61e045848b150a8a2c5c2cd84e717d6167458e85dd0f0a1e1c0d9857f17c2181c0de823d05f515fe17b85cf05f608f40de85b714fe18a212dcbdb0ada1d520d9c7850f0e189a01cc055006e00a40298027004a00d401d827f05f200ac001803900d606cc12d44d394ea28fa0d9cbe1029219745ed8bdf0ada19345f585c7149e16545f08a75123625642da857f0eaa26440d987850ec2122c26682fb09a2134c2e785b717c60c6c267457f97b6293c5f08bdf0ada165430b8be714ea0cac32685c9030615fa2e4cbeb0b920f8c183823d0bda134c2b288fd11f610fc1408585058d185e38d8be28aff185c2bf425b804e009401a803b007200dc5ef806b00a609fc0a48bdb0ada2f6c527825a8cbb0c2c0a6414982922f7232dc5d50b31193e4f78be68c6f175c2cc425b97b6246c4ac87550f021212118c23104b6255a30dca4f050918462bc8bf48c172f8411e8c3309a1180656d8c9515bd17e65ee83030295179e3f787c70f7d165e2cc8c630b39163e2ea860a877f413418b904e8657293c31b427198820b22035c27f006e00e40358f4f006a014c02a803b005200ac012802705f2196c3018bdb17be))) (q (ReplayFast.packedGroup 6 0x26244c283590bca152241ecbe70e262ddc18d483b97b6224c3c08715149e11f218dcbe711ca0c6a1d8c2f7090a23c44c5409b97ce026c1d8483995122a2c176483791b61d4241acbe70e321d7c0e6873a905b16bc406480f9512203a410c0d70fed207e31e8649169d0946125825109b52076130818a90332ba457582f6902b236c3bb45fb8bf6204204dc09b10270d245ed4291851e3074148406b97c201ac26848118c4a2d42407c8dd0eed20362cd8c3b0b451bf627186fc90170cf419a4809807a03540eb80329007065c10f4801867e0cd23ffc241048a136a3fec1b50e711fee120824505e91fe607084b909251fde17d82d903aa0b4a2a6c54d17d51fd62c285ae8fe700fc0f980328fdb12ac5308be68fd70e5c1cc82ea8f632a3c54882ec899f3ebc7d886531f2a3ddc7c0431b97ce291c3144125949a0c6c45184ce823f2f6c0928c13023d1e662d7837b0b3d1e5e04c8120884f3fc47e684268f273e9c7dc47919efa3e5a3c6cf7d1f211e2e7aa8f6a8eff3cac79f46b39e563d12357c6b30d5d1df673f8e948ef739fc74d47239caa39a2383ce551cdd0fce1f98e42864b0c9470f46eb9c06387a370c3251c311ad67018e188d6310443cc8fa888230f843cb8f9287c30f843c98f7e87c30ee43c88f6c87730dc43708f5686e30dc43588f4086e30dc41dc83e108223bba1b8c3711e590ee635583b90f1a3ab2355c6770f163a5a33bc6770efe3a0233bc6770efa39aa33bc6770ef6395a33bc3f30d6a39121f9c3df07e638ba1efc32507be386a192c3bf064a3812049c305019e025c13180928c972724387830510621cac38345e7861e2a4441985e688672a0c37543d397661c8a1b0c64b06c10d7e33b835e86430c843d843638642363c1b186ab1b490efe19083d308663642183c3bf060d1eb61df87ac8f571eac3d647e9a03640aa3f3d01920551f9680d90288fc7406481447e19fee40223efcff7200d1f767e2842c8fb73e7c7da47d99f3a3ed23eacf9f1f651f367ce8fb28f8f3dcc7c547c39e963d823dfcf4d1ec11ef67a68f628f77102c79b436f9d420dba3dccea306dd1ede73b8e8c8f6b3934730400b801638ea3d9c00b1c711ec66c783d286431ec41908d668f63358c6bd435da0f60d72207d07906b90fc683d907e87bb41e483f43318662388a1dbc3311c41002e198800b1c490cce1db8e0686631ec41ee840f07e20ccc1988dce8f630edc70647af876e38221aed07d06b9172e83785ca860f417c18347ada0ba0c1a37bd0590ded0efe81b83be8f5740d41df46a1a0661a82356d0310d4110b67e9842c88533f4421446039f9e180c3568fda8c07180c7f347999f1e1e5e7bd87939ed21e467a986e19e7a1ac61b88f2888173be420543f59dea0fd21f6cef107d91abe77683e086e3104435786b11dd60dc478046b18d623c3a357c6af1e390dbe759836e87ab3ac41ea43c19d5e0f02359ceab077110463c684110d663aa43708eb88d671acc763478d9d261e2e73e877f9cce1df6729877b9c821ad671583f39c2e0f7e1928e0087a7368c1b143258d560c941f983df1b8a36841e94325864a37ca355cd8d0867358c6bb432799e60c9a1e7ccf1064d0d76219835d079e42221aec35d212110ce21986ab079e421a355c35d211d0efe1df904b0d5641021dfc3bf20a91a8635090490d5640fa350c3bf20a510b621686ad1fbd10b63018fea885310a43568fdc8853180c7f44427884e1ab47ec44278c063f92205c40b084e0dc478444278d623c5a205c6af1e490fd61fa840b06e23c1a205c6b11e290fd63578f2287db0fb41fa83711e090fd63588f1287db1abc79043e187c20fb41b88f0287db1ac478843e18d5e3c7a1b7c36f07c21b8476043e18d663b521eac42d07aa1b8475f43d58d663b421e0c42907821b8475e43c18d663b321dcc42707721b8475d43b98d663b221dbc3b708160ccc6e483ec876f0c946fb436386c60fd41f083d51b8d0d8e1928df4864f0f04350836307720c9c1db86b48ef3410c2ec9044898f2a042638bdc83170c3c0f581b503151a2e5f588f10d151dde000892311ea235234cc0010d311dd618784df0322062a3b9c3050156024a2e4c55d0b911dc618a8a1515091826182809707d2024a281c4d90a05002600486088edb0c0445c476b888a313c223414b97ba01b4028814a8ed3112460c84428ec32f8c4268c7d109505160a28148818b0c4406245498a922faa3afc84917c51d6e4238be28eb321345f1475790262f7a20ac41517cd1d4600088d48e9f0c5c594474d95b22faa3a5cae117d51d2618c8b9c8e8f2b5c5f5468586361a12090c12117b51d163a98bda8e871d445ed47418eaa2f6a39fc9ed17cd1cf64f48be6899b29cc266433580020cd239dc9eb17cd1ce6187818a8827104c5f34417882e2f9a20cc41917cd107620e8be689af0c5426b441b88362f9a39bc3050125046e08d8bda824b04945ed411d823a2f6a08fc11f17b5048e0918bda80670be4019423984722f821bac00506e9152e2a58bea8aa315445f5454f8a9e2faa2f8c3170be108d611a8be0844308845ef421b84362f7a041c0030105087610e8bde843f087c5ef4735861e1efa191c00706451cce4048bde8e6320445ef472f90162f7a396c31b17711c9e4228be28287050c5ee414182822f7236bc3050e0d) (q (ReplayFast.packedGroup 6 0xc96193836d06490cc61b6833087c30c9c2ac836d07c23e421b8c36d0ab20c9c1b84411864e15641b6841087730c9c1b6855907723daa370c32706da1b82355c36d064e1aaa4fdc32706da19dc74a43f386da0c9c1f943df86da0c9c1ef43bf86da0c9c1df431d86da0c9c18e47b580161ed23d5c7790f550c1e3bc83068f5b1de43d646a18ef21a82356c7790d591f861e787e08fbf0f3c3ef44298fda10a2216c7ed1f8e10b24fcc3cf1fe527de1e78ff491cf2994396434791ce0d1c5f349f583721ce20f6c9cd146507a60f481ed05d527ce5f38345092e0f8c20a49ef83760a3a4f6c2cf184e0b424f5c4d917d518a65f382ed137e236431441f783ee07e417549e98b3e30f42d149e78db2394472c485990ba216417b49e597d60bdc40c88f10c3d15be5ef82d903c608621accb1d0b31048e1ac856e8243048c604812091af23d446b473d8e7a323c39d49bf937a26fc176492b96ca24aa4f1cbdf0eae320c33c49e1846a30ec11e49df97ce0f8c26d85f289fb13f45f1437f86fe0e1417549dd97ce126c2f944238842108c14349db9b3e1e246ce475b97ce3de4329875a93b32064543860093af19bc3398a3893ab07bc17d82ce93a72f7c36389d191421cba4e7c32706da38541f949c98b72078c4e3c59b18ca16724e0c2d903c60b424d9c925135729bc51f49a99242269e5238a34934b16e40ec859e93472f8417d899f837608ea4cec82b04ce266617d82d093071de480b89130fd21eb435689058b961bdc2f089988f6722445f1400b86da1ecc4828e131196260c0054905876e002a465c8ef1bf90f3e7f684e71fdd0db66e08dc3079e0db45f143cf83322f7a193c327120a2f6c36a83ce8ab315644658be68fdb3f2c7e487ed14ce2f6a4ccd08106b9260e1998330919b032c18188cc844f07b45ef82d9044e23324bfc1e30baa16924becbeb06ae17542a4497b85be22e4393497996922cf43a3405983c225aa012c059004a00ca1a5c34b17d5128e25184a917e9200e120880292ef23dc42482f492eb0d44227876892e7367c0ab8d9c92e3018453a8bdc92df126c249496d81ae28d2113cbdf12d600f4113884a834b291c0d2496b807a00ca1a4c3490e36106a4b4cbdb0f061b3c43b896198f21d024adc7850f0e2fda43bc87717b525565f388e70e3618a24a9c3490e3617ca02bc02500ae00ca460c4b5098e121446083b092a3175c2d2494f92ba257c36a85b30431229e5ed88a10da6165244ec89d114e161a13dc95904f6255a4a6c6d50da600cc4a5c1e117bd25265f0806517c2178c0dd81ed06d5251e45488a1059607545ef420f8e4e083c3af4939808200ca49ac65d0a7d18ae31589338c2a184a498c2d903c60b2a497c1e3125b16c42cd488f890a223c17b40b58a9215441a880b505e922fe24288be92572a1c5a948bd917a257a494c0a70125245e2d38bf491370bec44d4915a02e1fa44438913a04a409c2f5900b2021095e71382571c5124465f581b10aba14fa487ce150d6916ee2dd890a921b1884293490b8c461a123adcf8106c73e547d5432197c61d6c640875e863b0c8418e83628a37146c2a8490981321fea483c04d0da6047245cc2d911722f8a482c3cf009a0c9a481cf2f1e852406713881b1c5123fe5ef81d511d923f60908053023923de5f3809908a617ca477ce27049238a2231cfa108c63e8a476cbdf05ea1fec021884a91d73ffc80848e997ba02b40a048e387ba103a2f4c303059507367d085e91f4507160e681c50e7523761aa854891af23643a841a591ce069246ac26104c60baa469c2f30595234605080c4919f1b744c248cd85b20754165421783fe085c2ff48cb9dce0d1c77448c9867e0baa3f6cfc90fda3f2a2accee711ce3ba22abc5590aad231e4728ab0918b39e442c8e7a91870b7416b8bf48f831f0439a48c1898e12e425f86dd17b922fe17b869711be22f663a895c91731f445ef48b785b22f7c16f868d17c505c65f182df05b21a3c3e58bde82d7367c6ce816b02e20bd2458c73505d922be5ee8303028122b67cc8fae91573ebc7e048a38606226e0f782c6822b04545fa488f91c2256a0d1c72f03461cc2444d01520490dce1b982f4910f1eac35685cb0dee0f742f0840e8aaf155c5fa45d18ba22faa442ce591cd9220e4ac8c8f12b5219e2eb886691032c3c5ef486183ea1d822e8c5570ba215420d6cbdb0d9e256443081ad18f219c243fc70f0dad21ee1638c37059918fe1ba82f4834b255c0d2895e88e32f9c238845d0e3218fa43bc6cf0f0619c243ac1e310e316c42db43d18b620f42437cbe711ca2ddc314486d8e561b5a435cbdb14be1b4c434cbdb0e3622843a2486783de1662432c1ef0bbe1662431c64503761bd2312cb7b0c4a2f9a18dcbe70e320c6a430c1ad034a1d0242fc727038a1a3a42dcbdb0f021c5423e45e5897e179206ac0d101aa0baa42ac89110a7210444548518bb21672344c68910b22174428468990aa217442f88590d122fda428c99f05ed213e2ec85df13010a2e1458c310519213613582690fd5204630e881090972f7c10d8c2d044121265f38343089e10720bac1d90c6d05ce0ba817317e9211e364832e908b077c17548438972033424946018c022faa420c7f10fde0bb226fc6cb065d137626f84dd05d506de0db87388bcb2fac0dd86450e2e) (ReplayFast.packedGroup 6 0x2e06176892114752dfe3ab8c750e6106660cc8be28e272f8c38988310e4d2dee5238b6c96f32eac0bb813f14810a3617e828d011a0a1a058c0b10a612dce172872696e30bf41434a8597d606ec5424b6f97562ab25b6ca6f0ca92da6417883105d9191e7a786471ea12d865ee80cb17b52d765928b4e969b189430e8b568f432f8417d81ef09f51dc63ce87708f371e6c3d0865094bb3a9c1728ea486630cc470a8e1c91633d9c7b283eb13762f9a2afd01d0abe407a3cac7b111611e3e5f1882b16d61c6c0cc88930e4d069e0d382f68d8b1e3c3ca82f68beb18942fa8b568a97126c52e44f797d618ec27b44e997b6129c02586c4848f091c1218bf486af2f7425c836886972fac1a585e306ae31842a543bb877613a439c4adb81ae0b64138c27105952a6e1f38adb15362f9a5a5c329088d2d261188a32968f3eac7d686f31f1a1e32592c3eb136e2f9a12ac4ef09e22292126c24d04aa136a58fc9c314e228ca3dbc7b71cca39c2522c3eb07c61c124fbca47136e28fa4cccbe316ce217a0e1c74103861d123f0c1ef13311f7e2ee8a448ddb2f741bc84b90cfa1bb2216c42d0fc10fb621687de87830f041f643b7876e38d2198c3311c6d1f864fb87e0961727dc802440b8c063e9c7df43f587ea15642058f3893f30fd479a48a987ea3cca301c60313f110a67e18428914b038c58542e5914a2f8c45482e517b522965ef88a517c502d605a8bea95571fac58f48d180422342530c71d05d61bf455549d993b22faa41ac83517c521b64d6871310d9295e4db8a569233297c59248d78c4a2982401c80317bd22e648c88d685bf0b6416f88b90e5d251e44989469297224c45488a112960b2a5a1cb65150e2d4240aca8910292d064158be28fe70e1c3f9482d870620b235fcbeb0c761afa580c0611601282e1c084ef141527864e2886c8abf15f42af469989c60f9419f8698836f13c40db473d8e7a2f9a2ddc9e117c10166069805887f7098c07183fb0ee5129625285ba967f209c3e287ef0e69203e4da880e8dd71ebc37547978f2e2f6a59ec67316a92cde5ee80a1028d2cd65c38b58966721d45ef4b2f96d62d52596c4ef09e20baa594c82b16a1295e5d58a56964b1c6c5924b278d9e2572592c8e516ee27c2591c7c50e4d2c860f18bde963f249c5238a3a963b22843534b17970e128258ac44b162716bc2cd48ab9156400a588cfc108512c3603280329617039417547c98f921cd2274c4e909d60baa583c4bd0925096612c825317e92c0e06c80dd05d505265ee8147181e0522213c4270fbd2c0606481d712d52bfe2fb8bea95eb0f7c1f9802b11de384a577cfab15db27e47de860295d7291c3744ae99c4e09fc7144ae79c4e09647144ae582b61e245ee4ae397b611f4638867095c3008400f8d9f1b3a05ac0ad8bdb13b62f72455c9f71f3222ac2144adf8bd619445f54add9e9e265c7a847939e9e315c7a843cf8f260f3a56dc9bb07ce2f9a01dc921007522565f081ef11291a4e5ee8a750d252b6653a8a4b147d18963128be293fb27f46b0831d1b1636244ed80cb1ae60efa4fecbdb1aea35844fe4ad797ba0bf40a3412182422f6a0b4c55702d205bc32e49d197be1b4c4e84ad597d6175c2a78c4f15052b1e07187ea958b2f6c6ba89fc958329d45ee4abb8546159c5fa48d1887223422a8c54901ea154255cc1f9001a0e1c01f8aa4922f16b448b4ab5948e26dc4d48ab3804e0bb230bc3e70c7a185a557c2cf18420b1a556c9c314e21c12555c35307ca2002554cbdb11422a7a553c0dd0065269e4db89a6867b0cf41d94aa585d619340194aa38d8e0cba550c4c714ea0da254fcbdb149e1b4c3a04a9d936e2a6e5258a348cc319143304a999d220b12308d01d203e15cc3084a939cf2216473d47d397be0b6410d419983321f4c5ef48f981521cda063c0c701920baa2afc55f0af62fac17a8afb11f129865b58a6095233ebc8128fc1202a10a4547c9f7200522562ef836a8e5b2254585872c951b312420c4a8597d6175c2a44a8397d6175c2a84a8197ce0d0c5364a7d8282307c0a141b783d606da0cacbe3032206545ef88910e4d29e62228c4d088529b65f3841d1826105a532c34305e9298e0da828694c32f9c1a28be7094e107252eca511469296e05684449027224c38d874489fb13f44094a5597be16e452a4a5790562dac5ad445f8006117c17a4a5580960862529cb6b0e4d23e600182f68ea323e43a84a4980b62782522c5cf065129061c58a6f124a1aa211ccbe10472303c11d4a3d949e28d251cc049065928865108be2945f0c2c1b5456197b61b4c2b04a2d950e2e1c5ad4a2597be066410e48979122225c10d4a23815a050a510c82b0d4d287e50b83690cfa0bd250cc6cd1eb1285e5ee814f0146051a50ac66f01ae24c2509c0ad087d19d63c0867494232f8426d81b1047609441268328941f246c5278a36941b054c0aa8bf494170f941aa880a940f03dc17a460981561822501c6730cd22d420f0c1e1043112ae24d84ab123628ea4fec31d077e25cc6c449158fe21b7c26f488797ce104c62c84148fdb29d451947798ef224523eec779110d109e3f687dc879f0f3c3f684268c071fb430147af86da1eba357c5590d5d0fb62ac83ec8cef0db419386771d350fd62ac83f48f7715643dd43b786da0eda199c36d0665)))) (q (q (ReplayFast.packedGroup 6 0x117c0e6427984f22f22350cf99150a3ebc7c086a086230c4417b48df94be2f8c38d85950d9e083c1288c3111be2f2413a89f093771c6c52f8969113a263c128493395c619c436a82188ef71dec17b4629905e20c4314462d8c5a24ca167c2d505de0b3a1ffc9bb147629d41ff8b0317b92be65798af917ed30ee0cc821e985f1b243a24bc9930e31dc4c54b498dbe211a594c2d505e30bc416548e3935a29bc51d48d385aa234a402c6531eed1bde40287268d433e545888fab151e2bb480a8fff204a40443d690210b961a8447185e18dee178257aca4b135a297230ac6150c322fd252eca71147500d601a8bc8916330bc6b08af4864f22c46178d61064d1de601a8778930700d44c149cf985e35844e747dd806a1f723c5c8b10f1519de6b08c2f0ced1f1e45887c68c1b22c430643259ac20c921f0c8b11ac230bc52e83e0882322c46178d6114ba1042370cd610dc11aae6b08c2f0d5527ee6b08c2f13f50fce6b08c2f07e50f7e6b083de863b358418e402b985e00aa3dacc2f0f69002e617800b1c9a398a2e5c0350b95178601a85e0950b22c47b74a11985e3922482cc2f1c8d21be4588f709043297c437477b91e20ec463b89868d0f29ec2c7c6df1301155647d874a89831a1c260858688af19d43ae442384fa0722050c0a102850ee60c8873886e3010406f41ab83321c9a08bc1ab0e71045629681150a52045c2964285985e22c46b083710f1630cc1dc41b7806a1eb4482417b91aa208208dc4db17cd046622b82f480fb191454240018196035c0008a5100f903ae6178d610dc200ac46583f280fb2f7453a82848003033c06984dd01962f7406b82c5058601f40008bab01ae032c06780d3061e06da000c64d1756000407581b702322f7c2d885a10bae2f8208ccbe3106605ec48d8a75175613f43e287b310aa2f8445a84c90f4201a42f240eb8e3a163a03ec07d019e034c06580d7175603ac0658bdd01ae2eac4db80fc81d72f9c19f864d061e06da03ec0d7175603ac16282c301ae0afc08c807d01962f7415982ad17ce221c311832b02362f8432287a10376175c0248423078a2842291c77b078113c653a8b84836f13745ee82c5058629d40db85b112362f7c48a8b48836f16842eb8be08233032c5ee80d7175602ec07ec91b0fd903ae48d89a680fb035c15f82c50586039c075807d17c22eac27885d710ce168449389a70be6030432681b70a3a148420940f79082137a078cb67165102ee1f589b7083502361aa844280fb2eac291864500fa0acc16184f1011a2f8461d85d701ee08ec2aa80b301e1023604685d717c10236291808d09e202ec08c864501fa035c15982c5058616842cc8927122e0f14263831f17ce30ec26d40f180fa03c461d82f481ef03dc05b82f49877013c036860a8a470afc1598be103760a4228fc51f0a461052278c4f109de1932597c9b7165d30de40188fe98671e4c79d46d99ce61b62618cbe3131e2654242871504a3072422c424d84a2093419448118c3a18944088caf16a9116623e8c7308b1072639381c90ebd1ff60c887fc8e772f9c4d68a4b0e7530be71e82671c7d30ae2dc880c93cf399473889e6985305840a14c278c860f12612ca8f2029308e491892505d9308626d8416983f256c44fc89f153d21160f288448efb1df4357409381560fa40494c1b85fa2c0c43d4c19811e02dc1484c178f1a0f3a60ac8f1130d304e2238c1d08912fee3378bfa981f39e414e8e7a981b0bf40f182d9019619a41694c0b84ce32343398b8c980f19bc5c64c058ff6300e0cb821c980335845ee8d8b12e60f7a5ffc4e10cce20b25fec63d0de92fee070889a958b35845ee8d8913b60f7a1dfcd61077e2b125c4ce5b1cda2e225b8c0ad16e12fe64548f4697e70bac055843e9053209c41482ec877f0efc18e89db1b1524863648921149e25725f8c5b90b39100e0f581f3080507865ef803d03c12fbe5ed815117812fa63228a1294cb299426d8be905e92fb622980a30ed52fa632e837497cb0f047418e9897b30f941754bd581660bd2220c43f18b211023bacbd5169d1ac63ad8aec8c07136c4ba844501460bd22acc1910a510db60dc8774864f2974301836d0ab20c9c3588fbe878329741e046af94ba1aba1eaca5d07a91ee652e87b886df29741b7437194ba0dc21dcca5d07712f5e5ee84b907c602b43b5836909b52f566458b5886832f9c17a84db0682106a5e9ca4f147d1b5e27e86d710622f8a5e8c85905212f3e1f28bcd869a0cd25e5c4450886131c091898a92e301a403289711309057e259815f0299022e0458089043d2f268058beb161640543bc87e91ffe1f747fd85f720492f1e17d82c681bf037c03080329213107420c834112112f163348b8c97872f740568ad697832f6c021811e87d70fac4dd8be6977f13645dec5b10b3d2eee0dd85549773112403a843e976f125c1f18492976b1b4c5ef4bb384620c3c5304baf946e2e9e6548a3a865729d41954b9d96d626c45a94b9b871e2e662ef8596972f0f8c1f583ac89e726dc2794b9597ba019c45746d19126222a34bc4850d2e1b444414b9394a212742538a35136e2f9a5c8c85917c52e3e2dc81e30b352e364ea8c211135208e71388231c512e2e4628be293433d3c4d08f5097133a147288722970b291c48d8a3a8abf407480f8afd0abd) (q (ReplayFast.packedGroup 6 0x32b41358609177109b617d826c8453249c23f848f045214365d584d284532f7c24f85dd0b9e07642d884e117ba14ac0a480a90fd60644294852d0a1a08ac114832c84db07644668aaf17ba09bc1368a751555328e52588e298bb292c6224bfd813203123eec3ed1f2a1f8c3ee4b89924e166a44ecbe317b61c6c52f882b11261c9c4b4870b03322274294477193221dc2504c80311d9246601e87d291bf328c6cf48d19cca0f0238cc3d507e90e16242877a84d31c64504422f89c20e145f0891b148e31f45ef88d1045e237c23f848f109a2eac2698b88845f2f7c6288b85098e29d431e8bdd061602b43448061045e1bd4134826b08020bac21f80bf11bd205624288150761237e0ec859b0b61205636e84be8e9b3eac214438597c2177c2eb8beb17be176463e8cc717c613845ed86a107de246438d8c5d16ee205448d8a47199e224c385874d070a072c36788df041e2f7422e8bfd0761333e0ec8657091e166c2d84bfd898e296a386cbdd0e1a2ff2666c3831855332e4028428998f2f6c48d8a47188a2f745b68a3b098e2f8c3508c5d198d2c1e0668b0695b7078c56d4cc993f23d1a468c1e311a22b6c5604cc787ce296a662cd9f0a8a367252dc63d14b531ee5818ac1958228ea2aac63d04d231ea207cbeb170e15521eec3dd081d330e51287268d8b367c3628d9c99832f6c52f86c90e9932fe18e86b499773d1c655cf5d1421325e053873682e7367c0b98d9c8fbb1f747d58c97204926866448a8513421dfc549877c98fb19b43338a47075926ee79389ba98a329bc5c24c439f363eba618c05b0cb930be25c8b49815a052255cc70d0e0126ee35986cd19111cfe63e873e92132f8c4dd8bda87772f9c2538908802f005c00983ba90df24745a447b98022003c55c43f58f720fd21b7c36f07e91eee3dc87ba8b970dbc3dd43f18b960fc21eec5cb07b91f1e43787c6981b21bc7c34a1190de3e121dbc3b714210cc61988a1087ab3a7c1ea49059c662412499c93317b509461288bda979f30c45ed46078c0e4072314cc8b0c5107160e28be6979729e45e54bb999562f9a52cc82b18a125466178bda91a30994606407d80fa2faa32cc01f11a117ee26c81d90b622542275c4e70bf50e6e493839a828b13ac0a2449f8cb2127a350c6a117cd116622c8bda8ee329643b8433986722f3a29fc53f17d5245648e8914900b20143ad46af99761aba57cc5750aee10e230aca47135514ae0a98155141a2ee430a85750a551d466cf8d9d0ea205aa430c1ff10c120a657c901e870b2f6c52f874d0d9220a21b8c38506e12ff65ee84b917132f7418580ad18862ff24fdc9fb0d5d0dc60eb8370968f15dc2ba82f495e72d1c80e40a197ba2b94050428f850e01cc14748139d06148a303d01f0ca21e6c57986068cef39945c443c18cee0f023a6c81317b5085610a874c91131f8c4444cbd80561c1a65dce5113f532e65b48b9c996f0ad4160828686c70d8c214451597de136a142cd75050914365ef850d0a2a302610f8c0904392a167ad8a84996b10e40a44cb3898e0c7a627cbe304fa18a41078c4e99632f8470a88ef05090dfe1bf893898bb1a8462e89189907367c0b08d9c985b367c6ce8c8302d514ae2988c2d0a5532b65ee80ad0d1201a430c4cab8e32286c39e47fd82462f2230cc43f143e048c1898485130d127e2de8619093e0b8c34241d383a61ff25dcc15302aa2ee421c4ca39b3a317e0b18c5e913b189430e842289832f8c260889d0ebd321601788d498b332145ee48f9812e23e234dd01d203e19442be857b0d350f0e1e18c588ea30014362474b93ca2f72344c75117b909e65f588f104f21d2a22fce790d1239ea14ece791cf60a7422f414583a60512650c4b914b529f6185814093cb02b41858a7c8303061c0c0818513c9319673c8e7b15260a8414e86e28fd340544c187e91ffe3fec2fb8c6491b3090c46c4c9f961640521d7c069075d326616a82d2992f40542148a8e834306843a24c93824611025dcc1970229286650c8a8488c33d0c644411998262ee408c445b848e212a14acfa11f46116c2308bf484f30a5413c4c8f82da05a2646ce9d07a90db6718890483bb07741b64bf386f22fca644cf591509321e02587d2990b0c2c1d14c8386261b12640ca47075931fe5238a3498f706d437a4b47968e407a63cc02b1cb50d6e091835a98e300ac3914c6f9e623d0a636cf59150a3e02635c0050d3d1a067ca8aee88931124222834f0d0131a674c83c0940f11245dc8a0698cf02b41464c65a04a1ab40db4c6196d213ca62fc16517e9316e056870098b30d4c19a46ab8d561aba444c8890fb92d1e2bd857d05e920167c18f95168e20147d548d985c2086a3f9c0a302911e2e03080c90fe51a0e17686df065d051613487fc825f1a0c260412997ba02b4097832d02522832097cbdd028a04bc53e4751815a29f2097c12f1419193e3bf878a84eb23643a8425f84ea097c32741c597c61c640e283209413282439e4c5794fa2f7262ace79054239ea628c26705fa0b1a627c83505ed31363f1860d188d06ae298852d0c4a06aa624c0e111452a6e1fc8a9a988f1f342134c4594ea28ea0d0c1a108f9310e117814093e3292c3a2482180d216ea350c71b1041117e15082f4846f3cec79882371e8621bc50c8f850d4107367d08fa308c6) (ReplayFast.packedGroup 6 0x96a56dc23b1a9a2f52531c2fb14c52b1e2718b14866f0cdc5e64463872e0e6446a43d18cde2b6a1b9c6fd07a1093e03c806f051101d603f80750511082e4a084851276070a104cfa308c60dca015cd7517b636245ee802b139e389c7148901049e1d420b4c82b16ce2d5a0b3c169191e059c32e414b958e038c07288a50dfa200209bcbdf0f8a274209acbe103b20bac06f80610412182a099c20b040e0472096c14f026604dc09a812d02951e5e0a7879692ff1364337838f12fd336617e88d5058d017e035823b00be33626a6c23b00a20daa6a5c4390536283211acc350469352622984189a8f06f41b54d4597be16e43804b1d883613f458e8be29a8716bc270880c9a832f8c4158be30fa222444cc4d1197563442510c4fd144134fe5f384a7008a0d02622c927188934f67cd87db084e1f8c3d5822f0bc21ab48129015151e2c4469dc6531f5d34e62d9859a9a6f131c25c8a369a6b2f8c4358be69a670a3417a414b846613440a582f49a632f6c52789689a5f099c13284a08887048c47d844282ab2f740aa84b3028d337e3f78cde9a5b13ec11d8051016934ae19c82ea8de71bcc7bc4d299a0231a2693c4c714de1112692c4fd013215820b7cbeb05ea19740b74d23835e08ec05982909a43291c1d6428b815a0a2a68fc4fd0f661c9a024c0530092050a68ec089012216ea529ca5317c51a9e3538be2856f2fac3008747056e2c645fb4d1b936e2f9c1a18ce8818f2f7406382eb00c20cb268cca4f075915ae0d0856a9a2f2f843fd82f5036208e268ac1bb06160a4a689c8b509991dde24582ed04621dda688c9b70e3d048604c8120940f07645034d0f848206bc11d4d0d8b621562353c82b11221a9a2a6cbeb048209143fd83510a9923e60638b0111f20baa516c5df104d19665b38a2c853f196414b829f17e928b64e18a2c99c32f840ec85df19c126962eb89a49a17246c4fb4d0997c62ddc38987b099af2f842ef806719ad16f625485bc9a0f0b9416c8744961b07a45864a8d97ce2a3420b4cbb8f5e2f8470a8e1d1975341600f80190146136c2224d0397b61c6c525847c849f093c5f0476997b6230c08f435587ca0d543b44a078b62200a2a6ca070a9934061df87af1c3a0db433b48d991b22f7a67fcbeb06aa13bc03e4cfda04a06de35681b6972b07642d8835c960f126c58344bd97ba12f40708b948e7b13f404b873c99f707642e785ab8b56167267cc5cf0b3933de2778174964f265459347f397ba053c3f94cf59cca27ea414c829203933ce53d8729140929f65ee80a714f930266048bde99e3139c2708b5281bf0bac3f580de99df2f746c589730dc132065d58c8099db13642eb85a0907b3c9c1f841b78f5a06dc2f08bb107b920de5f389b91079117647a883684af389c7148be104ae1172675c089012208e223ac649015a19f2209c41707d6105c2098a4f08ea28d2674cb25089e29b2673c267178d339622284c713013386122805f00d5337645288d5178d300e5ef84db0ffe300a2dec5bd12152d761f78b5c8e931ae43a44ba7974e283a4bfc5b112fd1c5e38b838f1756249c52389b7146910fe587843e8e2f33745f1871709ce334a38bccdd17c62eac38b89b7199d1d0e5ed8a5f0da61d0a5b2cb6519c133460f78cd088db06ec2364ce390461a6a670c7b116a1032608380c88aeb083417b45718ae215d450640b1816214a2628c9ad18a1337e54b873499bb19a42ef859703dd0326064803299b72a1c5f54ae38c1a1f32388c71115c533660d782f499af0c2c38441a784f6069a66acbe30f961cc4109876099a720ac5d584f299a319bc2ce4ccf9056284e5b58bb881432f740508a12998f297c36985d295072fac0dd8a828b4b07bc2d24bbf98020bac03284fa8b4b19bc2d2445d849e0bd20d4c1d9177d005e0c781a9002d06960d2845c977b29d4611831e96470c2c27d482783b22ef23a4c74917ed07c60f885968e7f2f6c38d856088e3209c591445d88e2117439f4c0183e6300265dc7d7195b232c1b6468997ba019c1858688994740b4356416f83622a0a041c16f01052fc60ec8bf0990f09fc3a74c7d8c7606ec14349ef8c7627ba487ca47007628ea3ebc6eb121e24123e0c7d70f811a265ee84c30d1130060f582ea91732a5445c4bb996aa32bc5a84b3797ba053c59b4b739d060f525a3cd9f1b3a05845708b4711bd2b064548cba955701a42b2478397b61b3c3c187409427058417a495797562cba44ecbdb1aea3002426c01b00320074476470d9eba1f1a380cc8717bd14b65708af28a57212c5128b72887f23944ab4401819624c21ffc0d910f50fc679d86cd0c9d0d761cb84e30b3509b60658ac0845f0fc41ae422998fa2f7c11785b109c22f84406892703b208a45ed8a5f028a09b427085b117b6203449383ff028a13842d88be3101a0e5c4268b6b113a1c321ffcbab147909b632b8ac707fe328c6228a3b18f62f7426380bf0c7a284a114cc7d17be16c42708be1101a09b45f0840118a231f411784e117be16c44068a470451100663e8bdf0b6213845f0880d087e03041fc8b85098e29d45ee8145015a10040638700887f31f45ef85b109c22f84406826d0c7a31f411784e117be16c45f18b6b17c2051440689270bbe17645238229170a131c53a8bdd0616296c0568689087e018405f80c705d6))) (q (q (ReplayFast.packedGroup 6 0x1b7c5f08bdd03de312418180e105960b9432b8bdd0cde07bc070839719b1195e0f582630dfa2e5469c820c8c1f1244537866f124a23ec0c681fb13020e3c2cb85a391f626042ef8be087b323ec4c0838f0cde15b42cb41cb99e61ca40e583d88adb26042ef8be0892319bc2ec8be103de124424785968923005c5f0866f085e19bc17c839703d510be5f081ef0bb2165a1f7c6c509be2f6c1e88bde86e7005c17c8373072e2f845278bdb01ae19bc0f5437397c2005c3378a4f17b6035c513892511f629bc5c389c303de339c1b9866f148e2f9c5138a5107dd0dce5ee86df109e15b432b8b4e81a3183c5a74017924a29bc4e18bab16f226cc61c8a51149e2f9c5ed837301a2005c5ee8be10cde0fbc5ee80cd08fe02b445743ef948a1fe200bc01709ce24945d589c313660dcc5bc88fb14de05e409f8177122a1a0c36f8bdf127a12fc4c685b1071e17644f44017924a2eac4e189b306e62de447d8a6f170e05e409f817717c620ac5a7849113862e1c4928bab187226cc5288be717c620ac5a68b7916ba21245a7837314de05e409f8177002e293c5ed8925127a06241f784be802f1a0c4928bab1872270c4d98a4f06e62f8417c8b8717c620ac5a78bdb17ce2de40688b4d16ba168c04b80cd14a210bc20e833f05d60c2c600832d002e10e22d1c9b3149e2f6c0668a51124a30e40bc813f02ee27742d18bdb009a1b2c08e82d917bd168e341842e89232f7448a86830dbe2f7c49e84bf131a13841c786690bb2168a1f7c667071e0fba217cbe1060612e42178c5686e72eac4e1892511f629bc5c38179027e21040c68be117be0764427849109ce13841b98b4e89231b042d8437390562f8a068c92500d228a45ef8bab138626cc5278bdb18722f9c5288b7914de0be4197893d009a12fc1c78be114b60344248837294b72f6c16c811d012e1bf45164a298fe2137a2bfc48b123615fa510c44b1a85286e3cd8828940f2ea45398a0e93bf2f7c420872e8e17175c27685a087df0fbc583442397ce2f6c52588930e36108c385400996360022331ca751a1504865ed843902420bd21e2c663078926f63878458801329fc004499f97c2175c4cf49af824623ec60943c5896e0f1248ec06512d5211e5ef81970482302208dc01f00322c944db811b14f11b1648e8846830b06140c189730d8a2f724a7c6d311321d72499c485097d23f65b38a871a5d0b261728893059123ce25c8bb6876f0edc7138331066637fc6fe8c3f1c51017e02f8be081431e2405048b9977e2f821e0c3f3078104b645e894e825704ac09643f387e6340243fc0111619037e60080de906726dc674481f87e634a23d9ccd517bd1cf63d98a2088eb2e1c23a46ed9756269a34ac83319bd18665918be08c2b343c5f0445d951211720d4c5d70351005e007801684d309a45f3426d81ae09b213ac9af04e918065ab8ca716a116f617185bc8a93281c5ef44d3937a22e2104c2091f41123600e801904ad0e7e011801f04ad0d9e5f584ed0d7d0d864e6887e86af0d6c1b0839e860b11f41728932856f02fc06185488527316c5ee425196922f72027cbe1091a123c1cb8399009e07ae46a889a809f0e641cb804f11a9079e312897683b72fac3228552809f0e3c5f08477090e123c493804f061e06d40f581db09ca062c0e98be30332063c5ef882b05f6079c1498357056d079e5f08be31056224417d8be717b609440f385d90bae173c2ee8beb060a000c1ab8bd114ea061c0c283b0860b1a3c3ac862509fa106447e8451089a230a15bc9df04a213f42b04293975629d448a8d5084a3277c4bb86251a3d079e5f082fb1a99076e5d589b7148e134c5ee80ad06162f8c0da8bab10561334143404f97560e641c78be108fe11dc2468487091e249c3f580ab0e6e13f40ed814914fa01dc034804f0c120d9c5f38be310562dac39e84cd17c22f7418589f70c2a07bc69386ed0cfa286c0d786190526176456d404f81561cdc5f084fd03b62f6c52782b717c202ac39b84fd0ac22f7c0ec8bdb149e052453e804f00d201dc5ee830b060a2eac5a08be31126254428086d504a229bc5398a2914b6079c5378bdf03b216c46018d270ed6207c54b8bea83cf0bb447989870bb2343c3768bd703ce207a128cbdb08b21ea452781a117be076451f89c30b62300c223876b02462fac4c48565131e264c58d8250856f2f9c4db82b717c51336324863d165d0af63218633048d0ade5f38bdb09fa224c5b58cc10342313a0f3ca9517d5076e0558305175629d44fb8be70c122d045ed856117c6293c5e981ef17be20ec69888931396116417d895105da1e1c3c285b103b622d43b1846d17d612fc4c789930d7207220edcbe311261e143c38bab14ea2f4c36881d103b6079c67687590e4e2fac59582bd16c61334300895b056e161c55b8af10d2923d626d8c1291e7048c47a88f317d22faa52dcbdb132a264c4c78991015a2f8c415825109fa1c5438d848517ce0c4c26d844514b61064324862516a909465f18bdb08b209443d386b89aa72c2435c44c997c61f145b484c894af2df4265861714ae2f9a6a8c23117a530e64d6861486af2f7405683568847068421145a38b3230e42d14d4f8b5e27a2613cc270651323e271882c8cb72ee45a88beb09ce196a31bcbb916a22fac273863697ab2a1c59a425b8626) (ReplayFast.packedGroup 6 0x29ac53b823f00620b0c159882b0bde0b1416188708bdf2f7c44881250b6e2f8444585b30ede02440da881d0c1217e40cc8bb30e6217bc5dc467997b62f8c41586d10ece2aa44388bde89032f7406584808bdf2d7c13f45c1826e249c4d3431f826e00c449382c505860acc5d58a37149e2f6c06785c1124e0c7c5f3870517661fc4493831f17ce1c146298a611766164426f45c190e22f7a2c8c0690e1115d62c880cb0aea2f6a2c8cb6f17b912061bd8bdb0b6e21d42d9802917c508fe162813717d608fc5ee80cb01c20b0c24085b119da2f822baca6f0c3512061d48ced17c10ea65ed83a90b6600a45f1423f97d600045ed832b091e04da112c61d09010846570890118d6095a0ffcbdf0b62036406e82c3057e0ab458182a50322087c1128be0834f093402f40918c3a0f9c31e86128113024404485f8826f2f8c162892f17be069c0708bdd05862c4c48a80d717b61b4c44c85970bb234e45f08867026e07fc0d380d7149e2f6a0ffc5910ba607fc38782110b8e08fc176413797be1fbc09b40c38916030a0ffc91517b61b4c44c885b0b221e0c38785ef05d9069e5d581a717b6032c5ee82c5125e2f7c5f188910586165c2ec8d3903fe2f9c2918c9b17c2219407e891504622c9418787ef0f8a19343978801127a1ff20d3cbe305860b14589892f1a72293c01480cb17ba2eac2e04029949e2f7c3698891153e15840e1870f034e247c014827b035a21f42ba41a7949e2f7c369889113be21043e587c50cf200ec0d34523923616220ffc2c503fe24bc5ef873f17c50f064e78e510e460efc3eb867717c6148c1e08c551526001412b447188e22f8a19dc33b179907fe06b80cb17ba26dc278418f91660e2208bc18f022d07d60fa81fe921f2f9c04c8d4891fb0bd43fd80430fa523765f3861d109223dc50448cf992225620ffc1ff0d1d220e46e8bea90df1f444ef4817860607bc06582dd05a51a8e67586a309b51c2e334870a8fb72f9c3128345110d00ae7a18c8900563d423bcc37b17311a0e62a86828e6f40543f28cfc89ff16bc27f4729863a0efc37dcd890f1635ca362c9b716851b0e5f08beb0376175c67f80a5180234b20f9cbe103e6018430c4639807628da240c639090107960f2838712711b060f78b9a8d0f02ac236443f8d9610fa078ca8701e11a0e5498003181e0bd232bc13f007628a2304c9271451166638e85988c03034c01f887e8bf32f8411d8c11047901c6038807b05110c46480831104ad17c64e180c28b472be4506456d85ba1a122a9cadb03620bd227cca7512362f4a248c5b30bb2168223ac3430ab606aa11bcf3b1e8e1ef46268236823f00f408f443b837a2dc2217c3e716a110963d88b670c01048624d8120813b025404e873688032fac26c85d712222f742a9816f08720fbe02d832c87930e0c2d243c3898a1bea1dcc5b119d90dce2e785dd17e90cbe4ca84be81db03b42f843218c9211d46828d32854b0bac37e83b8844709040cb822283972f7406382eb039610e2106c9b716c907ee39a84f91875075e4ca88ce83972f840eb830b00c21c0a0e3cbeb09b224d20e0c6c30db60cba068c26701a1030e5c38b3519162d3a015cc891342266c7a7401786e604fc0bb80170ce6290200bc9c306e6072c5ed80170056032c061889b17c106963048a608187270c1b981cb17b604fc0bb80c30ce62902061c0170056032c0fd80c3002e00ac17e840101960be413186fd17c6235413089c3015a0dcc49288fb14de0b941528b15034a00ac06582f911aa0bf44e180ad06e6249447d8a6f027e05dc1c680c10d0e26045f08069028217e44878101021610942f941a58b2e34e40d28bdf0d9608340c685a2834b070424281a507ca071a0d2c2f90dfa249453781a5027e05dc03486df0282243c21d880117cd06964c08a6107860d1c5f389ad148e06920e0c98d131601a436f81c083f709c40f78be08397293c5b641c797ce2dac13441c187920502061c01700560bf42008bdf0d96032c17c82630dfa235413080ad124a29bc2ec8b19163610bc5f0838d0896030405e81ef059616842d985a7038e0b7416b8be317be049413388fb14de2e1c4e18991025e030c24281c10c4a2dac5368be7084a309a0e0c1c10641071e25f888312b201a436f8a51028217e408084250be507060e381c11409030e1728bdf0f9605c439988170d7100ae1b98fb7002e3a44366892511f629bc5c389c305f205e409f817717ba362458f832b17021b7c18e8bad121e2f6c81687af17ce3de4198800b039607ec2ec8be11c2a32ec0f78e5f0f6e1244015838d07b100ae79d8989127e121479385cb0f8618345c58b8d07b209941f780c31ca2415c7fd85a113ce16c46468bdf1bfa22a435a8f4700563d7433b8a1118d23cbc7a18c891f023e6c3ed84271cca1c8c3be83f10f223ec45888a8f0ef2183c7ff41fb97ba1b7c47d82f90d0e263449e832f03f615b42cb8be1071a0f62307caed0ca63eaa248cbe103de17642cb43ef91fa2f8a1ecc8d51719072e0e58bdc86e7249453784910c1e0f64537801706e6124430783ef0cad0f665ee86df09be2c841ec465781c219bc49280ad05fa195c070892509be2f8403486df097222ba32bcbdf03c628541388bdb05ca1b1443786c903862f8436d84bd07610fbe30780170cde249417c83ef0312)) (q (ReplayFast.packedGroup 6 0x2f6c5258710866b0e0419a4413809e210a203cb670c8a2fac543821a8753353405a823a8737078c0708a5917c50e364f88bda85ff2f6c33a875485df0bbc17f8bf486b70c741df83579b160cac6ba432f8cde272218fc91b0a190b86092858682db0ca426d82e102da2f02188ca4b11c50b0e7388e8685673cec3668460855b26b45bd422997b62f9c4aa886b04510a465d58a9c84bb12c42268c128493208c188423f90821e5211bc3e311e9027e38d875c805b2cb401684fa8117027c0458290841719d4105411b814a046a0c7c88d031d08861a9880a8437192431e8b56843306bc12085f881671b741974073837635344f78c7d00e6154a04fc09f0166087a105c893090107060e08be083ff293c5b6419f833e262a0e0c5e306d5068e5ef86d30e6506865f1882b0d1d064666b8b02826f092440d8bde825b01a42ec836a81ef28dc6528a3481df394446840e78c9217d205ecadb052102166078750810306f459f404997c62f9c4db8b6b084500765ef85bf0039011e60786e31525007600e8bde8007000c27184e5114a19345818bdd06562f6a018cbe109b6353402d85dd049a16ea00ec8030ffe136c023884a800700042478136800304dc4938bab034200044158be280032f8c15f82c50aea02145d580811f1a27f43d78331001608fc09b892705860acc156800314a2293c5218a1d17b635d406580cf00022f746c4900b1ca239743db803109fa039c0778d9d1976279c00e8d13139627344488855122a22cc354848b009205dc264404988e21f1459f84bf16561ae43ac81bd0dba2c6407b401d97be37fc2d888b1073a086433b819107aa19341fa80bd17be06445ee892703ae16c46ff8d8907d623dc5f386531ef23edc024844b17c2385400e800510663c9c46e88ef0d362a4c29288a920ae23447fd8e65025900c61f5800314a228745278bdb01962f7404288f7058a2f9c4e589cd1756020411f8137124e0b0c15685f3089e00c4354848b061e193405e888709762d340e085b30b622f7c44888410f8a2cfc42f87c103462b341d841c197ba272c4e6839d03ae012444888410f8a217c04441a1947a1fb45b0412d8d5608da07bc27917a102263e083b0809301244238be0809323b45f04031922a2f7c2d88c3717c1000e5d5852317ba04dc4938a37098e15d41f5808517ce08fc16182b301ee0d5c0e082c3058a08fc04081370aea2eac042852317ba032c1ad8bdb112627341f5803105660ab4001825d0b422f842ee831e80070b0c162823f057e04dc5d5852317ba032c1ad839d000604dc5d58575010a2f9c4e689cb0752148c5ee80cb06b6249c51b84c707d60b0c15982ad108207fc5f080bf100602b460984db00922f7c5f087ff043608842c086a28007000c478868b15f6187c324843a800704dc11f808117560afc1628575010a2f9c4e689cb075240b480581c113fa1ebc198800b1ca239743db852317ba032c1ad8bdb1126249c51b8a730ca63de43668f3b1f1a3edc159888b000604dc5d582bf058a02145f382c30a462f74065835b073a2f6c4498927146e29a41568347068a0cfc28c8b0303fe04b439c8a9f024a1b4c34e85b50416258c0de822d0c09000e1c6800303422a4c7fd8e650122022452b8e7120ae2d8c743839b07023c9c3dd87c30c1a32ec3e68e59084e39b474183d511523d1c7ae8a111f323ebc5888a8f111219443038480873704dc5d5852317ba032c1ad852903322f6c4498927146e29a45398b0303fe0c3c2ac8a9f0462274c1168d5281ef04dc5d5808517ce148c5ee80cb06b62f6c4938a37139627341cd8347068a0cfc58181a1061e14bc1188191124203dc5ef439b838204dc5d5852317ba032c1ad81a10a610d5e2ae853d0a72180c29b8d4c81ef259c07b431f97b61b243a08be10a462f744938a37098e02b40508bdb124e28dc2638be70d9225440e184fd06ae0c7c26d85ad0d0a12941898549080e12143f884df12b201a45878d1d0a510d5e5f38927151a104c609833f06860d5c1cd44818e2a11621d4c2c5026e2eac2918bdd01960d6c16185a0873b17642d041a1847e2eac2918bdd01962f6c4498a8716ce0222001cbdb17ce000c0d084db09fa104a044c08517ce2eac16282bf012202243248b56871b2f6c058835f032e3064299435f97be210458787d113a10d6e2d883a8838302045d5852317ba032c5ed8893026e249c51b84c7057e15d40428be7139a0fac11f803105660ab43128623015a022432486450c8617d412e86c912a22f843a080a1063e254c60983a7017e0e6c581839d0316074c0da835f03322f7c1ad868f0fe200140e08bd0863f2f84229844f049a0bd42a481af0fe2208426f40a197ba016c61440898aea2eac2918bdd015a032c5ed8137124e28dc26382bf010a2f9c1f582c3056619f46938441017e2c0c18781170462136c3648be100b61d040508142810b2eac09b8927148e26dc51a4081975604dc49382c5063e120418f823f026e00c449382c505860afc15989a70102293c2418027071902065ed80cf10f2249c2db887518a61c745ef87f117c22ecc408854b0316020404485110a4202146a68887076a0ef426d80990c7d12065f38a47146a26d44dc838d90822cca18fc137058a0b0c240831f058a0b0c33c8be3026e0e3432680cf057e0b142e08be7063e) (ReplayFast.packedGroup 6 0x223e1b688cb0f691fa658587e8834f114c22781a68d7329ac5218a3e8c4f1ae43138b56911b31c4465872290ff2f741858a22849b2c3c463423997c2093411c45cd97c20c0c2e6458f827e308c2c7486f97be2c3c437487d8e62279a43cc4df18e121be36580ea8723019c1c8486591ca291c4af4845849a08ec26881b100b6136a293ca6f138a281209eca430ea904ee3698a4f12b104e626384b90e0904c65f3813b026204e409e845108760cfc175805712ee15dc14d852686970d2c5f547b5863a241470a8cbe8d171bac63c868b1bf915d63da857490171cb439887b713ce202a0e5c1cb17c10c865c3832082db05b45ed43258fae0c9240dcf5f14211ff67af8c0c8f8f3d7c3e347db9eba303228cc9f90a311f4e4fc8f488f7b22a428c47af91523d221eace8507a91e5e7428c68876f0edc72e4761876e397a005c3b700150cc61988e5c8e630cc472f472d8662002a383c9cf0e0d1c8e4e787228dd7273c72d43bf877e1baa394c3bf0f5d0c7618e86ea83f720bc0fd435b961e0d6a014c02917b50fce0ea88fc81df0fcc07746c381561b0a2a9c55317c11c6627387608b5700342d5467787e6234232bc8a518f5181e2d787308abb2ec42ae46018c0e2f821f5c9c307d50e6e337839a88270f8c209411b9386046a1f3cb6b0fb508961f3822487871e5c5ed430986120f0a2facb750e590df61be86008a6705dc32b428b8c920a2a1e6c5d90799008e0118be0886b17d45ed40d189ce03420c3c17f030d096671382591c510fde50784c704a10d6e3e8881911ca2ddc55841d7923626aa000c1d700022f841c1866f0522035c0f78bab0b5e323c5ff882d09ca2e6c2cb8cd30bb22f9c48d8bb701260d14263853305d50a460f787f483af00041c1849d17c219bc40d8cbb063a1ca46c483f707b100063de800109c2246c5d5800117c20a4400084e719a62f841bd8be709ca075a148c2910002139c6698be701250a46148878b17ba29d429187b9127e01a425f89ea8523000437e41d78126180453040eb97be224443740019c2a0edc1ad8cbb0fa6397c21a82910bb22f842ef85d717d6075c5ee8bab1c2a0edc1ad8cbb1cbe1f4c48d85dd0b9e2e4c4d38be7068a279c38c867701d600046ba8a4f147a2e5c69b82510206054c05d84150c460ca221ace9106de279c64641d7975638541db835b1976397c3e9891b14ea148c0eb893f1ca22f244f38e5911e21c645498e831cca39b2075ce1517c22f746c5897301d50a462d78e15076e2f840f789e90d6e1e641ad8cbb0fa60a4470a83b706b632ec72f89e685230fd438c8c8d1d222a6415782b505820d6c65d86730756249c70a8be10522170c3318a750a462f9c49f84350bca16442254291924e07bc5ee8d8b12e619dc0758d75147a0a445278b2517ce34dc49480ad08960da408b87fc8f7b3a4470a83b70f7a0dbc7288c8d1cba279c1ad8cba90873874023836c904312e44f2481b9d2238541db87d31cbe0dbc4f38c8c8aeb1edc2ba480b991a0dba401c1231542262a2bac57506dd1ff60568be7094e0bf40658a4f172e34dc59b8ad702060d023ebc31d0f5d0fde1fb8842869706ec1a54127829e0264093404798aa123441180468fa7002c72f87b6844716fc11147bf97ba362c4b9832484430f9411047bd80161edc7288e5c8f07086c3228cda8e232f8c38d8a528c5718ac38846ab8d5620f23bfcb7f17bd1d9e2ec85d70a811d8626c85030402103a3abc09d05e91d562c38bf71632262a39fcbe317be22443e5876104261d5a371cae119061b8c34f47398d462bb238fc71f17cd1cde42384388e6316cc2d88bb50ba51c7e2278a808e230dcc48b85a08df3240441188be854b211415244138936104a368cbdd00ce316235fcbdd015a0bf46338a1e8bc7249c1c18a3a80e72f8417d826503de01ca11acbe10bc606ec252830b00ce08d235acbab0cc51a8e7c6875a8d3b16c40ec86f8810b1df44fd8b8b0109067e0cf89808d1b2f6c36981c28d1723bc5f046178cd2185a22ec91b13961172342cbe1048e076411c405380a628e233ccc89150a30cc3bf44a597c2019c2f184a48ce32c3c4474655812e277231fcacf15a6262a31ec1d91731187e53a86548a670e1c3dc803f172601a429983b28c132f6c38a85608c0f019c2f6402383b2008c00f801b0bae345a302c6fd10e1180e6698caf12ad17e65f58b2d12f917d64b0867082f32f7c0bc813f161e1b2c4ef407397c22fac2eb80728bdf0f74339822e865f0e0c1974187830e2e422e6cbe100ce22522e0cbe311421a322d5c8d5192d1666547873680ff17342d5407980fe01e420d405d82a201740a6403d85d61c7401e887e8b0b07642c285b08b0319bc4664533932e26121f5c3eb136e14cc609410982121f4a2bac9e71919157633789b70e3d08665f081d5043107a60f48bc6879b01a41e685648ab32f742ad855d087212e41968a1718610bce1798c988a7b249c0278a9c8a730e0c622453794ea07b2241ca4f090514ce2278be681d30d4c0748c1289ef348c5f0425b8c922dc2104c25b041101ce5f08beb0d7e13dc07a80728a53399473645198f7a1efc6198f468a1b177c2cc44df877e1ad20e0c1bb038113262dc859e8963053c051814c894b2f840dd8a2e88e32c9c4ca86cf119d118670e836c88772f9c1948a6c8847))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc0e48304818b18940ea83010c1608f45f581bd177208c454b85b1144a1cd4439406f949e224c03780c50ff62122062c08f0da6224c527806f060207540348703123613442e785dd047a06f43058beb0daa06242d888491096289417a8143018a11642db84fd0916221c1a387770e6a21ca0b4ca8702d103165f38113030217ca038c0a5054201c4062418191b20b8c194414380d21d8c5ee8d3702c221fa079cbe70ba901be5f3845300de106203bcd27141d01be27e830100d2243c037807708b21d8c5ee8143123634da047c873112606040798a4f0b8a10345f381570e2a20fc04787ff0be5023e0ea830100d2182c5f58bb903aa0c0403484d10bb2182c2e785dd12360a2c4ae8959068e16cc648808f110d0a2e2428965042d07ee27e86251022115c39341c989fa0c0403481c88303224c0798be703021ffc2f9418190e61714180806903aa13442ec85b907ce182c5f58bb9047a06f42068be70bba173c0fd808f150e17b40c0816904620be436d86df10b22f7414580ad11aa0afc1608141070223cc263861a83f72f9c20a834482bb05a45aa89cd0f61023e4e680690c162fac11e8be70be6000c311832905aa07ec273848b0dbe2f74196815d09b63474047852e83f701a411e81bd03f608c438182990dbe136c191815d17b917165f385c50eb218720abca4f060201a4280875d0ec62f740ab80cb06591d6644980f3149e07645f3830100d2106420a87ff068e16ec30584d1037a176448d895d12ca259c4bc8a3e8393066c3b181c9000a1fec03b8003065917b654587c88b8b224c07987ae897707642f6445783a208c2079ca4f060201a427e85010eba03cc0818763065910362e2840d0006293c5f38301112601a448d87590976201c3e5895904f6121438a875d08ae1e7c196440d80d22f9c44983450006139427187a303ca0bac402840d11aa1dca402cbe7110e13f404b85008f5f2f9c1a2861d08291d660ea830100d21c0c2d8800317ce224c3ac806908a6113c1f987af0ec61d023acc7a312a60d0c3a28d0711ee23fa2e2c069149e246c00185c50b861eba2e2c91b149e000c49787af1236013c2e244bb8006246c52788930eb2068427e8b5f09760d1c3d788bd116a22cc17047af97ba34dc05688ae8f47224c0ef83490c4a1d7a1e0cd8b0f6a394472c8e6d17c62f741e088131906319218fca4f04620c7a0ebc9c303ad1e6e4db8b5a8eff1e6c56f87a3105118167cc8a91036d16667368796882f3e643ea8faf084e2c442cc41df883a29b420b8bdb09fa299c44987448027004c00781df0c091da65ef85b1108d1ace5f585d7038d18f6263874a8bd32b8412b45b7912626f223fc927098e11fc51945919e5e1eba04fc893013d152e5ee84b9196913563f585fa88b716cc676420b84162f6a01bc68d006d075e52781d6877b1df402386ae876b3cc435943a397c62d9c4cc868f042e0bda1cac3e917b10b4606585e8859b0b4461e82cc871f190c184436997b6283406587688577175c5dd427f9f1a201212eccbf18e107de1248c70834b32ac40d819598663d0a04ac1f903ee19cc334803d17ce26dc6678be281032f74056836880bf18cc14d403d807a000c3688be0807b00f42ef8be0807b07dc160838f000619cc61e803d056a020402f8a750e09017e592809509ca1bf40d2805f0ee502565928095061e08c40ca85910a65025653081a50ee6017e27e80950ac22f7c5f087fb00bd06565ef81d317c102065f0838f03ee19cc13f838f000607dc332865f187a0b0401e8be3069e2dbc1578b2504ba020427286fd034a02ac3b98bdb09aa13f444985610a022f7c36a845a81030e3c1a781f70cd20fac2638b25000619cc61e82c1007a2f8c04081f91056180c2278343072a233c51b8bdb14a2069438f80bb103a18940ca427f94ea1c120cac4fd032902061c781f7007a0b0433980030b5e16c463185b3005206945f0881d0a3a346c07e403d97c60e3c0fb8673007a29d4382403d83f207dc34c82b5187a09fc17c89cd091608c4007800d00062f842ef8065007a0dac0408bde84ff170c5ed41f783ee098c130871d05762f842ef859684772f7403183a283ef2f840fb8be70e2d07de00181f70da22f820fbc00303ee0fa4049877309fa02545ed838f1756293c2b08bdf03c633845f085df05f618f430a89270dd20bd4467834f098e0faa0fbc69904761c740fb8be10bbe165a11dc69903ee07e41c78be3105617543018bab061e003c272811711ba22445f085df05f620740da81d30e1206646a6823b00d2136c092891b0a662ecc4688bb910221c142a58b5f14d629dc13f877f03e20ef41da85b70a2214841ba88871a4a0bd246ec00f0d3207dc3028bde91a32f6c5d58561149e1c3c559457797c62f9c38d8b6b0d9e1b24627429b853615dc486438f8d822f821a5c38f0bbe16920fccbeb0c8a0d2c5f0402583f20092467ca4f175d231e5278a5c8bab099430b437b89b217541bd8d4e83230644368405197c207bc4d180510f410fbe3f5892e82a32f740a883ee917f139c51648b18daa1652360c66f0d810efe1df89051c2a137a041c7fb01060bd23cbce510f2d22a66388812912f32f43cbc7971cca31c22dfc897198514ae5ef85bf0a55069e0d38be091332bb43f4423397c2019c1818232912b2f746c489db0dc1) (q (ReplayFast.packedGroup 6 0x20ac5ed8dff09be022463c8e6d03320b6442683ba826704cc10a43bb9ca2319445440bb97ce129c59285bd068a10ec19480bb0a0e025c04740359aea1ca4396818917560ee45f580f11c2a387418d87310f6e21f4592882b0cb23e341968be70ca63de479d88ef1f6e415c5ed806917ba362c3a58cef12e60c2c26380890e060fd48168035031220ac5d5832d17ce0ee45f580f117ba2f6c5928b67009616e416c84e909fa1cf42df8a550ffe0eec29240359e4e1b3448d87bd17f2183465587cd1f323ebc588842d006a2bb43518c891e863cbc0778dff05b2000c39e8515146e0a2e52885f283332f9c3298f8d0f9a402c5f58f791e5e06947a1828b033110265d587ed124e18da201c0690c322f721c4c51f19d90d9e4db8aeb0cb508365f38837136e26a4106435b8bae136434e432d936e320218dccad077d06260c48264860b026414f42e3907a1e3213fc27f15d909765f38f790ca6305a112ca51146d072652685f4833b0e7c3a840859aea137c5ed8c710109064e0ce819313c50626034822503121b745ed80590e96131c4db8b84831308945bb81c917d6203c30b883704ba08945ed806903b206244db804f170a13c431e425d97be21bc41c835b136e0c6a112cbe70c2d07260e48bdb00d2185c5f389b7170a131c63b874a8393175c112825d17be224458787d1039205e431d82e306ce3504684835a85c713b428b85130c26100c385425d8bae13b434e422597ce08920e8cbdf1bfa240412e417b975608c451a4157970e2e7206dcbdd0606000c196401d803a157400e871b17d60b8c4498157003a1ad406d415790562dac0bd86df1756222c0ab81d10e4d05ee00e8d1100d22f7420c80e081b705ec00e806917ba106402c80db10d62f7c0ec814482f7344400e405990422f7200ec457003a11dc034866f172a013c02c817a803b0074001423f91aa06d4152401d85c62f9c44984251056115c33784091e7611dc5ca85b11ae61ca447783051c2a38741b68731047e37fc26f8c790db2002c3db8c770dbe276c1f181ef205a1b3482b86531ef22fac0348a4f12362eac18f8299071220ec027830f1f1a21447288815118a02241fa87c30c1a1f342398d890cee33246558f991f5e10a45f383e3068a125c00e44299e4e3cbc7a18c890d4610a4216803508161e3473286aa88e71d9422c874109fa1b542d580de847f0c1436f889305c620ac23941f59562238446d81f5047d11de18286df10560b8c4498bdf08e70c7c3f78388860b115c5ee84b900d20c14070445780d2186c19584c700060c12105d01d203e082c328444d949e2eac241802710a510ce65e8796884b2f9c2ea441997ba12e4182420b95f62bf4105441584661d5a206ce1d111d05160a287eb0311085603481bd0b7507f60fe8214881307bc5cd43d58bb2177c4c5430597ba0c2c474422d9cca08b2180c6eb119631e2174c0ad064107d60fa885f05ed07ee2638a7511d1007600e85f303f6107200ecbdf089a114400e87ff05b60b541b9806a85cf1ed437d83be811331e404442e3905600f215fce6d04810aa664487fc8543224c5d08b6311cd0a665d581d685171b3464440899cca39b404483d484832f940238796846f1234671406f9cca01ba0d2cf2f0349084663c82110dd508b663c859883bf31e465e41c9833a064c39941a58fa60692037ce51110a01ba0cdc9bb0333415c7bc8be71f023e6c69d8d3d16223fec21687e9084a1ce20abc9bf199d027e7328e6d16e60f5402380899ca231c2037c797008e2f9201ec91b149e2eac0f7809f17ce01bc5ef830100d2055c3b1876f119e2f4c4a7804f139a1c5427d803d10e619bc5f585970dba1b7c18f85d9091602220abca4f17560c040348bdd1a6e000c4744143898e12e451941418706125c3fc409f80de2f7c449871b0da6055a037c91b175601bc52581d5013e2c9454d8a350912121c5b58636813f01bc04f876f13ed027e0ea806f14960c04449806917ba34dc04f860312ae334c4fb8beb0c9227fc273814102850626270892c82871534305409f813e199c0ea84e10b62013c2cd409f80de292c04f871b03120ebc21988bb17ba34dc4498069146e0ba40a1418991261b240ab41438eda1d2c1168d02813f066c0c9809e82832f7418080a318ae1bc45728d0280df2f9c0378bab149e2e5a037c91b00de2eac0eb406f97ce01bc0a1849b14ce126423d849508ee11cc0a0806903322eac3ff8c350482091444980690ec61dbc5e985b70e82272c0c486d5046e0af41768033088a0c3c05280ab0ff60d341754199860223a20a1c91b028506063f18cab0c09050e0378a67175628dc3b784c7060201a44748002828301bc533814108f22ec450784c70a46050a0a0c06f17ce05045d585b108ee161423d849b08e601a418084bb1236076426885d90b7606f43058a6711261c0c0c081b503ae11ec23b847300d20c043058beb024626bc11b840900ae0d741758bf305021dca0c0c5ff0e8e0aa417388e911661d8c3b78bd317921d0459585871282239a0a0cbab00d20c0450784c700de299c2918bdd015a0504001413b961e04ea0a1cbdd060201a40568141058903ce5888898818b136c0ef406f975601ba047c44b185501be5f38069011e062436a86d301e601bc06287ff0c4a075452788930b6217cc4a987270332) (ReplayFast.packedGroup 6 0xc0f7807b01f601ac2eb839080f72fac0ed85d70c8a24445418bd7028e33b45ee85d7071e06ec32280ad05f6000c0f782c10cbe345456d807b052e2f0c259855681f701ac5ee81bb0c8a02b465b40c583de2f7c1dc82fb00062f7c2d885c917ae2f742eb838f055e197c07d81a880d72f6c04a8003003a056c06289cd139601ac01e88410f8a07ec2ec815d085610820fdc15b03de0d1c0a385a082bb16cc2d889d080d72f745ed815b018a2f7c2d8842b1f6e10a46c587d70e5a37fc3da87310f6e000c72889e711de2c9480585d51056180c7bc90570ca635cc0568bab012a3cec17d8ffb03de3e343668a0f03f62a841158e1509be02241fa87c30c1a1f34213902d00d62c4c1a28bdf0b6220ac0f783ab074e300c0ae406b9ef23fec7c68f27079e22ac3eb87b50e62279c39687b707ea01ac444852d0ced10ae027880c885316c40ad81ef0b4103160ad891b17b620ac5ee8bab05f6000c4088143010210a451e891b0baa20ac3018bdb009e0f8c0a086d3149e0314406442992362eac5ef85b1147a013c406439183de0d1c0a385a0868f07bc027859682b72f6c00e8095000619bc160834702b617641c889cd13962104210439197b62eac52783ac868f19bc32f8665055e2f6c5d582fb000607bc2a483470b9e0e445928bdb17ba02b41fb8a4f141e07ec550822b09b6212c03b86d50c66317c21a434785820abc2a4866f028e20ac5ed88931756000c0f789e9068e2c94029403d939a2eac611803c88432f6c5d5882b07ee246c0798aa90c122a5c3e087a50399056e5d58003084227344e5884117b62f740568bab05f620ac0f783f701e6283c5548609152e1f04550815b0f4a13dc373442197b6293c1d64391975634620d5c42717f20602029c92717be074c5ee80ad05f6293c5078d3715420a4c26d8c13017e0bac2d5809d09fa014c1a180f503550d1e5d58d18836f19a482b902d036d03165ed889117ce16cc3038037068e0c4c062403d905627344e5823110aa00f40bdc7f1154503ce48d88911056293c226839102f501ae79d8ffb17ce194c7c68f790f7a18343e6842701360cb47978f990d363d0c7d7806b191203ca0c0cffb0d9a2bcc0c04391807a14ca1c2c4c300ce12c21a4cbdd0fe60e141e140a981520e4207dc92717ba175c2a4889317562f7c2d8882b000607bc5278d191a6e2c945f680530686113c4ba83510ab611d4317854706ea0d2407d8684879316bc1e4416197ce031c19f8a6d084210ac0a441478b5e16cc2d8802880a72f7c17a87fb00a5028e5ef800317ba05841818d370146301417a40a397ba028c0ad8146884b2f9c5ee80ad080205541288453013210c42f984a9053d0f161f1804f12dd05ce0b5856902e50c3618683c486172f741858558883307641dc42bb89b219141a8855b0575105e00e80348813294424d8522879f3c9c79d86cd158103ce3ad80f285c70b8c1e7440397ba25cc6c58cef111907de0fb877c87fb3cbc15943f980d213ea0e4cba303910b8e3be82e2857f1ca470e831b0dc20c0415f43d389b626ba1ddcb25072a20442728d0c875f2f943708c8307130d9c632438594a234da1b5ca6b148628da0cacf8d099e00847cc41219f1a1f643e68f990ca63ddc0d240218fb606543fe40198042007c00c8bdb019a0482029c05310950d9e6cf87a51b390cb628c809b0c1a105a015ce651e763e341168c711e5e00ac7a187fd1f32133a10ecbdd015a12e455c41f59cf239ec04b885d070907362428c1505ed071e576901d203e3eac57e857d039907067c68f81099e1f720b0cbdd00b6058406d41bf80b6182a04dcf3b1992026a0ccc4f709b5064e1fc83fd199d063e2218ce4831312fc4c384c71925061e5ee80cd0a9505f6285851a82db1374441415d92a60874295878f0c4a107209ec8d510c504ce592842e823b3cc47a18a18823720ac0c740979cf6061c73c406b82fa05fc323403583de2f6c0c48035012e2f7c3e8889100d201645b3882b0dba1b7c035811b17d62a1c58786a71a8206fc40c81f4823726dc5f3873d09362c941c440d597d633b426c8513150501ae5d5804f00d502ee47b81c681371b34655409780d22f6c01a80590dbe06245d5804f00d608c41878bab009e01ac2cb85dd009e2f6c4db8cfb164a202417d870317ce2f6c5ca85bd01aa0bac0b6865480d72d9c4158636806b06244158bab00d200d45ef87d105f601ac0e08beb01e2177c4e589cd06d621040de886f0f2901ae0c4882b175600d45ef82fb0fa22d9c034806b0dbe31dc27d815d17d6102459c84cb1706272c4e682311082215439a88b315a20724291891b027901ae01a8bdf03120cb45d5889108062fac07889cb139a21040c9886f075e1b941e98d4101361a9a01ac18917562d9c4158069006a177c1b383b917d603c44158bab080e046c5928bdb00d61fec43885070e3d00d60c48bab10560cb41dc8beb0bee196407889cd006a1b7436f8231205a04cc1968be717b6012c25380970e7a0b64001811c812f06241dc8beb175603c401a806917b60cb459286df04620c3c04b85dd0b9e16e402588d90175025e5f384a700d62fc43ff844b012e0d1420d41338a4629440cc873d05f6179c001813283333de46ba87290e5a385470e831b0e621edc43e8f270f763cec36687c30c1a2eac73288ef1f6e))) (q (q (ReplayFast.packedGroup 6 0x1246ba87290e5a00a4334882b0c062f9c04986531ef200f404a866f1f6e415c32f866505820abc53a8bab1e763fec0f78f8d17be37fc42687690b62074c1df891b0d9a102452280b30e6223dc4bb8c650f6e23fc625862113ce0aec805805316e60fd481687c30c1a1f34213818117f23c9c6a2804b0896091c1eb83b280a70efc7288e5911de32f470a84de8093170c01e4029812a00f453a8bab05f607bc5ed80491236014c0628be70052025401e8bdb00a6246c035817b14ea12fc2ea808880532fac03e85d70c8a06ec0918981092200a45f581ef077100a61a385890fda00a436183a914a22c941a28079051103164db8ad8811300245ed8bab10560494554899113260c7c3c28a970c4d01ae5ef80490b622f6c01e8a750c36013c406405385f607bc1fc801c80932f6c2e1803d97560bec4158003009200f45f384cd123601ac029891b10562eac01e8be717ba02dc17d80ad000601240aa81ef0c060994392881705ae09940f789a7032618aa035cbeb08022a0c59b830b1965014e5d5803d17ce26dc3378d20807b2f7405b82fb015a000c024815502a2014c062804900a6026401e891b011201aa062c09901cd02de2ee838e813316b431184a90ad9022604a902d0d9a175441586031ef22f740f78e511b161f5c6ba87bf0636396419889e70e5a1edc2098fb720ae194c17d80ad000605544b98bab1e763fec7c680892016175c0dd82bb077233b41c786b71bfa169c793889d0f76027c3e183cf0c1a3e643e68faf084e2c4454789831ffe2bb43ad82b31e5e385411c8677060a095a044c095205a1b342ea882b0c063de45ee81ef1ca2362c3eb8d750f7e0c6c72c833113ce415c17d80ad000605540a88ffb1f1a02242d085cf0bba01ec04a81ef1f1a3fec00182fb02a2175482b8bdd1ca2362c3eb83311aea1efc18d89e71cb220ac3018f790d9a40b404485a10b9e02b40aa85dd15761cb43db84131f6e024c329897315e6026404a902d0d9a07bc7288d8b0fae1efc18d8e590662279c39687b71e76000c7fd8f8d11de1fdc1308b151e4e1eec3e1860d0f9a109c4448a8f16223ebc7cc83cf16e632f470a8cee813337f444e809f07ea0cb470a86771c4e095c11580db025218840b040899b161f5c39683310f6e2f742098fb70ca602b40aa8f3b0b5e16c42d38f271bfa1eec44e87c3013e18341e787cd1f32109c7d78b11151e22245798b370132114c262829e80d7175441586031ef22f740f78e511b161f5c6ba87bf06360cc44f3872d0f6e104c7db90570ca60bec056800302aa05445d580951e763fec7c68bdf1bfe1da447785b105b216f444e808906920fd447f86cd057603ec68d87c32016188430687cd084e01ac15e8243048e0dcc184406b9f1a1c047938bf9205a060201ecbdd0092014c20982fb0006054468880b717ba0124029841300062eac0f7806b164a27344e580c5007a21043e2815d1a222f741fb8153021a043c08185a112161f7c2f940c5812a2eac02482fb000605445ee8053082601ac592891b015a05540f78bdf018a1da42d885bd003a136c1ce818f057a04241fb40b797d601f40ed85d70c8a06ec0b7838f0ba2053c212405385f62f741608053201606ec33d405383562c940ad8d8b0fae1cb40248bdd05f6000c0a880ad02aa199432f80e700a635d43df831b0e621edc2ea882b0c063de43378fb705820abc82b865312e62eac04a8ffb1f1a246c3668349205a38545798cef06021b6405b8f790ca63cec2d785b10b4e3c9c6fe8abb0f761f0c30687cd084e1f8c0db9025202a2a3c5888faf1f320f3c5b98e510e0d02de0fd8d8b0fae1cc436c872d0f6e17544158bdd05f6000c0a880ad02aa039c3018f7920ae024c32980951e763fec0f78f8d11de074c05b808907ea1f0c30687cd084e06045fc8f270f16112c69540b797ba0bd43fd81cb0c2a065c19f85cf0a5e04542d180b7064507ee6fe81fb0e3e1884728809f07ea0cb412c867683f7362c3eb87310db233bc579872d0f6e2f744b982571ca2022433b83f5065906ae0ad85d510562f7402482fb0006054405681550cca197c07386031ef2014c1608093175607bc5dc881116c62d7c0fd85a70356402c09c8645057634546a582508357000c5ee82af0cde02541d68a510786362c3eb872d1aea1efc18d87310f6e3edc2ea90570ca60bec4b981511e763fec7c685af0b62246c7938dfd14661aec81686cd113a1bac53986d915d21eec3e1860d0f9a02240d541fb97ba04e45ee829304a2058421c80b1022e23220b0c3430ae214c20adcd8b0fae1cb40248bdd05f6000c0a880ad02aa199432f80e700a635d43df831b0e621edc2ea882b0c063de43378fb7055e415c32989731756025479d8ffb03de3e345ef8dff0ed223bc2d8889d0dd6246c36686d90692022447f83f505760d0c3e1900b0c1a1f3421380fb1066188412387011e4e2fe4816818081f70d0c5ee881102721c7c14983ba81cf2fac0ed8645037605bc2e8807b8132114c14f40538aba197c160866f0092024c17d8bdd015a000c0aa8bab105607bc029806b164a00f418787c5152e1a540de86f50c66039c68d8161029e054c1b980bc80a7224c16082af0cde01245ee8bab1056000c0f78bdf0ed216c40e98d19164a0fdc0298737067223e2035ca4f07590126415804905f6) (ReplayFast.packedGroup 6 0x2fac04981ef058a1bf402b84e509c620ac33486030b160b0415a867317ba031c1498061098e2a9c08380ff00d729140cc85f2809b2f6c337832b007a02545ed866f003a20ac01484e717d619a426582c50ce604945548609140e03cc48d83f70f4a15143f787c11632073201ec06b10562fac0148bab0c0600f4026809317be0b640f78c630ed2213437e81e114ea10242828a4512ed013601e8093175600a45ee80cb05f62f7c16c81ef18c6138c27286fd018e2c0414981e10e6e11fc2828d1a807b2f7c3298dff00d639941998d73077e21f4026807717b60074415802909ce2fac265809514ea00245ed891b007a12fc4a182a080ef2fac41586031ef2415c5f58d3104160ccc3968d73077e1cc43db8f270f7620ec5ed801d112623bc805802903de3e3463180951e76170c0048a7506561b3448d804f0f8612fc72888510c1a121472c8e1503ea1f3473684df16e640b463883cf10263e6479782b303823fec5b381c90f9e04bc0d0405386ce0f02026c05317b6293c5ee80ad016e0bec00e8893105600a42738beb00d6132c5d581ef0cde0abc160865f058a160c04586d1172e281c48d861b075a0fdc0268d3704360a4c5b186fd0ee613f423e816300ed014e5ed8a4f17ba02b405b82fb11262eac0358bdf17d600a427381ef0006318c2718b97123634dc0a4808105261bf446a877305a60bcc19084fd05b61dd4280847d0daa0594051867d07d618cc15e8bf506e6014a03bcbdd17b6131c64e8a1d154205243a2847d0a8a1b540b283171632300c5fa8633031d01ae01484e080a703d4076404d9236293c51b80771542136a01eca7517b6293c48d84bf128a264c4ad8434806b01840f24029805207bc01e803517d6191406a4035975600a401a8be716ee20ac543879b009a00d45f3803d00f2000c0f785b1171201ac376404d97be22443e8824d02f22afc2f38052807b00d401486730cd219bc415820c806b00a40f7882b16ce01345d5878301aa00a42ea80f102d227344e5803d1082025401487d1009a246c5438b67105607245878035108200a43e88891170601345b3882b012a07bc2d883b9073a1a3c20b812f1452039c4c3403590de0d7c0758795006a2b345688abf130e24dc558403d8baa20ac026891b005205a45c18b7d16ce2a1c0998783012a01e40f78bdf0ed216c416c839d109a072420c84db082e063c05780ad17ba1a4c53a88b30079013617d81ef0582027c33785d50ce600a407889cb139a2c940b48b6710561e0c32f866505820abc17d80790006023c02688910fa21cf4587884101f219bc2ea867301e227344e588410e7a1f4404a891b0392000c59282fb058205a40478b8316fa20ac3018b670f060abc42a80fb14ea22cc1b5891501ce1d5207dcbdd0d7e02b41468515051634da07cc9df10de241c3ca81bd04b610245ee404d92362c94049800303de2f7c3b4884d0b62074c26d804d05ea0d0c68d85170a4a18840f0821f05d6091c1a6811901f20dd204fc09f17d5039e5688794809b01341a440db8b4e173c2d0407997b601e4073802903de20ac5b38bab0f06036c06a807901b6051c0f78ced00f22f6c07d80db0052105c03c8bab03de02540a3839d12362d9c4158783015a06245b3882b17b6224c30d8bcf131e26544b187cf074503ee1958bdc81cf34445f340db85f607bc160809f17d6000c5ed807905f617541608bab005205a40788b25011d027e2eb81bb05761af405e408f8c360cac2638bdd01020ba203cc04f0cde2f6c4498029149e01e4337892e80f32f7c58786d3105a1d142e9870f11b60d7a035c66f0fee118c497405396d6134c38982ec809309840e9403d8b0e1792014cbab007a00a4026804917d6175c0dd864505f607bc1d4404d94ea342c5f38409148a23da024c03d012a002448d8a7517560bec4158d0b17ce17540298125122a01ac04a8053205a00f470a8915024a224453a8bab1a162f9c52280290812175404980090092246c41580031ff607bc1e2804f105a0d64406892f1a72219c6fe900b011e27344e5823110aa2104245830f0f8a1f0445984cb0e5e23042c3804d10be1794312806900f22a92047ca751a162f9c3298f8d1ef21b3479d800b03de0bec72883b70f6e3c9c2098d89063a223c4f387bb0f8618343e68e59197e169c0278359078a12dc0928409148a23dc2ea90570132024c48d80b309f22ee440886b91aea2d7c4248ae9013e0f3c7cc8079011e015c46a82eb05a6062c16b85210875023e17a869b0626070446082b3030a023a035c7ed0a6e0dac2bf89cb00d608c2047c6771e5d01e65f3833f1002107c20e405380522eac04a803d14ea342c5f38409148a23dc2ea90570126194c7bc8049123602cc79d800303de3e345ef8dff0ed216c43fb82d907e60ccc1ce8261109a394415d88490e5a0cc40fa900b0c421edc0298bdf0fee16c404c81ef078a013c25b84ad0676091c48c88d480a73edc30d8d75077e014c81689e716e601e40478f2680f33fec3dd87bd17f218346238180809301245f585d7037619143378029007a29d45d582fb03de342c3828523164a294447b83a88093012401e8095001219bc3348a7517560bec415812512361c1448a836b0a6e272c118848b00d721543e28695099622cc3aa85870c4e325456185e516121d3c41282148093)) (q (ReplayFast.packedGroup 6 0x37f4477824e83972bbc379823c8307060c5ed41ad84f606b20e1cb0519890246048866d17c62cc45a281c317b6293c0f184e10b6216842ea822883872f7c43585d517cd06b60e181ad05ed060e38a81ca81232f6c0c184e10cd208344db809117cd09a60f7845a83072f6c5f1818317c20a64001425b8efa096641e823c830719ac5f18be113aa0b942ea825882ff2f7c0c1817f13b22c3c2e3425997b62f9c38d8a5f136e03e43a2425197b6263c24286750901093e7288cbc836f07540db424d96060c0c43d424b9f1a194c1b1424784722c42121cbdb0e1e1d4a11ec7910c1d08e63298c428463194c3ea40078c22001c41440f38bba03ca0e6cdfd1ae62f6c0e881cc83ef12bc0fb422180d61ac210fcae101910876339801303f5086e5ed8c1f17ed085655686730d82177c0f785971952249c46341fb8bbe07bc0fd421197b6002444f8828826304c41f08f770ca604b2054cbdd06060364054420d923628f2105c0dd047505de198810880ab367c6ce869f0f4e015209fc177027e1bba0fdc71d0b2d07de24a8492830f3e347c08195030d07c63be83b483cf35cc44a8bda823b04747c041879f2a061a0e3cffb1f1a065408a8f951622109c0ae81c702b107966418cf483c323945878cc683b72e5c69b876a82830f8c3378140839f40040944161825605820e6c69f0e45072e3c0845882e717ac57f41599ff63ffc09489130d5a00440b985ee810302b430884b315ae02040ac8af280ab1ea402a414f962210b40958c9f020e40940a785ee83833de45f38165038106660cc82f483931d844f3408d85d60e54046416d97d605b417541c18136183407e41b7848a06da0dfc7b506ae0efa0dbc303037d06be33785fa8357137c1ab8cbe81fb3e3432980fc83431ca41ab87d6833f40345f58ffb0bd6056a0c4cf3b1e4e2fe4035818880eb00442f74071849e01d4038419986a229920cbc68303ed064e16b82f0831f09845e341899e5e04840ca815c81fb1f3407e41878e9a0fb40ad408b9c4e38a4573825704a6022a0c0c5a919f1058e5f383290946106a047c029011d051e0c083be828b399443e88430585028e63885e91119023e1328bc4811711942358bf480b33e847d1846908de230a014c0a30d6a000c05189ad011e051400180a302c6000c53780a3135a2e14333808f01161c5c44888fb17ba0164027882b08262dac03483cd04d200a40f8814682c72f7c0458c50828b2eac667408f8006028c0478c5081fb109c0b1408f97d6175c26c808e8033006451940a38006028c5c3818714e2270c5d58be7095623ec00b85d501861cac2938a450289028e5f581bb17560bec0c3800313862f9c0f785d71a9a028c07e41878006270c5d58a6f123628cc3378be708262f720c2cac9155613ea0b0c10702c10606465846082f71ed4465808882a70cfc53641458dae11542f940cd8fce054a053c6fd1059022e33384e117ba03340ec8145093e1a7406d80a7080a09ac04585dd0c5a28320b1c8ad02c505e600883dc82e70c1c0b4c7e7023617ac80541199ffe04620b2cf3b0d9a1f0a047c911011d058e3f18b11020e30940b0c22f204a053a0aec4271622056e3f18c2502a7041c81283dd029f1ab4008414797be1ecc63a873e826310447d68326825b3eac205412b96161f92094cb0b202d046e54787e482332a3c80b41159f321f62087cf991f61042639687b68017002c3db4107a0ae1eaa081d0570f59004682b85e0801b00440068c0110a225c401940ff81b2105207dc00d06fd03e6639857681eb307436140f38c860c32078c011043903b60ec83b881d71ed4108406f80de2f8a073c1770b1d035606c85aa8133197c04c402587260092064c0af0e0d031e1bb8220817700341be40af877e1baa051c49b07c602ea04fc4d90bae0f2204ac19f04f20bda047cbdd015a076c0c3408b97ba12e40a44089864a0db203cc60d0fa901de2338bfc80d73c9c1fe406194f61592026c4bf025a262a01ec1730ac605aa014ca6f123624ca00ece1519621abc73c8e7b012e193c42e86468013286c3ce877e800700a426c800317ce20ac5f580290c061382001c01d1756018453a8409148a02545f58061001229d4415802909ce13842658bab003a024c37e82f905f600f4092891b00ee02545f5803d123601840048a75105600a427384e10996180c5d5801d01261bf417c8003009a0bec04c84e518c622440f783c5009e12b4428859d00d6189427589cd139608c44208b3f039e1f0442f881480d7015c48d897700d606bc1b9800704960b844b8823c80ef0dac3828537139608c44208b3f02360b843aa8627097e2c645848ac3190e0852030c0291756007400180930dfa0a4c2638a450052007404986fd17ba0184001829309ca138c17d80c717d620ac270860305f2013404c803d03de01dc2c680c90dfa2f7403084e50b9e1634094862100d501de5d5882b09ce01dc11884eb0e3e04aa03bcd47167d01ae3198130803b02545ed801d0052138401e8beb00d629d448d8533011212fa035c029175600f45ee8bdb09c6000c2b0891b149e13f469b8b970b560a4c37e404d809a2fac41586690cde180c01485930b160b1416082b50ce600f427381ef01261bf417c8057123601dc53a84090a6e2914354806b167e073c68f84f703cd01de02680290b26) (ReplayFast.packedGroup 6 0x2b7a012c01317b6099c5f18b670b822f74092891b027634bc0978b830049018e0318be301f221ac5ef413f84162f7207ccbe100c62f8c009826704ca0984131871d043a13cc2738a2c80c72f9c07c84c30d322f6c527801304c2098c46a8b030e3a018a07cc0f917b60cac5ee4137950e2c5a09acf8d0ca622b2031c013188208ec5f18bdb015a018c0a6894d0f1210d207cc6c117c103de620894911a9039e2eb87eb19ee04d466840cd9ae62f6c5ee8d8913b61c8a05ec77d107a02f2060c8ef10f102f67c6825c81133e0c7c681a5115a332c3c68791085a0222009cbe117b6004c5f1829900050276325848b02ad014e6c58e651ae6137c7288c7117b6014c33b4091965a219a009c01317c502260968036809f19bc12a8174806f327c066867302c1004e5ed8a4f013a2f7c36988a1002602444e1804f006e2e1c00b8243018619cc3a2868d155207fc48d848b01122f9c5d285b5024a2f845fd8bdd0f0a1e1c073895a806f2f6c527809d1236004c5f581d70ce62f6c5ef88a117c20bec01b409d802629bc4e18bdb149e07fc4eb8be11136123c05e4089970e09d465c404f8122004c4e18bdb149e2f8404e8be105f6270c527804f01122f745f582510be21ba445f409d97be22843698243009e1b040f78bdd094a335c5f5807f0ce6228c06c81fa811313644bf891b10ea19cc07b407f827e030a027c6c10429004e044809100fe40b45d28b9f195219cc0278bdd05fa362c009891b0d9a3cec7c68bdb149e3a447938d730e522f8470a8bfb13aa051c7db82e50e622e9c0848a690b961f0c04e8bdf1bfa1b4c435868d0422137c5f38f7901d6194c30686d90f9a32341e788ad006e402c0ae814f1ff61ac4238867100d62404116403797b62f7c3698be103de267c13480370f9604dc399409d97f62f6c48d8a4f174e131c44d80d901ba1bf44ea82e5016e02b449781d3160603040a58be701f21c6c1c6408980fe19cc0278bdd17c22fac26c864503de33fc44d8a8319da2c0c28889f480ff004c79d86cd1d223c9c6b98729013a37f41df87310212172c3e18bdb149e2f7c45086d301220224092804f17ba02b417e8d8b12362f8470a8bfb03de137c7db80eb0db232345fc870d1a6e01fc4358aa90d1a28dc5cb8f79014229cc1e78321205a00240c38be1015a191468a82bb0bae2fb42a94187a01603f47fd847102fe19c20a5c1e305b60b54155892f01b602fc5a541179b162f7424681e481032f7417e8080813b2f6c0488013123602245f0804f17ba2fec03f86531f1a3cec3668e911e4e35cc3948e15028e1cc408485cb0f86269c7bc860d0f9a02748058fb711de362c72889e71cb232341e788ad205a093c358806b0a5208a2057c4d318c102765f081e3015a0bf432281dd036e07cc01182bb0d4a0d541ca82f5011a2c0c04e4089809e2f745f5886317c1013e009891b17b6293c195804f011219cc6548b9f174a02bc5f580bd17be228436988a710d62aa434685b517ce1e143c3821b0366039c5f0408997b60cac0448bfb17c1039e19583e3009e29d448d81ef178e165c23d85d912a6205422a8af710ae1d2205ecbdb1236293c49781e309ca138c32b8bc717c102be02784d910ce2f82044c11701222f6c009866317ce194c7bc832b009e29d469889db12361b3479d8a4f1d223c9c6b987291b12022408b80130b622f6c3318be709f2272c592832b009e29d448d8be105f607544f682e505b60b540c185c3035e03cc43d885101ca038c23d88150dfa16940e985cf114a052c194833f0246254c20e80e7042e18945b4875e81132f7c6fe80bd11421b4c0928aa90d1a0efc56280af205a402c2da81b315be170c5f08e150e621b640f781090f7632342cb87c317f20f3c2ec860d0462083440a808902fe3cbc0358186822f2fac05ecbdb0656013c2e184d910ce2f82012cbeb17b60cac02781af17c1004e0098025017a062c33981168317024400981f9004a02f45ed80ad17c212f403f86990315045e5f08cd7015207ea05ecbdb17be21ac5548be70f1202b4261869905fa2f8466b806716060532012cbdb0026293c5ef8bdd114e13f4012832a804f19140dd82bb051e02f2012cbe110d62f9c34c83fb0cde07a4072811680272f6c04881f9004a08f4009802700fe1a640c5c19117c1004e33988750026138c60d402797b634c411e80ad09860bf40128fb703f23e345278e9101223c9c6b9872917c2385411a81d511de019c0a3900b0e6204242e58251004e01fc0c586531ef239940e48c8d0f7a18343e6902d19ae338430086990d36319458182cd029a0b941038e510f1211f46ff84350e1e137c364822d18e22da479781a50efa066a128c67307fe0872127cb11085a053c2fb8158847b2f6c012832b17b9062e5278027136e14f44d488bf18c101fe5278be70e3626dc5b589a90c522ee2012c04f096a078c2d8866f059e004c1ae859700fe22942ed827110f6062c16d83e30652124c24a82ef0c660a6c2228449015600920c3cffb030d00960128a60845335cc5ed83af0865062e0f18bdb17ce297c38d89b704e20b2407c8d06822f2f9c1f186fd17c207bc17d8bdb0bbe293c530834b114e06d40c5811709fa353428e8521184108365ed88a10306240441182510ef506e632283930e3a06e42fc4089811231e47488797103e)))) (q (q (ReplayFast.packedGroup 6 0x362c5f185f71cca40b473680370452088200ec01317b600242e1803317b900265f18025001221ac5ef4009804a00244d88be30026099c620826104c62dec5f081d50fd616140ab8beb133e271c027820504e100265f1802500c2018c3668f3b1d223c9c6b9872917c238540a387310212172c3e180131ca2279c6468bf90e1a3964131826118822f8c0128b6b17b61c6c52f826711de021c816801d01da402c02b800917b603845ca89471162037a004cfb7065626dc6c58bb9174a2e7c00482291cca39b2004cffb1e4e018c79d8bf917c62f6c012871b1d2235cc797806b031200840e3901d203e00247c18afd00aa20f467a8dff11421d0a02bcbe1003a03b48058ffb205a021c47781d500c61b3479d8e911e4e35cc3948e15028e1cc408485cb0f86004c72889e7191a2fe43868e5904c609846208f8d17c62f6c012871b14be2f740f3886b065610cc3f5808907de2e54797806b024220f437e88a5032a332c4a5805707da056c2ca86cf0d3501864358bde803b021c5f088ef00c61b3479d8e911e4e35cc3948e15028e1cc408485cb0f86004c72889e7191a2fe43868e5904c609845f1802516d62f6c38d826703c22a1c6ff84df08663cbc0358121032a039c00e80b703aa1fac0708cfb136e09c4594892b0d420b6c194864907c6328200ecfb70656246c36284cb00c2362c5d28b9f1cca09fc260801d03862192073cf2700c63cec7488d730e522f8470a81470e62004c72889e7191a2fe44778e5917b600940f08dff09be10cc797806b032a1b3408485cb0f861c34090902d010e075413182611f1a2f746c489db065633d43f5883d1f06332c7ca842d17b6276c03181e11bfe17dc5438e5117c62dac38d8a5f0d9a3cec00982671e4e35cc48d86c514ea21dc26584a1174a399448488650c7e16cc8058851006e07d4098408797c20754009826318822f6c5f584fb006633fc4cf85d7010e2f7446a8205065603941384061a05a093c80580ec804b2f6c0128061138629bc527891b147501865f386531f1a3de403186cd1e763a447938d730e52004c72881770b961f0c30687cd06622f6c012832b1b162f747db8be304ce2f8470a814713ce396464683cf026a2c44216902d01ce40b45f380631ef23a446b98729002639441988be11c2a051c4f38c8d079e04d472c81ef0ca63e343668f3b1e4e05dc2e587c30c1a1f341318261188201845ed80250656362c5ee8fb717c623bc048900b049e1ac403582291cca39b2073cbdf1bfa137c05c80c982b21ac40358241086603241cf89010dc502e65ef88a10da6246c5278b67161e1f442e089990a85024632280ad03e61a94046406180262f6c012832b17ba00ce5f08beb04c2098c0f98cff05d500965f0802500662fac47d8b8717c62f6c0308bdf1142004c0f7826104c61fac04887cb0b2e17640fe87191a72068a048c02500c6004c13082630fd629bc5f081ef00c200cc5f58bdf11f62f8c5ed88a10da6165c2ec891b13160244242893b0e2a1652048cbdb17c601845ef88a10da62f8c5ed8a4f035900ce019801317c2098413181f30fd60242030c01304c60984620803301c200945f081d504e21fac0738a6f17d623ec2d883ef172a165c428850301be0f340de82030b7500e65f08245149100ce5f18bdb004a2f7432580630026098413187eb0072004c13082630fd631040128bdd14f6078c2d88597125e0d744e385d909ce1bf44528beb074a0b2c47d81bd079a16ec101803280732f7c36988a1007213644338be080732fac5c388fb17c207bc2cb85d900c21b7c2458767081e08040318bdb149e246c13c82fe804b00945ef803901c2078c4698be707c6004c5f0830305960b6c1308263016e1fac0fb8cfb17ea0ca409d408997be2f844778e1517b62f744ed8d891bfe3a446b98e5119e900e65f386531f1a018c7bc8e911ae61ca40128dff077e1cc45ed8bdd13b63624562868b0db232341e788ad0d9a3cec79381090b961f0c30687cd17be2f844778e15103e01ac7c0824b085a3e547288cf5107a1e3409680391ff63ffc094891302d2040c1ee8011205a1ab201ccf8d1ef2018c6b98bdb17ba276c0128dff1b122f7c5f088ef1d22385440f806b17ce194c0098e5119ea20f413182610e520efc3988ac50d161b6464686cd1e763c9c08485cb0f8618343e6902d02e613548058088804b00940708be707c612e45ed8a4f0026098c1308c4117c21fac07981ef0ff207dc2cb82710932173c05c85d717d61764031891b015a2f8c5ed88a10da600e453a8aa9102a1e243b28313029a213c02d83d2817330bc05c832906e604ee3198ca0804b2f6c5ee89db1b122f9c3298f8d1ef2018c3668f3b1d223c9c6b98729002639440bb85cb0f8618343e6833104c609845f18be11c2a05ec37089e7191a0f3c45680251bfa0324120806b1f02092c7ca842d027640b43f581ef02b2067c2cb812d0bb21e3448d883d041a33d209dc01317b62f8c01288a104ce1f445878b67034626642e08213090a03e648d813a804b2f9c3298f8d00c63de47488d730e5239441988d8917b62f744ed8be102f6279c64683cf115a396470a86e10d9a3cec79381770b961f0c30687cd17c62284477843300d63e04125842d205a03e45f0801304c2098c3f58585004903e67fd835b2016293c0ad868d12d2) (q (ReplayFast.packedGroup 6 0x39947bc8a9f172e34dc3a280a109fa005437e804900a5017e1f283e9047e0e52029c00917c6000c00f86fd1f1a194c6b987291ca20cc408a89e71d2201cc5718c8d110a0364175844b066e209c14e85cf17ca017c04d86e1026a02d4588877d085a04c4083401d801e2f9c5f18be1000601045ed85c317ba05a4805866f1f6e3de47c686531ae61ca472883311c2a04544f38e9100e62b8c64688ef01b219cc7328dff003a014c04d8135162210b4031811d1f2a2bbc08340639b1639445f18d7300c62f6a0b9cf3b1cca2f8c15f817282f32a8419041698012007c0b44173920605ca083cc9f0fce03ec083822e82e72b7463640ff97c20bec10c8ce109b6177c0ec8009015a18042e68cd7003e130c1ca8721088e0a0407f41698012282c09e404197c62f840018bdb001e2f9c0048041065605a45ee404180120d140f185b9092e0d74020817280bf2b8464188df00be0bd2020c0090706246c2dc804101ca05d61d98997001905ce0f181eb02e633720b4c01f02f230ac1c0816880bf114402f416991aa05a20b9c1b502e505a60e9824c81ab04ac0b440c580120e0c2dc81e3136e03545a9400f801e03143398bdb02ea344452589b717c2002400f81791856246c1c081eb0cae23540e9417989ca138c58181ea82ef235460d4175801e03143398be300122f840018bfb06e2323c46a400f97b62f741958be105f62f8c00181e3018a19cc5b58bdb0e3600242dc8383199a334464784e5114a3374525894711360104007859504ce08ac37b852a82c3327c3f380fb07ba041e00880fd020e058447540c597c603645b58bdb018a05d452589b7075905960b2801082eb008c1cd89b7177105ce07280e311aa0a92062c0d917c62f745b5802317b626dc0628bb902df24944918b6882d303ec07e817881b32f8c5f0800302d219a40f7830301b200242aa8a2082d317545f0866903de2f7453a8bdb17ce292c2708009136e178c5894165984a03f20b0c1731ff5002e1db800a82bb04243b0415b83be1e5a0accf8d0ca604a20a7ce5102ed052e023877c81b309bc06c82c681ff0d4c1a780ff05d504fe17e813e82430aa409040059c2a35cc6fe84df000a2f82094c6cd01e1045e79d8c6f0251018e67a811700c5051e08e8f9482772f6c525856b084504c6340811d9e760472077c3df006a08b40778e910006384a094c6cd0551039e32980e6824304d458841158e52051c5f0410997c21f5c2064107a04e328a081d025020503f68128ca281f740b408340f38c1a0452078c70d0f9903ae38687d481cf1f1c3ea40e18cf23e0a06fcc891f050356273859a81932b2c0c24025804a2faa060cc2f17b902e60dc8bea816b22345f0400f801e03ea055c00f01e1027e4188360802b005406a408987ea0592039c57502c9008e0118beb09da01ca02ac05517b5021e26c882c80472f845f580230ce6018600480368047008c5ed8061004101ae13187e080c70e243be406180122f841c1866f17d6219c26c40558d8e21a201ac17b17c1007e06e80348037007c00d8beb03621aca027c2fb17d606ec32285d70b5e13640be89e9103a0e1c22588d50d0d008e5f0802300062f8a011cbe317c22fac00480230ce600de2eb81ef09b21ada016cbe117d600cc431402397c22fac5ed85d703de008c13388630c8a06ec17d805119fe267c5ee8287051e02d4055802d0b8607a2011cbeb0012008c5ef832f1236013c5f5802317be2f6c5f0803712360c0c52781ef0d4a02b40ed404f934e2f9a01bc02317be2fac004832f17b60cac5ee40239a6a2fac5f08037001207bc02783030bae008c27386b70cbe199402b8beb12362f6c52780ad03b5008e5f58be1006e2f6c0048e9103de013c1958d8b06063edc2eb902d1ae61ca470a81470e62042480684f3004637f426f80eb0db232341b785eb068a13641bd85af19da27a432f8665074e015c02a8ffb038219140288241057605bc728821e80af21145f0402397d62f8401b84f317b6002474881ef009e0cac6c583031f6e40b46b987291c2a051c3988109201a23bc01186a5036e17ac0d4834506f60e9c1d0819915c21b8434586d9191a0dbc02a8ffb0382394444b405596ce04cc58e404f97b60cac5ee40378012027a009c8510e32166a004cbdb00260a64004401397c600240018be08013004c1328008804b005c2a0401d97c238540604005839a0014051400997b60024339801d0cde0086527853a803b0024339801317c6099c00e8b6b004226dc5dc402180262f6c00485c300662f7200ecbe70ca63e347bc80630d9a3cec7488f271ae61ca40098e5102ee172c3e1860d0f9a0cc45ed80090b86362c5ee866f1f6e2f8c1338be11c2a051c4f38e59191a0f3c4568b11085a00947c68be70ca6018c7bc8e911ae61ca40098e5106622f8470a814713ce32341e788ad0d9a3cec79381770b961f0c30687cd001219bc7db8b11085a3964131826117b6170c6c58bdd0cca197c33982b905620244477900b003a3fec81680fd02b240742b986b1168e0084035402597be37f405c84df205a0322010c6e108650076009826100120ac4131806317b6170c5ee8be7057202448058be111de3e343298f791d2235cc3948e51066238540a389e7191a0f3c45686cd1e763c9c0bb85cb0f8618343e6866f1f6e2c442168e59003a) (ReplayFast.packedGroup 6 0xccc0a28c8d01122b8c732900b013a19cc04c8f3b012a3edc05680b706061b340d581bf161e11740378b6919921b2c03182df18de06344d3801d04ce0c0c3248b3b14c628cc09c839502f100765ac801d164a23da00ec08f134e2f7c3e88b0f0e6604945f58a87068a129c0148e51015a3a445ac817f164a007402b8e791cf619fc42e84850bca29a45398aa10a6a319202bc77d18e22b9c12b808b17ea283425983d709ad00467c686531c2a00a4728800b1d220edc5ef8dfd06660514646805d01122b8c732808f0f1601fc8058beb012a3edc05680b71ff61b340d581bf00de031c62a8047002101167c686531c2a00a4728800b1d220edc5ef8dfd06660514646805d01122b8c732808f019600243c584a701261bf403f900b17d607bc04e86730b5e0d1404c8f3b012a3edc05b86cd123604940d581bf00de332404d8063026a31bc5888067085a01b47fd8b67080e2a1c36281330996128447b8b83008a2d9c339802901961e2c253809300fe2fac5438133015a02dc18181ef1cf239ec1518567181e04bc02b82a712f6298c27e844b0682058c69f83db0765015e166826104e6112c01889e90bb22f2a022c77d18e2389c714848d073e2b9c574825312ee0c542fe40119f6e3e34329800b076e0ccc23089e7191a02245718427013206ac00880cb0606407480f857315e615e4022815100b60cac0af83688023056c00840099bfa2f7c70a8095035606fc014805d0d9a3cec70a8e5100163a4479385cb0f863e3432983b713ce32345fc80f1123602547db808f013203547bc89b7148e0024732806f12060aa409a8b11085a036405b830303de015a06cd00b01b219cc51a40d9811e2dac4db812512361b3479380cb03de00a47488ce705a205845dc8aef174a3e5406f83f100ce01b47fd8b0f002500260658033113619cc00440d58d9a3cec70a8e5100163a4479385cb0f863e3432983b713ce32345fc80f1016e0c0c0f7806f1206018c02b900a80cf407480f857b15f6065a02bc5d703e6191402b835502790176056809301960c0c0f785df00ce0e14261823319ae173402e82f5029a1c741a7836508822a9414081050a1d033608483bf1b1631746ba40c7884e3cec6648063013631bc09a877d162231c411b806c818b1c7445f40a98f160e5446b40a796ce04da04ec6fd0139027e4e18093012a1a245388705019607bc0148673031e07ea04ec18f16290256337841280ff282c09e407b8ae601ec579401181360042039c90317f20052029c10d18ba050c0a4402380da240c0904013916e04bc4324009923628d2001c023001219a4339800317c619bc5ed89c300fe1c14500809e8013004c004805317c101563a68072802b039c2138c6d048e01b2009c00313862f6c009801503fe050400440138012000c5ed89c300260e0c0ff401380aa02745ee800317b62f8c3258be105f607bc01180170916270c0618a7b001216bc47d8b87101a214400984e309ca029c5188a27114a02544a3885a814f000c5ed89c303fd0276004803717c101562ea8014803f3cec12089030199001611c8427000900560018be7014e26c45f18b6b00462e1c04e8bdb0e3602a400a8a4b00aa1cec13e801f19a634bc65c8923062231245f040a98046000c5c386730cde2cf40b7838a802b2f7c0018be713622dac5ed80a91a22292c537802300062e1c00480c503c6005467880dd14b103162f18b8e8153008c0018b8707360312053cbe10cd2000c5f38bdb0012292c4d68a6f0bc6350a04ecbe317ba2f84054800317ce26c45b58023170e07bc004809d070619bc3fa81570c6a099c44d80e501c6029c004409d8006008c5ed8af5002e248c5b4809c81532f6c001866900122f9c4d68bdd149614e45f08d4280eb2fe4481806280e70fb4036cc25023601d2031c6531f1a0aa409a8b11085a31b406a400f9e76332409440058fc60012001c003001e018c5f08bdb00061b04195406397ba2f8418181ef0c02177c11980670152130c004813f19ae21fc175806d018e136c074400f801e34d45ef405383de1de2020c11900c100463f18135000b03ec58881650bdd000e02086531e7635cc3948e510662003c6fe83bf13ce2f7c5f180d91f1a00247328be11c2a000c26f8e9100de32340398cc902b200445ee8d8b0282014c0028fb72016018c5f1800f10d62f7a031cf79013604d4588842d00c6047406acf9515de0352031cbe30296018a02acbdb14960152008cbdb00220caa06ac1610ce6041a029cbe10012282c02940cd8d9a31b2050c12b00eb03f4081807480c3058406a900b0bd500465ed89db001235cc3948e510662003c6fe83bf13ce2f8c5f080031d2201cc79d8c8d17be385426f806f199201040ac8e6511420364011866f028201846c480cd20160ef408b81350142092c216801110d62f8a008ca4f1a62060c453865109fa1f8c07d83dd002203f46128ffb105a141c4f940a197c604744358f7880a707cc09e4041801e34d45ef401f97b6292c5f1805517c62dac5ed871b1142008c54a848b16d2083c09d401d97ce11443108633083a349c112401589ca138c0bb400f801e2f9c5ed8041002a199432f85c301fe2f7200acbdb003a1b4c5f188a1001e2f9c5f080410b862f740b4900b0012007c0568d8b0cde246c5278fb705f6197c3328e150ce6))) (q (q (ReplayFast.packedGroup 6 0x20f43be8e151bfa2f7c5ee80b31b1232fc0e88c710762006457487711ae9001e654800917ba001c7bc8a470c3d001e020800917ba023c605801700723de43298f27005a3cec0148e91001236243eb8673171a39441988bdd1c2a04244f38c8d17f23994442800b1ff623ec7db826304c2023c6058ba5173e32a40a785cb0d9a1f0c53a891b0166026417d81ef079e01e4213801d01da16c44988a3b2016034c1568a5114861bf41ca88f70b420e742ee83cd07aa07d4381899717ca240c00a901d203e1a6c003857b0086020a020c0090ce63c9c0168bdd14ea246c0598040809b07bc0148b8d04c609843f585970bba035c13885cf00122f7453a808f11f6005c1e68039008b0b5c3f580d701320f141f18329095a277446181110c42054c55240419f1a3cec0048d890fae053c0148e911e4e172c36687c30ca62b8c5ee808f065635d47db8b8d1ca20cc41318e6505f607bc70a810913ce22146468bf9008203b42d889312016034c03186fd12060e740fa8be480831f5c72883311c2a04244f38c8d079e04d47c68f3b029e3c9c2e586cd0f86194c5718fb7162210b45fc8e65110a2f7c6fe8cbf001e007c4818f9500c62bbc80580610bae0aec02881cf053a028c1714039970e2e74436848a803b1f5c72883311c2a04244f38c8d079e3cec7938bf91cca22147db8261029e172c36687c305f62f7c6fe801d197e003c805801f120608e400a8b1100ce0964020402d8132002401482fb17ba07bc36080210ce6199401c8aad0bbe01145928709034e00b2022ca750e0900e6360800917ba023c1958d7500520084339891b0a6e1e4c7db8d890fae053c74885cb1cca0bec0f7865301261a6438e8a610c9a0be4032896b091602bc7288bdf1bfa17c47bc83310f6a3e344f38c8d0f7a2b8c70a88b9007232fc007900b1202011c00c804480731f5c72883310f6a279c646832b0f263edc7328e151172003c042900b007101162c881f100c500e62c883b500c500862ef81ef004100c6326803f02e900b61e583c7182500865c6859704c2098c38e40199b122f74638819d0169002e0478b671386029c6058bd4801300244e18029005a23342c086730072032c0148303005a27041318261119a19cc0f7808f05b226742d8858111de394400489c31d222e1c32c80110be203447fd8f79018a29bc47d800b0896167c48d853b127e0f52005ca6f1e763edc16c8e1500160edc4e180cb1e4e0684366891b0042032455685cb08c21f0c6ba8bef0032402c4f38cef15e632340ad803080732fac0d4892714de28ca018c3cf00e500b60168029006200cc33985af068a023c00489c30be2139c5438a95002e02b45b480c31772004440880b1094e0024065830307ce13f44f0815109b625dc054843704c2298a019c78b01960c0c0f78aaf04c60272018c02d007238540148e5100163a4479385cb1bfa0ccc5ef8099076e023c00480cb060607bc2f88a87152a3fec0a28c8d0f7a011479d8a6f0d9a00c400b80ad03ae2fe40648b691aea402c00884df1ef201bc6558903006619bc3328fb7155a00540a8815500f500ce01c8045011e00242f88a95002e2da40088f79150e3fec0f7830314de03248058032808b027c004403981320c0c0f780290ce62abc16882d7007200240478c0b014e3fec0478009019600a40f78673031e0c0c55789c318163a447288ba51cca38541db8bdf1bfa0ccc0a28c8d003a402c04a803316f63de201ccbeb0bae07cc02881bb09b233b443388d501b60adc05f82830c8218c413b854f141a245c03b865c8067032c01481ef031e0c0c557826303f63a4470a8e51076e2f7c6fe8333028a32341e78f271e762fe4732800b0b961b343e18009011e194c04a80791f6e06ac0df800f084e2214481801f002a08e40338b11107a01043c881ca803b098c0fd88fb170e38540058f270b961b3479d87c3123629bc5ef81251bfa07bc2eb8051037613640648867009a055c69784cb0fd626544c88f7916ce2ba47db81ab037e319410483cf1ff6077c03c801f084e08e400e4031877e075c6ba401d8d9a3c9c79d833308c222145f2890318da3edc0d58b1118e2096c0204009811e07bc065800905b2267401488cd0ce60c0c4e0803300223de4130805d015a024c2d8801d094e1e2c02582230896017c46a86fd024e0cf44f4891b067620044cb85d910060bd200ece15001223bc047802900ba02540d084611ca23994442800b1d223c9c2e58f3b0d9a1f0c7c68653076e279c6468bf901e2246c0f783030126032c4e082610122402c01988cd0cbe19cc16c899d1f6e02b41e78063026a240c588822d17ca10b40d58e791cf6025c6078c551bfe09cc13b885d006200e42af848518ca01b47fd8b67150e03e40998d751a4e02cc6774011936e284a007c1ab037e01ba004c0090f1637f41998bdf0052017479d8e151ca2002c1db80951f6e02b405b80930ca63e34065897303de023c7488099013a19cc03f8beb201639940a28c8d011200447bc89b716d62ee44178831133a308c16b8053019a35d426f806f001e33245de8d8b080602041de8117026a2c44216806d1ff62a1c40789a918c10046014808f019600243c584a701261bf403f8beb00222a1c0f78045133a0b5c172805d106220bc6118c8b1f1a194c70a8e5100163a441db8bdf1bfa) (ReplayFast.packedGroup 6 0x2c5f58005011e2a1c000883717ce291c4db82fb16d600a40078673140613d4133803b12da02bc4e0843f17bd003e0478a8700022f9c52389b705f62dac0f78029171a099c6978b431706246c1368b9f059624c44408012800b002c5f5800117ce023c0028673002220bc4188ab4800b023c0148e9100022f9c7bb8f270016402c7fd8021171a099c72882fb136e246c523826d12622f7c6fe8b6b03de0b2c17288350df2068419881bf13ce32341e78005148e26dc30f40059b162f7479d8bf90d9a053c2e587c305ba064c7db8151016e001400789b716f5003e7c680f3084e01b4588802b1c2a32fa005c00b0ce600045f38a47136e246c51a400b89b2175c0008be7148e26dc17d8b6b03de00a45c6891b0b4203b4133826d0b662f7c16581c50d2e0c4c0b881bb0bae0bec32282bb00e2014417a4009821e0152002cbdd15e618442598a16800300a4002866f00022fac2eb81ef0b2e0e5c1cc83d8800b00045f58093000a002426c8beb05f633fc4d283870896235407a8660801300245ee81ef00022fac17d800f0126001400e83f914ea00a467f80270cbe19943398e511f6e3624793832b123635d40058f7909b23cec3eb814f00523a442e586cd0f86194c7c68ae306622fac3228e650376175c806808f15aa15442f2803d131e00d434189e7110a2f946468074800b000400a8cff000a013a00ac01500523a440048d890fae37f43da873113ce3234405800f0ca63e3417d8fb7000240345f58bdd03de023c79387bd003200045f58645012606ec17d89490bf1006679d8a7507f20cac366891b17f235d400580f11ef2018c48184d91bfa2f7c5f586450376175c2a885e5131e092461680ee802b00045f582fb181600145ef80290ce607bc67f83d901a609c43488ba5173e00245ee8019002a2faa00cca7507f2246c09785e509b100560f780290ce62e3413082630a1a13bc07b400f80122f74556800117d6136400281bb0bae07bc33985a10a2614fa002c00117d606ec2eb800917ba00a404c84d9000a0b6400a80ed003219941958cff0c8a2b540b6864d02ce047a002c00117d617ac26c8ffb05f6175c80680091b122f740f7808f00523a445ef8dfd001e00045f584d905f6175c0f7800509fe0e1c1c088d50059003e04981f90576006c03e816b024629d41fc8023006e13fc339892708961794187800e80471f5c0a787b50e62279c64680891e76194c7c68fb71e4e0cac36686ff17f235d4078898f07be109c124822d004500b65f5807d087a11b2002c029011e07bc0048bdd1ca23a446c487d71bfa1ed439889e7191a202c79387bd13862f7c0008beb0bd613647fd8e6505f63edc80681f90576006c03e8f3b02d6048c1fc81ff17f21bfc6ba8995131e0f7c3918a9300de1df4481883d022e039c0708004804f0bec49880d307b100765f58645037607bc05c85f901a6247200cc0cf00d5003e0f6893f0c71001e0f78b8d07b209841318ac6800300a40038001180e098c1c180d70cde129c0f783450b5e165c04e85d9007e1ee448d83b3132e25c2000c007094e00245ee81ef068a16bc049801d14ea246c000804b002a112c1d98997097e01a43dc8aa50dfa017c19a84c902460f52000c0091b121f5c0478bdd0052001c2538345002e2ab4049801d1236002c72883310ca61b340008f3b0f863e347bc8ae3065616bc7db8e6505f607bc7488bdf1bfa1ed44f38c8d1c2a003c664801918de018c80585d709b2282c3d08027190a27a200ccd89197e35d45ee80851202011c00c877c804f175c013401d83de177c3cc80bb0df9005e2d781ef0ce62e34130826312362c5422584e300621bf2003c0091b121f5c0a780291d223c9c2e58e6517ba07bc0478099005a3cec53a891b0d9a02cc3e18007002e19bc06b83d1180e09c40c78ce71bfa098c72882d70fd600443da83310b2e3de44f388850bb217742eb85cf191a07d4805805917f20f3c5f280eb120601346368f8d026a092c7ca83e306520114216810713ba08ac09681010226389c70a878d1b3a0a1200bc0071236002c7bc800917ba3c9c016891b000e2ab41958d751f6e29d40598017001236243eb8029002a39441988f8d1e76053c7488f270b961b343e1865315c6385408489e7191a0f3c09a8b11085a3cec0148e910012362470a815d0212279c6468bf905b23e343eb814f0b961b343e1865315c6024c7328bdd03de023c7288885003a07bc2eb864505761e844d181a90ff61ffc01780a501190076805810700c62bbc4818f9517ca025c6078c650ea205cc426401780122f74793802d1236001c0058aad00122f74047832b1aea36240148e911bfa385465f87d70f6a1cc44f38c8d079e04d47c68f3b029e3c9c2e586cd0f86194c5718fb7162210b45fc8bdf1cca394400788851206007c0318f9520162bbc2eb85eb0576014405081cf053a028c05e401589ca0122005c9b718fd001e793802d1e7600246c487d7029e00a474885cb0d9a1f0c5ee8a75123602cc04c8e6503de023c3398b9f174a302c5c6826104c63944198800701ae0f443f5827117be37f42cb82d70f6a17642ee85d70b9e279c44281f5201601646468be517f2240c15480eb009a04d41e283e3065212b446186110632002c48d8b67161e25ec00984fd13b9002e7fd83ed00da092c63680df1ef2)) (q (ReplayFast.packedGroup 4 0x1fac00480050052001c007849d0cde20b42848016801326dc31b4007811e0014337802903de035c0c78c0704c61fac00782910302002c72883d11bfa0ccc198814f05f60b2c16e8bdf19ce064c732800117ce2dac7bb8e911ff616bc04380070066165c5f5900b007e1ee41738d890bba055c034822b13ce3e3470a8e27191a022414a8ae3197e26dc5cf8ba5144e28ac5188d2f001a01bc638884f0136097c55e845f203e1df40a38008801f00a400283d117be003c587866f03de035c67382fb059600045f38b6b173e2e945188012801f00045f389b7000a19bc01481ef01ae0f445ef8ce700022f9c5b58a27145628c40e280050cde00a40f780d7031e301c13187eb0b2e173c2eb85dd0bb23fec0058f3b07a237f4199814f1d223c9c2e586cd0f860bec16582dd05ca2f7c0478ce7032639940008f7717ce0a540088beb20163c9c728833306622dac05988150ca207d43e5886105861c4c3888c8d004a35d41e78f8d1c2a0efc079800909be2214007401197ba02ac06084b906f2042c249400f803e3e52005c6c1000b00045f389b7148e001433983ac800b00045f38a47000a16bc04789b705f62dac0f78029171a00840038033006e099c0698387007e2f745f58011123629d4165822710a200345cf8ba5038a20540978170800b) (ReplayFast.packedGroup 0 0x2f8c0018be10052023c0f7800117ce2dac002866f01ae301c673818f04c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000004040000400000000000820008000000890000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000004040000400000000000820008000000890000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000004040000400000000000820008000000890000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 59, 87, 101, 107, 154, 174, 182, 205, 207, 219, 234, 243] 0x804000800a000004040000400000000000820008000000890000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
