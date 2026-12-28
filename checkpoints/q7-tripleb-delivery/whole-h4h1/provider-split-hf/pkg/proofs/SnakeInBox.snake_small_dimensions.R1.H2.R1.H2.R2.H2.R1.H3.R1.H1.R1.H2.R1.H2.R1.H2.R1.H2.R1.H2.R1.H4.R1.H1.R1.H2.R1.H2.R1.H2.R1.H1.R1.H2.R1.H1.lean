import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61bc35863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc4d82302)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1021c437851) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1111f7)) (.fork (leaf 0x10f1a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb4561234)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043e841) (leaf 0x106605262))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x123896)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c629c51883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x11318f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be3646b897)) (.fork (leaf 0x1021e434859) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2944682d) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x121812)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5)) (.fork (leaf 0x1622a453889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643484))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbd5732e4)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1622b454831) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdb5af24a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227448821) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x116a2b)) (.fork (leaf 0x19e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc8589310)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2744c895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xb8569236)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c64859)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x1622bc56831) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x124898)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 6 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d639c718a3)) (.fork (leaf 0x16228448889) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021f43a85d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744a88d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x122894)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x109147) (leaf 0x5b036)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10d197) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc157b2f4)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ea2d452895) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e899) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ec35863) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba35469895)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc6d8623e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16a2744a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb6565234)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0x12622c41803) (leaf 0x132834))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd5da4246)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822e45b8a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xce595242)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x4e01c)) (.fork (leaf 0x1722a452889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbf57723a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23746689d)) (.fork (leaf 0x15626c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x114a27)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xdc5b1360)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3346284d)) (.fork (leaf 0xe21b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10e1a1) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x106a0b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xca58d240)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba56d236)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822c457891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd95ab248)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de3446784f)) (.fork (leaf 0x108a0f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a625449883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb255d2b8)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1422741081d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c336)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x72064)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc357f23c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10e1dd)) (.fork (leaf 0x19a2744888d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xdf5b724c)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c48821) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c6785f)) (.fork (leaf 0x10e18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2e45b837) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10815d) (leaf 0x11f88e)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c436869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da39452865)) (.fork (leaf 0x16a2644a893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb5563234)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2022043c841) (leaf 0x107607262))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd4da2246)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 4 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d6394718c3)) (.fork (leaf 0x14224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ba2844e89b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcd593242)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11d80a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b23544c859)) (.fork (leaf 0x13623c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e25c4781f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xdbdb035e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846f8a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114621440))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x120890)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61dc39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44e895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f23646b859)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e2844f81f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xd85a9248)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb155b2b4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744a81d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd159b244)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x6a054)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x114197) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11e88c)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744688b) (leaf 0x134838))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x12689c)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e891) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1101df)) (.fork (leaf 0x19e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e29c4b837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1dc39857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc758730c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca13422843) (leaf 0x110a1f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x11b806)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2844f897) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd219422825) (leaf 0xd65a5348)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e63ac738e3)) (.fork (leaf 0x16224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be35c69857)) (.fork (leaf 0xf61cc3585b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xee15c1b817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a26c4681d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x105147) (leaf 0x5702e)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc05792f0)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba3546689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4781f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdcdb2362)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3746688d)) (.fork (leaf 0xda1ac3284d) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15629451883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x11018f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xcb58f240)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc39833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc70881)) (.fork (leaf 0x1131a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbc5712e0)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23646a859)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1b23542c855)) (.fork (leaf 0x1e22c457891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12581a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c43786d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da39471865)) (.fork (leaf 0x1a625c49883) (leaf 0x138840))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb355f2bc)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda19416825)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xd2d9e33a)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd212422809) (leaf 0x79072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722644b889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x145683286))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xdfdb824c)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1be35c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d432855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45582b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a473869)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10615d) (leaf 0x11f80e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c437831) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x112a23)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d2394628a5)) (.fork (leaf 0x13a2644a893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb4d62234)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2022043c871) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd45a1246)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 10 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c62ac51883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3646b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130830))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422744d88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x121892)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x85)) (.fork (leaf 0x1722a453889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbdd742e6)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646a859)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x1622b448831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c678af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdbdb024a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da374668c5)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023846f8d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12222408809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x120810)) (leaf 0x1121bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61d439833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbe15c27847)) (.fork (leaf 0x1822c4578a9) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea19422825) (leaf 0xd7da8248)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac2782f) (leaf 0x129822))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d639c71863)) (.fork (leaf 0x1a228448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb0d5a2b2)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021f42e83d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2544681d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd0d9a244)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5d03a)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x111197) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11e80c)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e891) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12681c)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3446684d)) (.fork (leaf 0xd618c2582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744c821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21dc2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc5588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc758723e)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61dc3a873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x139842))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb6d66234)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e2844f897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd5da4346)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x14224446889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239c728e3)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a26c4a81d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xced96242)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e234467851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x101147) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbfd782ee)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19626c45883) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d452895) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdcdb224a)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639c728e3)) (.fork (leaf 0x10d18f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1de39c678c7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xcad8e240)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc78881)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2644b893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbbd702de)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23646a899)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822c457831) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd9dac248)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a233c4784f)) (.fork (leaf 0x10a16f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13625c49883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021fc3783f) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140850))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd259d338)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x73066)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422644b889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc357f2fc)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e899) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10f18d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2dc53837) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc558a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc658523e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021c434851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ca31452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb5d64234)) (leaf 0x1161b9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x20220438841) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd55a3246)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x16224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d632c5586b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xcdd94242)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x87)) (.fork (leaf 0x1622a452889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11d88a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xdc5b124a)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3346288d)) (.fork (leaf 0xe21b435865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d81b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc9d8c240)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61dc39833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x16a2744a815) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622bc54831) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be2844f81f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa248)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de3446788f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e639c718a3)) (.fork (leaf 0x13625449883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb1d5c2b6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2744681d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd1d9c244)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6d05a)) (.fork (leaf 0x1762bc568ab) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x115197) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19a2b44688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xdedb624c)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1141df)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc5582b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc7d8830e)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61d439833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb7d68236)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1c23646b859)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x20230440841)) (.fork (leaf 0x1622bc56891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x124818)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de3ac738e3)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae34c63857)) (.fork (leaf 0x102a03) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc588af) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x122814)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x107147) (leaf 0x5a034)) (.fork (leaf 0x1d22c454889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc0d7a2f2)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a2444688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2d452895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xdd5b324a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3282d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3945a875)) (.fork (leaf 0x15629c51883) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x11218f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43a839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2b45288d) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11219b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xcbd9031e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc60881)) (.fork (leaf 0x15229c52889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbcd722e2)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238440861)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac6786f)) (.fork (leaf 0x13e26c4781f) (leaf 0x142854))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12589a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 7 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x10e1a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a626c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11a804)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x2022043f841) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd219431825) (leaf 0x123816)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45588b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc4581300)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xdfdb836e)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cd42214447909a2c6c4284445926a24dc13c444390ba215c13e44418ff62754424443f892629c2216c8c5085910f611b8899085b232413e44258ca224dc31244218246049413d441b8922119a20cc87b10fe09e211bca75112a08dc44c42dd85ba0b7c13d44179e323ca217fc2ff1aad104617f8d54881f0bfc6a943fd85fe35421fdc2ff1a9d0ade15b8c6a87eb0adc63443ed856e319a1f3c2b718c90f9615b8c6285770aec62e43d78576316a1eac2bb18b10f2615d8c56878b0aec62a42c1858230fa1dfc2c118790ef61608c3a87570b0461c43a9858230da1d3c00b185d0e961708bd886f70b845eb435d85c22f521aac2e117a50d3e0b58bb6859b0b345d3434d859a2e92167c2cf17310b8e1678b96857f2e2417182bf16f50d1e1718b768687298c31e431f94ce1462134ca6504d10176532805c863b0ddc53b431b94f628bc18cc7d512d10c5e051839b02290c5653b839306b10c4636686330d550c066b487d71ad50bfe6a580011a990bde620863918850bd60db8a6c805b0454016811a85cf020c03e42db927224ec13c42c9975e2ec4163c55714dd0b06619828318690aee6288c5302bf057c32b8a7a82bf29b40af8a708573310455f8c42856f317c1508c608563165c539410d983e30745f98ab8820b0414604400b80163064604816d00160b0c1708c19021a2f245ec8beb00160b840b58c19021a306c6008c0317e62f9c5eb82e7178d05b65ee8ab717bd04366048bbf15562f02005c2f5021a0b845ed82c3179a0b6c5de82cd175a05b415b82b905760b04158800b1e4e3c9459e400b80162d2a158c2b116b10b061638b6285770b045b842b985762e0215bc2b7172105b61648b9e821b0b84161816b059a0b3c5f78bf117ba2f7c5ec8bc917962efc5dc8ba71732043415f82b916f22dec5ba8b6902da2d9a086cb89021a2e0a17ac2e1058605ac6028c0717e60b945f58bd917960b9e5db8baf154a2ec2172cbf317ba2acc5ef42e385c62d9413f8b6685c70ae45b442e1979e0a245e842c382d60b6c5dd416b85c20b8c16182bf05722e2c5c68b8516f22dec5ba8b6902d62d9a171c2cf17350b861668ba885b70b6c16782c917390b6e1668baa859f2e4c0018b94859b2e841408ba285930adc1618b8e856f0aec15b8b7e85770b0415d8b6e85830b1c1608b60858f0b1c1648f251e462cea164c00b16910b1e1588b5685870adc15f8b7c856f0aec15b8b6c85770b0415d8b5e85830b041618f231e422ce2161c00b168d0b061588b54857f0adc15c8b6a856f0aec15b8b5c85770aec15f8f211e3e2cda15fc00b16890aee1588b5285730adc5ad82b905763c7478d8b328577002c5a042b985622d3a15bc2b705723c7c78e8b348573002c5a142b796a20ac65328b4c8017298459f400980122bac00542af80122ba400542ad80122b9c00542ab80122b9400542a980122b7c005400780122b3c0054005800a2a6400342a1800a2a5c0034289800a2a540034003800a2a4c003400180022a44001428380022a3c001428180022a34001427f80022a2c001427d94ce298c542427b94ca2984541427994c6299c540427794c2299453f427580162974004427394aa002a136ca530015099e523800a848727bc005424193da002a11fc9eb001508f6489800a84771f9400342398fc6001a11bc7e1000d08d63ef800684531f6c003421b8fb2001a10cc7ab0005082e3d3800284131e8c00142078f36002a102c7990015080e3388006840319bc00341ff8cd6001a0fec669000d07de333800683eb199400341f38cc6001a0f7c661000d078632f800683bb187c00141db8c36000a0e1c589000d06d62c280068367160c00341ad8b02001a0d5c57f000d06a62bd8006834f14fc00141a58a72000a0d1c533000d06862988006833f14bc00341998a5a001a0cbc52b000d0616292800682eb148c003417389d6000a0b8c4e7000505be272800282db138c001416b89c2000a0b4c00709be00120b3c00709ba00120b2c00709b600120b1c00709b200120b0c00709ae00120a8c00709aa00120a5c00309a600020a4c00309a200020a3c003099e00020a2c003099a00020a1c003099600020a0c0030992000209fc009098e002a09ec009098a002a089c0090982002a087c009097e002a085c4bb0011042625b8008820f12c400441038942002207fc49d001103f6221800881f7110400440f9887e002207bc43d001103d61d5800881af0e9c00440d5874a0022066c2810009032e13d8004818709e400240b584ee0012059c275000902c61398004815f090c00040ad84820002055c23f000102a611e8000814f08e4004408f82e60012046c1710009022e0b68004811305ac002408582d2001203dc167000901e60b2800480ef058c002407582960002038c147000101be0a2800080db02d4002406b81660012034c0b10009019e057800480cb02b4002406181560012027c0a90009012e0538004808701d4000403580de0012018c06b000900be0348004805b019c002402b80ca0012014c0310001009e0178000804b00b40004023804e0002010c0250001007e0028023000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x2f841aa81bb05920d34171861f068e2dcc54e8b7482db2fcc5fc816d059d02f65ee80bd17bd0cb6539875116221d5214dc32508aa0cc419681d503ae2a1a0c5c18b14d50a5614a829b04ed19d606380c504ed19ce3b185550b7d19c6536818302ba0bd2337ca6d02b607140e0466d8456014c08a466b99461b446524669876609da333c9d70ccb26c459089a88c3f187c5c3435d86ba304223ec47d1dd9198e23e8eea8cc30d7460942c985922eca0ddc1bb17850a46146829113ba26a232fca71014608ac106465994ea1ef4477889489db26a44d68561101a13b232bc6c114d909064e689b30482213a32acec713b23b22329ce091196382a327c02d04f5193636f81e704fa1926002827a8c8b34c41198d2e8c8734146748ce08c7f36ec42f8dbc8c7b2374544435994ee0d6455883628c5f1e0c3a7462b8ec21d42311ca7508aa29d41b6830a8bff110c2ff827c837f06fc53646219412281c54443a786be2b541ac438993ba145c4d4437b918e230c544434f94ee0d9c1c4836285cb10cc0bd841485c319f43428278846729cc119878714d90b0e0cb81a310450b0634a869704f10aee13f84ec85731a443448278856f1fb44dc882c82d729bc37d8b050ded047e31886f2815f01d40578276820b0464554811e82030cc41968a8680170ae431082b705760b3462782c106f60d3c005816b05860b846178c1d18622f74172810117be307c5d885a082032edc5e5810517ba30740808bbe820b2f645e38bd717da30040828c14869f0d3c5f383a7021a2ff21bdc3a7021a0dec6008c17001630c2310c60918f10ae66468c8b0c4231ec15c8c7c8c430b3462583d707ea0efe3048c76859b0efc310835d182e0b341bd8c028c4330b41ae8c11181230ac60f8abb18390d761668bff17fa0b94167c2bf17c50b3615f834f17d10afe1ae86210c460b34167861f057d188e1648bb48c4306ec5e2461f9706016c5c240079a7a001c69f461d9aee00146bc461b9b0a1fc46c346139c8a0e7c72144d59d7a270475f447d88fa3ba42cb8ee688fb29e426a8ee908fa3b9a26ac4d514f9183678482af1e150e9678880091e250dee1a78bed074a06ec1618bc8869f0dec30682c9069d18360dd8bc68c1331b4539869918dd0c061808a7a841b083453846078c6e1bca302ca6d0392013422841bb977e02945e041b7983a307c308860b04f9011627f8a61008901de53681b700ee06ea301c28904f518061328295048917fe3db882c8bd723ac4738a888bcf0004145824d048917964d88b231355157637c8a6e86ef0ddc1b6855d0b7d178e74d83e91d391786441854b0a8117762e585be8bb71fb44dc89ae8bb316c439b84b88b93224c53a45b794da15e40f786c28b631cec39f84428b5f026c13d45ad99ea33dc3a18a6e8b573824705852b11c629d22d4ca7d13f62c9c5014217842e29c22d3c9ab162626ca23ec47d0b2e29e2236c46d14f9169653e8a2f125a27ea05ac321016a0c922d1c925124e09e22cfc6a714d516763418a728b2f287c537458d8be609f228bc7f70ff209e202dc51700b629b22c4c3bb077209da2c3c89514e9161623d83af08e1160e4a58a788b0318343078a888aff25f44bc897712f609f43038609151115f674d897f1d39079646f88e504f903ee00181e501f601ca2bdc9b90fe626aa2bcc6bf14d915ce3098615151115962a585ba806f28bc53d40239dde125c7784021804200dc5358a730ed2164434087508043008c01080310aca047408c8aa714e113567738ee909aa284453a456f8ed21d422b5cac1037915a62c887548acb0e4c53b4563898227ea2b0c931125e09e22aec55114e915666548cbc8aaf17d429fc5f709d514f644e8a748a771f544f184b08a731f442584537872629da29ac1b5035a16e2299c3ef150d130e0ee84c28a6319444b4452f9da20aac769452d875e11ba295ce09066a382a294ce9b1d3a262c4c6827c8a4f1da4539452584fa148e3db889c8a432a9c08c451f86b229da28dc679135d14666ee8df08a1719e44ee87ed1359141e72882a91ca514164ee89b489f73bcc27d450386b229da280c3af08d109be21c826e89a3134477e44fb89a23bea184c30914e913ce4bc8977151113be33a865108b913ae5158a23151113a623d846e89cb25bc53d41f794d61da40fb425784ae13920fbc68103ed139e515878914ad13963e08a7883ef29ac35381f70d49138e53d896b166225ba270c6811361137e2c6854089bb11ec23544db91ea0d6e1ad8a7686130c1c568830889b327744d644d794da10cc22844d59dce121477444d390a62bcc42844d19dee0ab477c44cf937e1fb434089ac8983221c26044cd8cf229cc3b487830b221d4a251c4a314ed069e0d38278899726b43408a72899329ec496831a898f12b453b44c58cf226d2261c1db0d49130644282788383070453644bf836a07f413e44bb86b229da25cc85910b62a2225bc7d714f512ce53586a516161a8a1efc3dd15a20f7a258c84b163e2122251c8f506c1128653986810ead10f621e8a74893f29ec222831a893b26fc33c89dd09371fb44d6447f94d61da4340847e892711ac53e44898f62209223fca6b09fa26fc352445d850618b4312445794da194435f445586660cbc13d4451837629b2227ca6f10b2216c37986fb1412281c54487370897) (ReplayFast.packedGroup 6 0xdfe1bf88ef14e91d6614e829f04ed1d5e494892b04f11d5649487538f9e1bf210cc21904121b6a3a8ce171c3214ac6fe8ddf1bd11d3e53986770ec21a4238bce751d211c4e73a8e8a87db399471c83ec8e23383c711470f9bca37fa386cde51bf119766e08dd4800f001c6d5464d9b2e36aa30dcd971b610fee1fd861a8c7b33ec687462b999e3392304cccf19d50eae3048cbc8753320464d434787523252180cc811929001e18083470756001c6b04301860236621a3c62b068e1c4c693462b8c4a1c4468846258c4a1c3c67e46258c3e1c34673461f8c3e18f4668461f8c12187c65f460987ca182465543e587520f9464b42e785020b9a1d4c3c50752320a30cca7302f6061c3158a6a8c1b0e7c48545778dae077c326452f94e61a2c3c1859b0e9d1476343892105061944318862489bf221c2a482810ace137a26ac9110aed12be4f4865c8933290c5204439949a14721d1ca4b0c3109c61d1827080c710e4031425d8932097212dc4af04b5011e2578046857f0afc38b42c9857e3034164860d18490f1615f83c50a5e303a23ec4d508f9198e26a86628c3b1874331474b9d323ab23a4ce971d591d0e74c8eaa8e7f3a5c755473b9cda3a0a39bce6d1d011cd6717840e8e67381c70e47319c0a3872397ce071c351cb67028e1a8e5737746f947299b6e3732393cdb91b991c966dc8dce8e470f9c6d142ff9a360bfa390cd1d05fd1c7e6798d088e3b331466d471b998e3372005c00b196d1c660058cb48e2f30341e242bf8e2e0afc5f2471797c22fea1d2cf0107490fd677f83a487af3c0478243bf9dfe3c1205ec0bd193d0b8e05e8c9c801702f40058ca0859b0b8c64240bd8e2e0efc1fa83d7017a0b34626471785c6322238ac2e3190d0e9678183a489a33bd4268447d9dca11f2331cee308f9191676f866289ab3aec26a461d9d721352208ceb70821184e75a8410881f390420743fd9c7e0ff2283ce3d0a0e184c72545078a0e39621f3cd6707cd0f566b283d48793358c1e4461b9abe0eaa180c0070c3618746ae83011ad9187630e8d7a8c37186c6c442ff9a5a0bfa1aacd2b06a90d36694834c87f734941a340078e260fec0038d230c8a34ca003c0071a811c4e686871199f21c3e671870d999a18f665d861f994e182664983e5875231fa1e2cc2305910ea6306860907ca0f146228c21075118263048c708c1b302c297cbe117ed06ee5ba81ba882f2dcc0dd43a5882e0e943068f0e874b0e9478b4417882e14bc3068f0c8a5f0e9478a44d58a5e3b3c26a8ec48a5f14bc76c441188223b3426a8ec2882314bc76b440f881e184c727440f8a0e39721fec3fd0c2639321fec5071cb50fb61f686131c910fb62838e5687cf0f9c1f683011ae90fb630e8d8287cf186c6c843d587aa0f9c1808d7287cf18746c043d58c36363a1e4c3c907aa0c046b843d58c3a35fa1e4c61b1b190eae1d583c9060235ba1e4c61d1af90eae30d8d8a85ff0bfc1d586451a750eae0038d4886ab10441aa86451a710d560038d46869b103c1a686451a6d0d360038d44868f0ff41a386451a690d1e0038d4285c70b8c1f680bd18920f52171c60918e90b2616483e707920eac62342c98c1231ca0ddc35503760b241a682e3068e187a31dc63b14dd16ae49586310d6115a6221827d1056086c4274183846615a20a6c283030605740a645479c12382c2d5863c8a830a042a38540855f0abc527470b937e126a1cbc39706bd1806000860086ef0dd41bb407d850202dc04e807c8bc30a042f0452d94fa11ec29644dd89ba29f22c0c281014201f22bfc97712f216042bf42a98552236c48c47098502020c03e470794ee241405d83608013002452b45658b261592382c28109bd139e00484e6899712b42654311862229aa381c2330f21109614184248df716f457b85c28df329bc37d8af90df111ae2358a7c8987130c53545218a4204721efc3df14f113be49b84ee8e031d64539446788ce29f2237c46f14f91bde37b8a6e8deb1bd453746ff8df629ba362c6c514d91b1e3638a6c8d5b1ab45354303860629d237ec0010f591bbe4a68a788dd325ac53d46e792e629ea370c96d14f50ab61568a488dbb00143f446db92d229ea36cc97114f512d615784b486c70d8c53b46d586c229da368c35f14ed1b3e3aa8a728d971d44539458b8512162a364c89b14e91b0e44b8a748cb7057c533865a848b0004122456d814a299c2b646c1913229d235fc2a912310f661ec8a788d6f0a0c0a64305860a29d2183c30714e90c2e1858a74875b0aa41d64449850201f2019c27f006506f60de8a6c87c30f8453c43dd87ba29e21edc3db14f10aae1558448837306e45364193832629aa0c6c18d14d501ce001807283130624535418f831e29aa0c8c19114d51ac61418624842308445384213842629c2107c20f14e1085610a8a708d57253c53c46a992a229e2353c6ab14d51a963528a6a8d47254c53c46a1855e293a34fc9ff14f91a765018a7c8d37002452b469993f629f2348c75714e51a163798a6e8d07252453c467d940229f2330c9fd14f911a62348a7c897b0a042a043bd8eb229ca1aec75314e50cc63a78a72859f002425e416d94f227242cb8582817b0ef405e8c27021a307460f8c290bf230246068bf9059e2f741588bde817b19841ae8c0902da198405e82cf17f6))) (q (ReplayFast.packedGroup 6 0x23d41b141df994632940ef81e704f516362f8858c810b062c042818c91cf049c0948a86819b033413d470981421c22280ca7d08f61402137c2a104f9018e031826f00ba003c13448c594ee246456c835e907f23a44798a888e6b29d450788c4877b095c48286fc85ef16441de42cd85ee32445368a6b18fa07341668c991959105e20b883e8cab239c39a43ed8caa239c1f6450791ce141a38ac2f70e290fee43883fa879321c41e443d590e20f52391c8710e450b8e17b82e283770bdc16640bd85ee02f2003c1bb05ee21c4003434783760bdc1a3462583760bdc3128d0e87570bdc0dd83aa87cb0bdc0dd83e4878b0bdc0dd83c4821b0bdc0dd810c8c3f0bdc0dd861f19d51c76005871c8e37002c38d461d882e187223ec41708f9198e20b86628823105c2084613882e184a39dc6550e751cde32a873687fb239c1fe440f91ce38c420749618caa39a24afc6551cd525762c9859504f11efe47986a084af1efc12b8a7492b7164c2ca82da8eb71d8c3ad495994ea09541b683028c5f18bc539495794ea09e44a887b10b0d254e3218cc919a51cf63a0873d04f91d6e3c1868d0eb51b0e3e8888e8d831b0c58a86c092a322044418278929f02ec08d494d83722b140e0494b94ea11541844341934a1b2a19cc33906822a1a4a4c9d714f5251e145828f04ed0d7e53b837106bd250e53a837106110e9e1d38a76927b307c2fc8c1c857f29d46f0852b057d24ae48e87a50d5124a63b786a4924306ec17b83e50ab20eac3358c90923329dc1b88360922f105c74a88bd0e96198c309891589a2191427d88e2922702fc3ac491194f6275436d87d1121b2414485c2c1135124163f587ef04f123e63f689ae91ef0e3c19048e1937226ca38cc39f0a3d002e17b871911ee323c43988e1001523de171800a90e7073463d46559cbe1f1473042f7988219546208c4310e60bdc537487382aa29aa32aca790c76310a20bc65514f506ee0dd84ff082d21c6438887314e9239e71a8e3311e9238e78383a491c30b3405e4823904629d23cec66b18f9035e0e2879c81ab035c06a832491b7217441d48d9913a1f3c13d48d7909e16dc22148d3807200ca425c84b14ed23462f984f9105e233657a85bc919717d42fb8a88918b29d43df85550b0d209657b853c8f5b0b1c2aa8308809308ec11a86c28043008402480328edb29e4537816102ca18d43d682030ab913164df84c4896729ac4e48637096517f63b6877309710abe4de82ae83fb209c11a8824812b1a140fe86f680ff025403f45fb8bfa17ec54448c194ee0a5c366c38f06b11ab617a806f0eb118ce221827d0f7220b2188ca6b0d9a18cc1888aef0d59024e049807e801328b400448bd9d523a1474748b39d1e3a8a0eccca303b23292164c66b19220c0215fcde91bfa384a086c2bf021a0b22455cd9b1b5d22a64d28660913b29d404383330611073665181cd1949226e70483451c152266535827b0efa00f43eb489790ba20da44ac0a30229096653a87bf14c2096236fcca30dbe3292449c393023a02d421041e59c120794705400993b600220d9c53d0366161a447c7b10df9222614c829304ed21e64268b19109d21de286884c90eb07cc10184e28a1726fc28546d799461b5c65248739ab2095c6ad48719ab21efc6ad486f99ea1cf467b46278c4e1ac2436c8df0a450ade3de82b690d7108409048698d6209e2433c1ff0ab90aae0eb82aa90cb380470b407f80fe1122431c28104ed218602b879e90a303e454347c9888609f43e4885290970dc41ad46a78d4a066435348479cfa21167498ea690870e541ac48418faa2754429483f8c3a184c2688645077e13ec1fa483d99a633a241bc837163220ee28789dd109d20e64138b15105120de28789dd109920d62a684bc8a77145429d483383c21be23f2c4f9104e1f940d18af50b8120c62a484bc89e313c415d452594ea10f421685530a4920be27c85f30b81208e216827d0f6e1b2240cca791372246c3f14813883e0b92400ca750f7a28742c347f991da13f43fc47fb8be612fa3fcc5550ede16ea3f4c54d0de905b653c87bd0c6e05b23ecc7690fb11f9e32f815f0db51216510848514e91f960d1819f0b7906b634281ad0ab91f8e53c87a50f591f8605f80c104ed08461088ac104251f7e0f681eb0eb11f764e687db936e26ca3ecc6770eb51e8e23d87a28faf29ac0c68abd03251f3e53a8253065e0c2a382c68f066117762a585dd0e091f3627a82ba8f8f1a2c343827882ff05fc13b4365872602ec1b2467f8cfe19ec13c47c5926629ea3e1c68d13ba26a22f2c6750bc91f062a885f10b7d1ebe13e84430f96214a3d6ca790d461aa43dc863504f91eae48f892104f11ea63d986fc8f4f29d42a986f703861b020eac491092e1a620e7c1cf03aa11523d2c97b12fa09f22cec17b14d616742b7421784661b3a10aca71042a2ab410b456b94da15ac22847a3890a1982334c3b10cd11e862488a708497092c122479f807203040bc80328f3b054c0c8479b94fa1244233879983da07ac13b4791849e09123c7c23306611e363bd875d0d9d1e2e0e281c908a9089611286ce8f0f09343c0c277029e0edc0f5877f82ba1ada0c4c1891586062a3bec1c5039209ea2f2c39306c9165e34089bf0bc912162cb848514f11dde535803f0392063a3b8c5990979) (q (ReplayFast.packedGroup 6 0x1a720e8c9bf09c1073e0e781d102012b962df8aed0b852b8653b82b1072a147a433c20310cd2b7e10f8a7085870b0c0d18b2110552b6e53b87f105620e4c25d4ad7873e214a25fc6eb0ce616ec0cb84be8d271a4c0be8a6c95ab1a1425f86f68eff053c3bf4ad394ea1edc54e495399c233b44a94acf94fa124449e4acd94fa12b4280493d94fa24f42334ac9826e045a541ce1315052b164ef8e9289bb29f424884dc8a3726fc28d4ac18d1a199a0c0ca7912f61a8a0bfc18102fd2afe31e83fa95771c341f64aad8a26213a193c327155a0ca255cccf5043a33da55bc21f199233dc66989ee8da329dc36a8ad90da12ace0a9818e8ddf05543774ab194ee0e54557c0bb0da92aae248865e95530ecc33a43c5878a2a9e5ee82b117bd2a9666a8ce914c12a8e4a68db2953b29d44768a9c953f29d41b188ef153b15542e44a9988f60ebc2808acb08dd2a5e53b8371152b02ec3684a93895a29da548c7f30fea09e2547c277151b028419049e994f226e4351493d95c211b23ffca77095a27a21e2c3c5021a24f460447fd8ffa1ffc2dd46b18d2a1ac236cc4e5163a1b62137c33f11be09ba545ca730ec60cb2542c34d19fe344a038c07104192a0e2838e7894770afc2834871829e0f621aac30300d20c2a1a6c87106990bfe438871f19de0bfc68187231a2e1ca41aa8519129a1cb46d986551b921cfc6ed8a3b082d0fee43883fa950321c41aa472190e21c8253fc87105fd001e438800694d3016c427426f84de09ea130c2610489299e49689d51365299637b86850b72061425f4479864a0c8c1cf84b710a500ce0638053006511d623a84791489298e03c827a80c30ca403083208d3f29f4507887d0d3d238e31688f28e7b37a470187330caa1cfc30e84d111c613ec32286131d4e3a4c4ef8a291c2e1d443298df4887f10fc37446d38e7a29ba363ca6d0c961b4c36346e399461b8c652486f90de29ba2dbca6d0a2a1e0c2db4a619a02332431547139d463a942be8e710e251b0674d8e9d131a1b0252fc3d902ab0554537408b81160f8252ec7750d0915062af854094b71d743bc8690939f26dc4e789b4916739e44594a59890a11ec34e4a5781460e4c190460f8c1e13e42dc48719a421dd468f40bd90e202f452a8c98817b02f46584a55994632946488ac9191d1b0674d86c11d39294e4ea8a7a94a329bc5068684949f16543e64a4d8eae21a2525ca6f141e15540aa87630d09212e256884a8d071a0c5958582889b1214226869c85cf29cc34689f8816f02dc1734a4994da05ec17a4a478b32166c13c4a458396071c5434a438a9612f2520c9b3161e26a251ec393005928ee6f68ea71c023a4c70b8a2913bd27a653b838f13d128b663e83a914d632b465781cd191e0c02510ca77072a222428f49e994ee0a144f449f19c2638543298df50e1927a61b6836283af3a8c20841d183a2075c22a471f8e3e33b4670495f94f228342c141ab8b7a06ac2dd473b84ca0e3c190473785621b2a327c393016a193a207c40f0e750f262078736869b0d341e442e385c632c2438c0bd19651cee4af873a87cf257c73f43d587aa21c41f38da492e70f546d0494d87aa367a1fece2d07f91dd65378774927305845104933828e27c21dec14b12720ef2262c9d7125a131214ac29504ee19a44f4492b925629e23adc5910eb51e9e3d38a6e8fd723b45164319863229ea17bca730f060bda06bc0d714d51b0e3f586c28f1b1e345394755910a1d52469c54d0ee113a64968a7d123624cc2748a78904b014c46946c187e625ca33dc3b1049e180211dc6c114e908d64a68a6c801324040044049846a29d411d88250091156e316867b0d6115162ad85450ee10ea638a83a89473025c08d41fd937e07f251bca0f0cf928ce1228276945b15545164a3189f220aa516c7bd143a227a514ce2b07f928865108a78944f21f453e4a218f4a18d43774a1f8c621ac2509c92d14f9284650d86a094070ed41db8276823b046c54f811c8cab195439b48d3817205e446943ab87ca0eac2ac81cd191d2586709850792c2389c2834211842229c2500cc1f026230724ffc52914f51c466dd8adb1b790fb638883ec93fb1a5449889a893f71fb44e089b288831f5422049f994e60cc457f8690890b1214537431993aa0c624f8c419106927be6748cfe925329ac27e8928908f184c4af884693db3a9c309465794da192c4f1865716221b124f5c4910b0927a613287908a673a6c74e85e30a6525a667a873d19ed18e6222896882ab055431c8a6a93cf027c22440b7816e02e413b497387e229ec13d898b12e5279670b8ea71c563a4c1fe89df92be39f24edc0a3135d276621982f4939b1d944e386a0938b29d4129899e937704545578116935f0c945698322933f29d41858aa30609263e0a28141131e29ca4cbc0a3064926463b185550b75263e3b0867f0d9526165078a04930723943d2898180060cfc13d497f941e1a124bac0a314e125ce001827c8fa71f4c37e41bd94da06f454f81be92e329cc3b0832c92df26fc4da496d846625b4538431b93c60c6a4b6c0a3041925ae48e8969945e28124b3c91d12c923ce5358155031d1d9e3b08767031918ee051811682ab055431d8a78834f23cc01680b504f505ce0b9820b034d259651784c11409258e31f8dc491e7048c04c811a83cf) (ReplayFast.packedGroup 6 0xca403080cc968f09941904b459c021ccc3a8865514521cfc4ef8e9316873a9c3098914827704ec5434b41814619b259fc26504892cf648d88e09677031404f8114908b211420b4b3987e20fcc13d45ff888617fa413c4f9104d2cde48d89d511c1176e3e285db14f117866f58dfd13e217847094b3584c209da599c0a30456124408e81a701c2037404242bb948e09e428882ba965724b45914b27925e1b0a591c6810a4d19363de89b90c992c865908a788d6318a432386b08eff07ac3bf45b18b62112a590ca1d10312c7e05189ba963b08cc1984b1b943628545444b19948e18ba57cc2790acf159c4694adf94f21ef44dc8a1d0b0519764968a2f1309193631a89548a7b193432e42298f621f4a10dc229043614f211cc2390436139256bc8c90475294653e8a0f0cc115e61198578947f2a444da496f8a2e10ba068c4050806034415882ae90032a6453e460794de287430347b599ea2b7c67b41a1834216e23d3c7a704f91e4e53986810d95149e3f6896e81a3034453585270f251e561f083dd090a2be23c9ca77080a100c3c988f516151e4e202840314de15540688a7714d613f42dd839306b11ce639c8a888ee31ef42e446dd93161b72068c0d114ed152e647854b14d91d4e0cb85be835f06bc08a46d98aaa047e50e811e81a303442028403055d152e1a38ad6880f1ed43a943f7882224520c0c555100103be2a585670ee1034615880ef14f210041fb8405080629bc2aa8a1d01a2248c05d8a730ec629440ca86cb133629ec0c08b1884cf2b7c13d40d18db203bc53c8b1b07ee10042028407080629ec48d8a7d14de28742aa82b114a629c456581eb14e61d8c3678195012a1a140aa863701a22b9458e8675048a12dc13386e712f62c6236cca6f05622a2a24cc90911fe13ca133c631040a1d8c53d826d04ce1c0c3ca8793095e126432d8a3f0db225ec2bf88f1097d2c7653d8a6f0be617c440c40d181a6034258dc401080629f4233849114e12c6658588f5097d2c1e704833f1c152bc64dc87ed13692b5e2ac879d0755241e483869a954f23b422182b681a303440c5498185121df20ebcea71d1e075c48a49659c12382c44d898103c924ae3de85868f7729e40b081650c6a24aa0c0ca790f7606024abc7b50fa21bf241cccf519fd17fe41c84f90bfd22a61c9889490a3283c537483b91fe21323e6c8ed12ad17962f2827c800f001c32e47a1830a16e2077c0ef14e51c4e4278af110a5191628887cc8bc314ac6ef41a3834620ea27dca7b1d0a3a3c38944798c8a13ea239c47308ee2a1a077c40501de0ac420182af90a229da077c0ef08020fdc5378a0f0ec615540ca86850d96283c4768763055e29dc2aa84050806294c4d389a50d1a1a5c34a896514da254421988a9140a29ec13387a114561b0c22582c10bc2029423c839306c60d641778b0892cb269434b869512ca29ea02ec05b00b91cf62708a7a8047008c39e43ab99722a9c1d542ff9ba2008c17f49178046245a490ccb9154e248220bc023082d19766e8865c8e57374439545199ba21462003caa71972001a1a3caa7068d18965538cb90c490f9655383e4821b2a9c08645599972156230fccb9154e187a38eccb90e39002e65c800b198a3372268c02309a113ee01184fa94cb37446ec46019972330a282ccb9198103f66e88dda81f31a344dc89230fda1412078c2c1136903be1fb8405080e100c07880fd14de1d8c2aa80f9143a1a140aa8637031e0644077860114bf23b427f85ba900323b440040f981f210041fb83dd14de1d8c2aa815508020fdc07c83e1090a1a12078ca7114fa03c42008403080a2a64234848514ee297c15883930975297e53787630802100c53b85550d0a12441fb8195080a23b41c980a306b212fc5698b2511be0c92300c2b10a6e12ea2f2c7cb0f5e2bc4427443d8b9e174c424442f9206144442440f181e229c20cac16b14bd03ce53e8473090e11ba078ca7d08020fdc20284070806124453787630aaa10f4078843d080610041fb840505ca29b4346842f14ed03c653b8a9908d2121404a868502aa1794476823b0f4e08dc221827d000613e41c98a57014602d41928b19096e0d141b2883b04f603cc0788a6d038a06522f2c9a715b61b2a217c42f14fa12445378763159e2c1c300846903d60b4417b879b08ee11cc06380a30bca0c5c06a8227150d10f653785550ec6299447687ed087929962018401080a29dc1c786010f36031c28145d98faa1b9a225c5d9089612e221eca7d080210142018a53153229ec3ea8469090a02543d3843d08862b5c1ac443d812a08dc3d3843d088613e4532446994fa11bc565846894cb29944274b198b760ac425d4b158b2216342e24b13872a12ea21ec09508792c3e2428684961b08dc56a4b0b86b62ad655a8362961308dc25f497d94f6192c4be86d8960f29f42488a569607025c08b46b7829e1ada57dc2b10d9d297e37b86f9090a297a01dc03b00652be60aa8684825b089c0968a3895ef19d425d48518726140a101c1f30406139207fc3dd10a20f6407f83dc922b008c331891495eb24b453d4509925a199a278c50909e12bce53e8a0d0cc12bbe535814f0852062a1ccc399059d1c463888da68047008c538471b9972330c38d464399de190a575c54f15d32b545724ae784661b3a270ca7d125a)))) (q (q (ReplayFast.packedGroup 6 0x29b4543868d11b603dc46b826f08e6016c01e80fa82df08ec2a9854d024e0b042b0823304560cc40b788d684db1fb44fe849114ae028c05d8393167a29e45358665158227ec486869314da0a04599866d06ca280c0558b9104ed08fe53e892d14a1049e0518b1f00b6049a0d9c7c5158106a65388a5314f629cc081813b14ee1fb47428c7d037602f43008cc919ae29bc53589fd04e20b342828cd303661fb452989fd04e229b42488b3d14f22a840d48b63047e1f1449683a2847f294c136866483670e4c3f689fd14d609c45368b2719c233a470f8a471b4e31f40dd80bd0e361c7c6858a7f0c86345c54083d50c7e1ca42488b3d1ce229e46fa8eaf06b209d43e2892d09d211a42338b931dba377c3c6848503da251c6c981b31b4e234c2a280a5069a109c19041b38582158415d89ad066213c440e880d102e26f44db87890e2606cc11f85470f960bfa13ace1f13fa2c9c5238da71a162cf47388eaf13661f7448689bd11a615143c68ce1014a33a41908275084d10ee3bd86ce886f154c472823a85ff25a417f4427896e1c4a1d1cb3f0f3509c63468ac1125e2c6211fc529047e2174286883a824f0c840d384b70542110c4274109884e11dc1bc82230969040e539813b14ee29ec5378a6b02120e8c3e2892d123624bc4988a7d14f21294538849104e2040c1d18a7b14de29cc0938a731c3e18fc5358a6f14ee04ec53d83a3125a29f449887c5123624bc538827109221fb463e81bb017a1c6c3008cc919ae1c7c6858a7f1ce229e476e8e8514a63abc346869305820b343bf828111a615142828ce112a602946698ce91a2e2a041ea843b154210da21dcda70e520d3438984b706420e7c1a98447048a10ea093c92f126215c2081c3930176028c115811d064a02d40d38127025211cc0a98102887709dc02d879e869b18fc42b885d10be25a42948cff1a260d344b98db31b9203f43958b4514ca37146d78d9b1b260b16020842906ea251c15a41a9871e1244162829905262a345478177035110de34982c10efe0a044448b3f16c609da138c491094a04245298a6d0d1a2c6407f83930176028c52b8437064a02d425b87ed087626b413889c104d202ac23985210236016c119884f11ae2014404855311ca2464364447394f2049c0948b85084103fe1c7849114f202ec0518a5713b602d41688521024e04a4210815301fe040e07b88e708e6040c1ed45718ec6257436543a398fa06ec05e871b0c02332466b871f14ee29bc5398a511a1629fc53d8ac1059a141466986431a2e2a041ea8a6d094a294c332810902763a145358a7103aa0e8c0ea8a511a162b045368a530cca1a543498eaf0fda2cf44d98a791ce226f44db8ce119d209b46d3863f164e1ca470f82c1148e0a0446985450f1a029413a8713096e0c841cf8353088e016c5b18a03048a2d621d1c3930176028c52b822b023619b425b81a7024e04a44478281166e27ec53c8153140603fa13ac63f10ae2174407885912d214a46c98cff129a344c6d9834d1b92366c07e8daf0e5637145328b451dba13ac4c2426d8d262944550826d0502234c0d480a516c61cec3c0426d871e1a4c160888f000212dc54681a916c61e020d4c299172e222209dca7714f629bc5358a5311da15545398763027624b4497893114fa257433985bb09f213d42b084bd0d9e02940d48233040e172c1c98a71092202d4365856d15161a4c4d1857109aa29b41d187970e0609d41398617026e04c413d82a10cde2a843d7413b94e604ec2c98a5314f6199436182c0827729cc53b8a6f11da19cc3b185550b7629445298a7109221b3c09d8a6f11da1754339413b94ae12dc3f689b3102e1bf41038a7b0cca2b044fe82c1097a06a42b6857509aa12bc3cb870304da2e743734139827204ea447c69505822a444474b0d890a11ec5864b9d8db607d432d4b9b8ac219925ccca4304f117f60558276889729bc22585fd0ded180e5078a7c87e7232c57243f19d363a7429483f307e2180a5cbca030efd2e5667a8cf704cf08741334b9382ee1dfa5c8c9a90f861a4c3bf8a6c955f0e4c5574b8f8726265a5c6c22b022902be53e8acf0f3607b40574b8999c233fc5308b8912d12e2e1f883e08c7b0fec31e821f99ea33dc4b4821f043a19225a1ce93122e1d2c73c8e710afa2d0a54aca2913be245a541c393152926261f38e92847f3a6c74e8989047e2a224b2c2b107260e9a18fc05b063d008e0118de90ea23a6c74e8dfd14520fcc4c689df12ca2a0c48b4b898dbe15623a9c7530b752e1e25b8320970b054c07f4b8398fa29ac5368c91039a2d924b1c96314c92e066d78b6a825f04bc5434b7f8efa1f5a5bec5a313652dee080832896f329dc33a82ae96ef345c5404b758ec61b3a5b9c34504dd2dc61c986d496df32b42824b2d935a2cb44d442b98b460ae44d84b6d8aee32925b5cdc514c92da6072812096cf08ac18b4b65860215625b1c79f14ed1b363668a768bff23b42ff4b378fda2cda5b0c15d0cbd2d7e59c8e9c96bb19d44f34b5b8ab23352134c0b5064212dc1344b598efe09da5abc5590c552d5622a85ae96a7384c5a8ce091c16226c137c8e504dd2d3e2838d9b1c2636bc6fe8b4d9b8a29946f4492b941624aa5a5c4eb140913963d284e4968b37d46f78b448b5f0ca419282630b5d2d26689834c819b) (q (ReplayFast.packedGroup 6 0x29ba470c44311c100a601380290a41265e2428a0f08d115462a887a4930f217443c8175105514ee3ac87e10b010eb6481853a819303241d6426d808209b24c2c76302d525be2898a4e92b712dc3ea8a5692af110c2f248a5896e22941944945872622e232cc2c70cb124fe2a98ad692730a745ae87588f5f110c3d7850d088d24ce4e189770d450b5e16b83fc92571d7c2df48e792e636ca03ec1ed00f92386287884e91b715543b1809491af279c2c448d388861f24287887890d31f1c43445518aa2232444f48b98922265a2c1c2790f5618c42c145d994e212440f58b6085df0bbc19243f594f628bc2ec43bf877e0fd245ac8f30d0920e62488a8c827704ec41c44f591da13d44c846d994de1d8c36c488f821a3024428c76305ed212e0868300908b36cc41dcdc90c0120de1b683c690670274224481d81760d6a3f5c7c71499186e6c9861a8f6f380c70b47a787261c86051811c8cdb19d433641e39946078c652461b8c3618fc5b546e592b62a2a09dcce114e22e2409d8a608d632db4651450394ee0e3c281458b84fa10b42c5431d94ea1b9458440b7863a29da031c05b096e018a009c011002602da322c9310d61163e3f7858f0c890f5639083d48e5729fc1ea47238e421c8a268ca7f0e450f5e26883d6877f13441df40fd81fa1caa3cdc0fd1bdd180607e8dec85c70b8c30040bd817a18023cbcd19150114166578504892f125c53844bf8dca12fa3c0c2b116251dfe5b88a7684eb09d45394437886e29d23b9ca8314ed1ce64958a748e372dd453946cd93aa2caa2f0c91f12ad101e43d84068b5b2aac53844f1953229f221fc84b14ed10be0b2893887f7050449943bd82920ef21f0c3b71725042625281088303060453a43c7961629da161c2b115cd065e0cb82c2804b00941cf80270a3d0d0e123826085b305541a142d78bc20afa101c03d024a0724026807281df03bc53982030b290b2e1e383fa840729cc53d8a5301ee03bc1018592815f29dc3668299015d080e2b082030cc90aee2b083e081df03bc537427f940613c2077c2bb01ee29cc53d8b270faa1fb453b80ef14a627f453882cb01760b5c11582d9028209fc34b842f00b60e4c58f42d98fda29ec3ea8b2713fa0b2c53b80bb05ae09e44998a7b0faa0e4c16c42d78fda27f4536868d135a0b5c0a0827f0a2610ba16bc9bd14da1a343f687d5164e0b2c53b82790a9a16b449980a505ae016c1c9843e85af29b446b887909621de43c28809100a228416b84b8887f2c7408a442f89da21e216cc0a5045602ec08a805b117212c216bca15113d0b2e2178af8857729c416c82d705a60b2c07b8a7314f603bc52987ed0e361f144fe865d14fa2cdc53c8b270faa29dc53582450ee62d8c21f8b9304ee0b042b087030fc207b436a873912060aec288880d10a91ce639c85208ee729b43468b19163e08cc198473981b201f238dc7ed13fa2c9c53b890d158229b421fc0bb087d1c0e1608a91135910fe0a0843e8dd3239c4a746dd80060d82363ca6d0ef21b1a156c987055910fe4998567014a10fc53840af852602ba21fc3951719080e34a869707c103be5398a7b01ee294c07785930b2a15841f086950cc903be53580f714e629c453d8b3714f21f5453b88ed0e36080c3e2892d14fa29bc2aa89910ce613e427a8b0d0ac203ec52180ef0b5a1b740528a6f0aaa29f453d87d50fda294c04a898d0e06285450d86e9087e28d445a846b03d61b3c119820709722154420805b05960b4c16b82450e711b76216844304fa1edc36e47398cea0452381c1f31065080e07b8a7b040628bc4288a048407294c3f68a731366270438d80f714f62cdc59387d511da29f45378991102e20343b988ed14de264427c855514f229dc53d8a4301de16b40528203076a0edc3818675051e08cc367420394f61e540ca8203085a1ce23b9c2c10cc91ce636e827c8e3729cc3b18a6e8e0729dc1408a43014a0e541da83b7140619d402a811504661b3a12fc25f04890a3e43c884100b60e7c08a403b851e00ea0d7ca710726028c0d7866d0f31047e08f8a6e835f0e4c0d7462583d607b44a341af94e208ac05181af155505de0bc817704ed185e31283fa807705e401d436196be3a6a098c13116050c7618e83608b5b157c41a45ab950629da0d9c1b314ed15d66708aa48a8b11a41da867483471944264419f834620dc0cf85c289e311ec23444b58faa25ba23bc6510b5511ce67a8cf70b5a1ce2100c2010dd1109e39f884487c32a441148278874723b44de83a287b710b43f543cb8ab218221e3ccc90c490e8e3b98a10820b04ac08242ff85fe2cb21b2ca6b078e0f2c1a6c1911536063a166c2cd0a090cee516850485ff26e434a869715222df2168c2330d2109d62c8862e84e3251449f89b284df29f416d8a5084db0dd415a4237846e02543d3423f94ee06ce1b686d4835326f43b987be82df060456e87ea827715640028ab703bd049e60f81371839042e49188e08207386451440ff870e2a1a07dca7907c22af41ed40f794de29ec11f8a7714e212440d48a57096e04ec05d839314d6040c5298a7b14e61fb459e8a79021229bc07b849114ae028c05d839305a226ec5b3810b14da06cc07f40f7964e09b43e2892d09d203cc234848502de028c19280b514a6239419d8345024e08cc085822b044e) (ReplayFast.packedGroup 6 0x29e249fc93f14e90f5e1eb8a728dcb1b94539422990f608a232ec87d0cb92a3653e869d16521982212c6870849023e119808e90c30a644304a5b951a29ca49ac881126906a650481a88acf21fc2b3439791ea0e5a07fc0ff16f5292653b84ad051a20da2b1c145029629f451785629473006c00b81d2933b29cc3b18a8c925717d449547db93961f6a49dc22b0a851d1e4ea8af089ab13543a3492993aa28e246ac49509162912442c455064d204e3108b4a8ed3296c5394543814628f20efc54303bd06260c48a6a80eb29e448e8a0d0fc501c603a80708cfb29cc3408abc8a97152c46a44db8cfa29f2261c2b10659068e26184db13ba068c53d43f79d463b6c1fb44db8986221444382790a2629cc527443f8eb210fa004c7850011130e7578a6d0986136c2198a71165208ac02c899d149114d61d7881283ef29ac4df84fd03ed075e53c8e6f03ad13ee7428e7b09f63a3c75483f6898729ac4df8887110a29cc27e8769165214d449d84c3063114d61608b0885c329ac17089bf1251136e5398b2910fa221c4428a6f09b629ac3668a7a89b729c4160899d14ea29ec49689d506320fd43ea89d51d5e29b40bd87ed14ee1d8c11584db06e22ed226dc76303ea3abc3f6892d13aa26d43ea86cb056225740ed8bbb0fda3abc202840309b61c64420880d0886153c29a86fe9777292402d88790962110c480854f089d2ee61b7836714892ede53b839f01761b425dac7370da20e7c424805b05ea1014201835a83572034221880903552676757815f0992267418c41d79cf2075a298c53114f52ece506869c83af29ec742857d03ad24a63168928976329d41b8808306052c965768828949f1fd41608a4e95f3144c4ee84b0896b275425a4ac394e61d8c54649ad94ee0e5457c456b8ad606fc0288b24805f06fc01782f4935726ac4d641b9958606e25d7c7630b7a16fc27c854f0f492eb615886d4860f0ccc1834bab86e22ac25d4c15f05e90b26164833a974f020c03e44cb93aa132a354c637141a1aa2399ce030e66195439f861d074a11e43098ea71d26277c5148ba58a56385a303c60714dd2e8e24883209743121450684688df71bec2e185bd058e23d41814b6594e61644545468f8d1e29ca46acc8f14da29ac63d866b16c914c649889d70a61233e46788d515110c8e25b87d506450e36094838d02352e7e2568a76973b12dc3c84031858e0c0a015c0310056045a4bfc97f14dd257e31b895e90e307140ad81be813f21c453c407980f2084a009c09f00251c160bd870514d92e5e536817b08662d825c9c65110d12cbe5b6827a8ce329b421980590ce126ae59789aa809701ac025832485931c545368c9119320b225c8c01d002e026422a8324971b0ac425d489f8aaa23b444f4b8994ee02ec1ba8b44970b3a9c48ac61312292df616086ca862329ac33b831096eb20342de4a3190ba28c258ac16309f22c5230bcce10c2d2dc604e8b8c869b0d3453545e9814a045a2e6c8ed0ac9157e1cf80a50b9a02ec095811c8a7b364c29e41df8abe12f20ecc7d10f51074e6518ca503be29ac3358a6d03b2074a047c0a50bd2045203dc08f00f6083a5b6ca7102b6197a1d9c49714e2028c05a43b1881a0ecc1d8840916c729dc3f0837106b52d7e3f689d516bd2c7658e8a7696c30724028856a956729ac22a878b15652d7e3ea890310912d763f689c1083e299a5acca77052e2b825a2ca7707261b42168c2d1052e29da168c2d114fa29bc3b08a7b161a2204441867f0d960b4453e8a6f14f62c3444188810cfe1d841588a9b0d2208cc02c831714e12cfe47684fd0b712cce53e8a0b16651f663c187d88b3f13f42cf4b338eae1982585ca7d088a2c2a3c0c8f5078d0d2653b84ad10850aee20c82ba8117022c1ec430d86920c32168ca77095a1a043b4878114ed046602c82d102312b761198adc965b247453d4b2b8132045a592c15b04f52c763f0835a8c0f15343034399845a0e62353c67f0d4d19c611586709633283c2924b13871e0164051822b0cea0482586ca7d141e19f209bc131026d2c2e51785a896131da458147818f021b2a581c95d0d95074e0e9827a95f319d436a4a37946e29f257bc7e10da90bee168811484bb23b417d80f504b209741c04ae788322be256ec15f0d6a0bd2164c2c9155721cc5b74aa580b208ac5554383954a29da12ec25d0705210e53b829710852b5e2468a86873312341cc4583943a160a55ec7610d952ade66989ef16912ad621182e485930ea45b782c90a09191e22287d28c4f191c3134aab87362c7a552c39515ed2a6e3b08a8c94731fb4078c9b9123603c249ac9350d8519f633e8b310cc1048e0918a38953302ec11580a30726069a546c6cb16021a42541c375128e1c1a540ca0314f129fe1608b9a85671f144d442a594ee29fc15282b3156929fe15282b306b521164a6884494cb26e43f689b289eb165427a4137826e09ea1b5c36b070e1b42530c4f90b7928b600c8a2c949b2c9454e4a2d802e006c44c49e59b9203f2085c7ed021503be06880ee93871f5c4798a5c8dbf0a4c59f45db8dae1b7c4ab453d9b4e18fc29e4467927a176c23348df91be2b4a4ddc39301761b424d1c95d15150f5e3b28690874b0f5c1d244178e7e37a420b8e0313c9223e4478a72811b29e4535815307ba02340c748db91b6))) (q (ReplayFast.packedGroup 6 0x73c181484d968e09da413ca6f14e625a44138a730b2229bc3b187830d9d209e53882cd1706213453683c517e6342c5a48cc919a627bc115882700b229dc05d839516d22ac2426ca7b14de29cc2c8876313aa21324b4c57506760b34346888e8ab30e6c051826517450c065378c7d14d60cec18083030aee1562435c3c50601213653986cf0fda1e0c2f785ed059a1dac426830310ae25a2413c1eb03da222453b47b98fda1f22319c443104e18ca194ca790f7225ec351430399c233246858ab6827704ec5a4418d94d60d54181877d01da06320bcca8b14dd032e53b875906b1014e536805302f208ac051886a816302c40658328977b1e645384bbb99322dba5dacd0b16ed27be0f88ce119ea27ba351c6a314f115d62ba8d0b1691106e256841a873312a41cc4bab925a2b02341c68314f126ee4dd8a76972729f4256893c8dd3089c3744b8194fa12b43cc841a83fb13f40fe459f937e167a036cda70c7e2e02027c04f00da0c925c5ca6f0ec6152431a8684967f0b0459f415782ae07022e2c5550b8926164c28a6e970b163435246e18f8a057c3704b7d94f2246c3d2827d0f7227a25bdc49709221a72582c15b038a285a3d7c7ed0f5d20b63d284e28be301d42f886a48a1b1434416445788ae29f2352c7631669097e3528a6a848f091c12f46ab886a0b3a351c6a3160a1aaa483ca350f12274c4834449889229f259fc5170bb9155e1c78b54889b23b40d485570ce508d624b844c81af29ac21480d6839f2ae4324896881af035c535404d8d1a275c4d4402f94da1154017804d0862073c11a40d781ae1e2c22a803f0fad122647684888dfb111413c87d10dfa20143894b358a9e2b92564c04d15912cce2a485ba8b1f1a5c2c74b25890a11ec5464b0388f6124423846df849e1b7a57ec44508ad1a9627e86a48493092412f4261849209820f9ca6f0ec2181a0f0c1e103e52bce13c89050d1515de6528ca319ea33dc3da87410aed0f7e53c847b16722bb41ef815304f52bb653c8253171515be53986810add0c1e53a847b11b1021e53a8087060d07ce0f9855c8b5b29c40ae85ac95af29cc340896e95a333a46704ac79d261d0c5c241d79d26075a55aca6d0f16285a195c45506552a863c18233062e29c252eca730ec61b2a528ca730d9a29ea519c7f90ede155457e8b3e896729ac27e84b2845324bc1144a1794da06fc55081c08893248c22449e194ee0e4c11f49c7960629ca4afca6f141e155437b4909921229f2489c75715e50f6e20c83da921729f44408b3292131d5c224ca0d151902462d18af0810302040488448904b0a7c41244819392120243bc2b114ee0e4c28f438b87160d9c368482d90ba111a35bc2770cd21ada414c70904ed1e8e60f813718391dae42e887682f329b40bc822b00a619ba21fc43f14ed0fd653d89d507e91a861688ab514d5177649689d51351139e0a28141090724b44ea890a8903257c53c4457945e1a621e6c507078714ac70943b18922028c11580b5022e012c13d436594d619fc352432791da285c4e3876b0d410bc63b18216855729b428a89e308ad03fe4f080fe8447220c2ee402580b60094424420990e2115201cc4ab007106462a48ae481ff242427340cf964a20b2064c4b70faa0c9a05fc2b107261b42059c3931759020e53e84ad09e100e61c882ce80430644340868d14da29ac349841f020229d453b820914ee0dc444e80210d0229ac20f89a50d261a34536848508f61204568848314b22a3424b8039092e29dc3468a6d095610c41c882cf045a29c201cc22315a229dc1b8889d14d6107c05f80c10cd20aac53b837114d607143c581c71296033c53a8a771286020c2418ad109020dc444e8a6b113200e40e58a4501fe0dac1c380b301910aae1a6814f02a61d643f0826104f5088e1b58a45069a05540a9894b04f60b1c0418a5d007108862438ad684130dc446c41a5892216ba0c8c02114e904065358153038a0d32010ca7706e21a04535841f1336269c349868d14da0724516834d0762053c010868114d61a4c20f868d14da07241a6814f14ee0dc45168221044600f44d289a1134e12141b287a313860b1c0d283090582000410487e1118a0e7c1c7839110a6040442f842b055500861e18021095610c41c8841512261b42010c14f0442088c53b841f020210ac0c8808305e2033c3ac88c500420c3c51943c386e2250c1858083019e093c3ac802104ed06461b889590606095c1e682ab10be20b44148aec807329ac20f8191031a0f0c0a780390eb22cd24f3ca7d12a22942490ca7d098216922a5c3c50a95196649083ab14d5004e53b83bb07721f845cf82af07761d6456383b90fc20ebc53c8a0b08ca2e7c3b989e700261962563c88111060ebc53c8a7b125229ca2c2cb9f0b090b8e1718ca3017a06ec63e8c7b158e32921c0ca7511de0e0240ec81d14ed0c76376831c8ad715ac5364b618ec629ba5a5c143172504de2fc813696532df45394b1582c22c52584cb0914e523860b088e08c8f052432349a3934629ca326ca1d0c990b860a582e0896b050425a4a4f8282293a4a4c3af0f8a252428d4abd975629da354c6a914f10ece51783b295372d84536487190e229b20ecc91f03b125be54d8a728fb316443ec436b86d629da345c68b12dd21464288a72956b0a1c55a49339266) (q (ReplayFast.packedGroup 6 0x34045a442e385c6335a38ac2e319b1002e171800a817b02f466b46eb817a336232cc0bd0015182632c86088c57196431543c58cb233521d4c3c5075112861e28714821b04341d440b993921282029c0b900a50c76375831c8fef2bf453e40578922256a012c05700491fbe0a58b4a85930b2453946e189221b8218dc937063518ce49786328ee31dc453a47d392d229da2e0c82714d910d62e08a6c8837106c53e4399886a0e623d0cbb314f91e4e50c89cc8903120453c47738292242a3a3c91b0e8d1d3e0a888e08cbf197c539454190fe1502395c8c514e510be0a2842e8927124c53e42298fe608a225ac14309691b4e0a28a4e85c3051c170468b8fde1a2a35ec1610da5128631b87a50f7a28744aa445d8d0226fc4d5435b8d1a09d2164c595131d0746539835b03a23244171845d05921dcc66c8d0b0e562ddc4a9445d821a2314604435b83a20cee64882e3059a1dcc685872b16ee1e820e8ca731a160cec33b8761111e1c5405e81d114ee29cc19d867701760a344478715017a342c3a789710f2616542c9872b16ee1e8437786b505b611741ad8b9f13ce278453a41d189421e4c3958b770f421bbc35e86e503a10d6e53b828d01760dd41ad433b98fa06ec05e8a731a161a34447833b0ee633643958b7712a5062e38f818a8f6b1fb43e147a996ee1caa0c5c18b0e551e8666c89528dc7043438a41cf8f6a28e437181ce8f27002c38f8cc919ad1dce0058cd90e3d1cf65968b7a8dc3125c39e46c394e622044418a7b003a2ca45b040998132012c08b46b78eea296a155ca6d0d0e29b43c182aa81f729ec07d89d516791aae537855512fd197e3b087928b0b0e542c2431b8ca20c6a324c4b91512274442946338fee1f4a2d6c1750f410e861f08888836729dc14281b2846308c41d086aa8b0b01645b843bd973e23021afca01024e19240db432f880e141a191ca75065e2712167ca7707260d7a11bc96514ed06be21882ce80cf1c3c4f8401d835e29d40338a6d13c629c4248801d14ee256c49a895d126e194436d417f82fe1ada0d7ca6f035d07661b88772835f019c53681af173e29c405184910562164c2ca823714ee0abc2228323128a1fc43ef858514f214743d44067835e2e7c53880a3092200741588a77055e0e4c4ad87f1051a1f7c368865f042216b447a8939058e019c2c282fd14f229bc2388aff130a2834370868510ce1d044a0863280cf29c424880a3035e29dc5cf82b1055e1f7c10885ad1272019c5b6822b14ea29bc53884910562164432e864e835f06bc53689d5125a29c4248801d056229dc1c9895b0fce118c56d89fd0b2225745a080010f3106be4968ac080f31c9c531406980b22d9a00eca71145e164453b894515fe164c5988497056201a40d7806914e2028c53b8aff092e0ac400e8b9f055e1f7c49a8b6d12ba29b434380790d210076034801d145e1644538849714ee295c25b80a315fe164c4fb8b31056227540ec84830bba013452083bd14da29ac07b817d14da124411588710c9d06be53a823713aa076452089a909060134535800114da1e2c349815b035e06f211bca7705622e7c05f82af05da0bac14f87df11ae11c20ecca7101462b6c3fb846305821a4403cc23300f225b2034ca71145e164453b89450b262cc415887ed00d211542a1893b046629b44fc87c30f8e2e7c0ec87df055d01a61588a2f14ee0e4c3f68a710146125c05a894515fe164c4fb89f314ea24d4476895d09060a0c5cf82af0fbe24e4163806904f6000c11b452394ea0a8400c827d16e6148a0ecca7113ee2cc40ec86c314f227ac53a4919948a05541a6470994ee0e3c48c870911112ac65cf8b0c92df29cc34b899c923f022c13d48c58d0225ba3b8ca1d0ee1191e53b838f118910be0a584c10c8d101e6fa82be8787378453a870f078501d653c8a0d123a01d413e8b17085d082e48f840704161b0a341ca6f143a053c0aa87bd13721a0a0cbc4f9032e16e24f5cb9f13d528c653e84ad08dd282e04c804b02391bd65368a4502f606f200aca6f0dea1a143b285b080230054006801114fa16245c049ef94e62b843b186ca939723b451847a984f213043d4493394f2282c49948cd851a12b420a45c180b2135a27bc8cd0b810d9653581450282272427b8364936f272c4db89b493b30e4c08d46d382d21b4a17aca7d10fa28da0dcc1b905e9260e53b8a7d095a106c1dc83bb081a2de20f4c1e9067125ee4ef8ac683af3a1439f81d6845f08bc1674969872612ea377ca6d191e19ac5dd418b92a62dda042ca79010a062c4c186ee90df125c22c8698819f12e4067449388da2b8c249482782f627623f4c8d10be1152e2a5862a8e4f29c404d804f04251c965828a6c8b4f1a344eb89b487ff1fc44e083ff0b4d15d62ac879887571fa4537430188521a0453541f18e4a1c9c3888db28233209c604810d067615d45c181f118fa209c604810d067615d4535811917e60eac60f8c1d0c22049c5378a0112d107c66478300823329dc05d88271812043419d8575170629ec08c89e303e20e4c53b41f18fda29c41818acb0456048c67a8cf710de2ae4537874103e2110c147864e823329bc4138c09021a0cec539857517061a3463e8a6b0ec625ec53b8395017621845de82930daa039408c497b97e60eac60f8c1d1402049c308896994e2) (ReplayFast.packedGroup 6 0x31f44258e85138a1d340b8869508ae342c6fa82d914f624b407d805b0ec61aec08287ed14f2061411989c50d2a05c422b874d05462d744e88a7114ee0e4c59d8a79018e19a453a80a30c7619bc09c878b03920c942458495046a27ca09cca79152e29dc3b181c108a20574218842b080a19d41e38001049e0dbc160854902710b667578e710a561aec648800b18121b8c64c89730e2a1c7c0e68b5b0c861c8c5bb888f0a321cb432a8a7904661d8c02d8a7119c218ec3378ce9076e11b46cd89f11c02385c51489df084e27fc27c82d90b8527ce5dc8940938b0bec538432b971a1b2a17dc0a305f61b2a0c2ca6b0d9a29ea0abc3b50dbd03ee3b18a7b003a1b2c02d82330d76061453587ed14f60a8c07d866f14e103ee3f6805b046629dc0828a7507262a5c0c28a6b14f6055c53c8407018711ec1c98a71054e028c31d8491076a093c07d8ac90656030c09b4407803a08cc22d848300020a9e1c98a710bb219d444a415780b608cc35d8a77020a29d41c98a97030a29ac3f68a7b0546007453c8b5d08f62cec00683af0582116c153808b02ae093c3ac8b78854f08cc53c83af072629c42ec88950c761e8433a82a584c204da151c17d02f617720c2c6cd14f5025653b810514ea0fac1468095166e29ea04aca7700b608cc1c98b3b020a29d41f5894705060a9c14582a3054a0db44b28a970d761d8c53c840714d605dc0a7815715de1ddc22a862312961eb42428ae50d9606140b88094880f25942b741058bda016c1198a7713e6041453588ed080e0e4c59d8a7b0aaa1aec3b18a710d36225431d8ae509ea031c365817d0d2a19bc3fc8137138a001457449f380b608cc53b83930562225453849f1918a1802484c8ed07850cbe76d8de114ea37a47018ba50e6628a4738840f12e2242419747f994fa254458645c38006061422a85c2820b13f447687f9078602ec08242d991ea0b620abc1c502ad0d0e53b8393152e05ec59d8a710bb218ec337875916f2079c1dc8343026e13da4e9c9411655274653b83930466016c44a8a70906f29dc25682ae8f432b643ef8b028b871eb42e143eb906e29da09ccae50f2a04dc1f581388c83220c586453799922d5a12fca6b0c6e097a21cc9d513f9101e0c2817507850ede30586a4863f37d46f08d93111e14643968e8514f6369c551883b1c02385c514840f12e2141c2038b6b1b5e366c6858a8485b30614530409f876e027a0b4ca7d123a1e8204ac2c701da02543428ae505b2173c3208439063d01d60b4807485f70ac429b82fa93531fc44ea89a8939b290c16049c5943a2a044cb4985824e087a07bca53148203da04bc097128a01ac4ec449b9382126a4b4cb9f06c5041e083836281e32a440784767991e29b441c83470ecd250e2d486c3140913961d784e514f1244e2568800920b261453948e199d211b234dc393163d1a3e12a82b480cf39c4033870f0a0e386473c8a948a43148453845e19a1629b453581cd059a2d6c568846c8b8b2c6453a42138466084a238ca6b083e04020f4c91314f9078e6518ca503c607a40e9445b8ec60642039c1c900a201ca1e1c7630b890c4623d846885db274c51a869a85d7182c2a785b88297003453d404394d61d84188400d94ee2e7c021800d053e116a021c001008624d453a8a79075e2e7c53887991605010e53b83c300020bb45388a7707862e7c000814902962414347894509220e4c2ec867508b61b443ef804305d611c2176c2ed0bb219d2176ca7505da1fc45cf82ae88b700045bc43c394da29cc00e8a8b14dd0bb636185e0808729ec1dd800108b6119453b89390cea0e4c3ac80430da20c9449a82ed14e9019e03383c2919b29dc2568b1c85a30b444308a6a8ff7250c53b47d98c562d5c50086b08f67278c55647558dee1a143fd8ae48d1f1ecc3aa4187830e1a3c536473991da1ce23afc423119903f64f2871101f91c162c8859d14da1e0c3ec870514d510ee2c8875f08751bbe1d486ef18f9214e4b48a769073323c470460190761804388c7111b5d00b6051802c862f015418b476796b61e741e2425f94d6272412f4505828e052458443a987522dbc2828a5510d518be539868d0c5d06e60dc8a6c88db33244138ce116ad0d4e3b388b482870a340a18a79123627543f889b9136505162428a0d08d9050e5398947131e0a1414689d505020a2c3f087f110a6251c146828105161f843128143028a2cfc41c8353159d20e61468697050a27543f889ab101e273425b87d51071214e2b089b3101e27144ea87f1073e214c3e88a7e938b27141148a7e938b1fc441c84b70e26213c02d87c313892736389884f00b6144c4e2cb7114d9263e53a825508f62ec24c2c01d065925fe3668a7292e72dbc439810c92e30f9c5a144578982115a00dc38f0036098c4424969871e0a1411f469d8c4213ac34e463b845618ea4a6caf714ed0cf60e481c50aad0cde3be8337067a29123b7c6eb12a512ce3b784b2873b21ac5ab422f873a08ba4a0c94b0f9e019413d490b8d1a0cc23e6c7cd14e904360868b6f0a0a295442548e18dc6326428286ef18fa212a38eca750f7a2874526818083171c740c547a98cb21bac38f89530f5118066e586008f37372c3cd40fd9b9603f246bcdc90f3507c64b981f0918b25cc6da488f929a07c2433c94d1b691e5e6808796904f))))) (q (q (q (ReplayFast.packedGroup 6 0x299c12589b914f11dde00f815b041e099c37b424b94f629dc53389c102021efa112caaf14ed035e53b80bb0efd02865358b5d02022a6407f8371101e111c42787e1073e23fc25b87d1019202844428a4701ae1ddc112814f0ef6251c4a6869d076a092a3f0c447109e0e7c5c347bf94f624b45078943144628ac5388b7b08da299c074801d15321e343ee89bd09722a243d8c8ff088d048657285f90241025653a8451177202523cbce8512f51d7e6ce8daf12c5072e00d827a834b071c0e5838f0212069219cc3e1028506961cc81a506720cda058c0b10ef91af667b86bd19e907ce53a842d0a9906b631f883a817328743b0863703e606b405c474d95560ea23a2ca751bc214ac55d471b8dd6254c5da44178a3206143978655082d1b6653b83750286207235dc7e1105102e63d580b88a9b153443f823a8d5b05ec3af46a594ee016c35282b10b221612352c0030e3516064e587b112b903b653e8a2f0d3d03a653e892d0872139c4f3409389220e3c535886107c21f84547827704c6160404980ed01d22dfa341c69513cd17c653c89c90be1196e1c7865a8beb29f42fb85f50d39196e14b851e84bf3a6c74e825f0a5111b602d846d0562164453b858514e111b6001871a87970f2c23645858726161212fc98b131a2e120c3c18702f6097a2c1c58314e1171653e85a50fda221c2e2407582c201d22f4cc9912e50ca61948ae90a9e1f8a018c821006108060b38b8483df07bc10045c594fa24b42b184828b8705f41984585845622522c1c22b054d042e670810a863329ec3ea89d50dce07d418c457f878a21cc5ad414d8d0605322a2c09d051d0a6e5ad829a8a6b0a5c2568534838333a40e0403194ea207c1b68255006216ea29bc6750b0a09da24fc571125e19920eeca7b14fa1fdc24f81dd0981149e34a89208a03270420f8407041629e227cc6d911b60f6a279ca71040a099c3a244af904226420b5c54f0d4a06d40b542e5852e0b92246c9d5173504160828bae88ff1d8c50487be88b327542b089b4884f29d443e85c4880f29e43de8582820b081c08243a191d213ca1abc58507410d56337827b049219d21a8c2bb0832290a1a1c2b10d950cd609b85e8854b0a344d441b3872a06ca14dcce119d214dc3cb41cf84aa11ec1aa41c1950a073c23641859b3627c20bac9970ded04e6257865a82172d6c47040fb82fa296a001c5ed0005005e53b86d5016e0dd43394003802e000c53b86bb04661d8c02d839302ea29f42248923076229ec07d8a7114ea1a6c05182fb112a18ec3a6817d06a2109c33789d50272042a0baca77002e000c2568b3714f504164bb89790afe20fc3c940178bda005a010ca7d0d0229ac5ae87ed125a05f40d48a750ec600841b8889d0fba1a7447488590d7e0cd43fd87ad01d203b40c4889902aa2c3c3e740c38ace0aea00bc10514ee000c00b8a7d0d7629ec25680c300b61d8c1198a7902ea1d340c28a7508f60d443e78a71017605f41c9863b0cde0f8409b867508b60004160418580b608cc53b8393112a29c20bac4ad0d9616542c9856113aa1992082c00314f629dc00b8a7d095a030c35d805b04660e4c59d8a7911da04143a6817d030a031c05d8357140619cc0ba418594ee08cc1c9889514e105d61c98a71054e18ec33782a482e31d3459389cc820b12b43b186cb0b2a164c2b089d50cc9030e53582e10d0226fc58487f31355005e74286bb14ee29ec001897f14d604140be869502e21d3402d80fb1ce229e470f82330c7e030c76d8921002d02563e783930c0a01dc4e9827a802f37d46488c090dc632644b9871512fe29ac0e68c7d10962d6c3218d0b16ee0cec53a852b1bc224b41c98a7119c21a6c05188950c7619bc5f98351076e17840f885190e5a195409c8eaf002e1b0439f89151d4e3a4c4ef8a291c2e38044f8883b1b3636744738d930596369c12a81270129005e00b8065129504e653a83930806129c255860508a2250411a829a818729ec3f68a77000625fc535805b0d7603ec53c84ad08c6116453a823314e22db434d80c3080d041602d876305f629c207dc97f14d60e4c11987630cba23b4538869b05f613d43a6869502fa19cc09c87f881e3191413e409594ea19bc2ab82350c45000e2f6800314fa02541d886bb020a29d402d823301e205d43a68a7b01f629c20bac0950e8e29ea07dcb37076229dc1c98a9700b608cc59d86bb112a18ec06383b7068616240ba8ba1103103c653d8b37123627540bd80fb15e1000e3f68095141a29dc0828a7507262a5c35d823300b6061453d8747054627543a681710d2a259c0018a7b0e8e1a543a689d50fda0a8c59b83930d7608cc02d814b01e2116c09c8a708007138424b83b314e202643be863b0cde256c0e083b704f6057c001882c884f26e450687bb014618ec337873d064a0edc22a800316f90ec6535863708fd04e6051866f15920ec204ac05b046629dc0828a7514f2025453e847b0272109c53844878d9627f44ae40fb94fa29dc1c98b3b134a03ea213ca7d072622541f0854481f714b428083af01f6125c2468487078e0abc5dc81c102be01bc36d82d9973a19d209cca7b14d60b8434089d50a4e24bc58440fb880a1ab204ac0fb1db602546c986bb1922302453b810514ea0e4c54b8de11c3e1d8c02d87ed030a29ec49686cd0546) (q (ReplayFast.packedGroup 6 0x38c06f8153038a1f5c0c4817d0935005e63e8c9110961782003c7ed14e229ac53d89d514ee001c03d80170b22008453e847b0ec6124423680c1004229c453e846d0b221d8c4ea84910aaa010457240c192b20b1c572804192b6175c424401794e229ac53d89d514ee001c03d859104aa008453e847b0ec610a41f081430fda09b442f8713096e1f4407b86cf01f6111c2e98041073e005c06080e880f709541b6802114fa11ec21483e1092208ac0518393128a00ec5c881a508da2eb403d8a990c9e115433a8ac900021b4c22d8a7e80f7028c115849116da01ec0a981ed14060f8a003c7ed14ee29ec0c6800681d316443b189d50d961b3c0018789039612dc3e880e90581072e1ba855508521c4c424839f129a0ed41268195074616c20c6c5910ec6008453e89d514e212444ad846d109217bc367400794f629d42aa8763004229f453b89d514e2342c2488edd1d5e30240518393016a3a140c68bf31c3e072c0038c910d1a1f0c4978486800f39c463e81bb021a1dbc5bb87a91bbe29d46708a6b039a369c6fa884b021607c406985191c02008c398875f0caa0b2c0938b951992001a0e5ca1d04e21a120d2c393014608ac248862505162db439386750c9d063653583e106ea050c06b40f793aa016c288879f14fe03a61408a030bce09da020ca7504aa29ac214804106460df40c6406786ea0892011cdf51c021cc432a8ddf004629d2003c84b1ce2369c6fa8b57157e1d7c6f487511bfa019c51489df122e18fc73c8007183e307409385070c222d4a069cda711ce06b204ac09b066626ba043c285007e0b7c1b6825506020ad2028c86102ae0f843cc86ba80930b74039827a80570e3c1318261151d0086015808714f600ac0108695158500864968a7100a200845078b7a8043012453d802b14ee00843b180fb0eb603a4538859105e203fc4968051092e2dec2458491092a28345048a0714f21fb43ee85f507e6116c163891102be285c55a8bb90611021e56b8a6a80a300ac53b80210ec603ec3ad80e914e2164417887250aae014405180f6809329ec496859714e200ac2c882f100421d6c3b180fb14f624b40748a770092025450b815d06e21c940d28b7b046a07ec50680870e1229e40e580d3145906963928a770aae014405180f6812b0dc419e81c9038a08d404381ca805703a453d892d004229c45528069007a01641cd822b01460ac43b1865f15161b2c535869502fa1c9453b80f716f6122c24a8235141a29e404a82d30056221207bc8f7067a0b4c22840e994e2008453d8a75007a1644024892d141e250c3f687dd08990126538802114f600f42c88763042e1d6c53b897f14d603ec3928049166e29ea024ca7916ba292c1a687ed03920694074403d925a283c5bd806900b2028c158876314ee1b2c39d86950d2e160c3fc402194f624b42cb8a7b14d600843f682a2804329ec0108b3714f100863f680210ec629ec4ea892d08da299c4fe8049007a03fc2c887dd137a17d422d8b3f0fa2213c4048b74807b012453d89d513fa299c07b803d00421d8c4968a7108da08ac0518a7707260824242823d0056053c24b82410b260ac44ae8911023a1f4442786e71012203442e81f505d615a2120ca7114f624b44ea89fd08da1d8c010803d14ce028c53b8393045600ac0a78e1f092e31f40dd865917e60ea4375871f14d607340268c9110d62d6c32180f700920824242823d1b261c8c31f8c091db614ac757818f096e1f2c44282a1157206dc30f829b063d063e42786e70db607d40d5414f8fc22e4405a8809101a09ec15081ab08860ac4175811c805729ac5ae81c9005628f4564818f05620314063814f08b609dc0008b3e847b203c018884f0fa22572104ca7b13aa11b453389bd125a1f7431f8a7101463b6c63e81bb17e60ea43758a6b039a0134648886b16b6190c29586590e3e3abc5bd84e10fc2338414d8a2b1c3e21644078ce907aa11cc18f404994f6139c4ea89fd14ce00843b1892d003a082407f823d140e27d402485490df908f653d8209003a27544fe8a67125a00843b1846d047a1f2c3e8890d0a921d5211ec84f101220342de843d0d9d08265388a7b003a0bc401e849113aa299c010876308da028c3f080a3003a29dc404880d03560e4c4a285bd05422b2422a40f78fda29ec4968a0f1286288c515803d14e229ac5258a770aaa2d74010876313aa013453389fd09ce03a44a8801d05e2012453580a3072625143c582f3031e03dc0158208807b1fb401e4205925a283c5bd8a770ec608ac05183930142190416080b50e6e282c13d815b041e099c4af40a194ee0e4c051822b125a283c4a18a2316f615543b1801d0d861b2c3bb80b50d9e09ec4e6895f11b60a242b684d509e501263ee89bd07e500f65388a7b14ea03a400e84e713aa27f44a8892d141e2dec4a18a7700421d8c236895b0d9e0904424884f047a01244af86ab097e081447884ea80431fb453d8021166e29e2010ca7b14ce27044ea89fd0bba1dec4968a7108da04041258a7706e21f744de8021090a281c46c8a2d01a624ec07f85910f1a188425c87b0804324b44ea89bd138204045bd8a9901fe0284010837102021d8c535847b060e1f3c0e4803d031a23cc1a982570aba16d42d985b11055008621d80ff125a17d401088ff0d391dee3f68a7b14ea) (ReplayFast.packedGroup 6 0x29ec4ea840314ee29c405183930d9e0cb4365860510e21a5422a80c9064a213c258849710b209cc30686db0dce243c0fa8138807b001c3b1822b0726016403482fb1676031c57d8b110ce20a5401e8a748097107c53b865b0cf62aa41724035806a0b2453d8a770726001c53e84ad0096164c5c687f10091012e01a856e80931a044df8458806b29dc1c9800714fa12b43b18a6b02f600d41d3823714920a34211803b05862bec0628a7500960f1c2c4855511ea0da435685bf0b7610ac06885d509fe01241a9899714e100d653b8393000e29f4256876314e21764051822b092202d401a80770b220ac45c68097005a1f7c597407794f629c43658a7914ee0e4c53e84ad134e0d044c1899b0fbe2de40f383b90fca2e841944049838e066c1108099016100d653b839314fa12b456780350fbe2e3201aca7d092229dc1c984ad045606bc0518a6b02f60ebc079841f10022b3c5188a750fbe121401a84a7020d00d62aa8a5f078e22d406a8a4480431b0c0b74017886601641cd822b00ee135c31d803516a9001e53d80070d0226fc3f689aa800f29ec0038b3714f1001e00b8a71000e008453e804914ea29ac0288a76802f29ec04980170d1a214200bc04914ea14ac6fa8de11a1631f40dd8bf30752024c3b78b770f5229ac0e68c9110d6042c0f885190e5a034c5388007004229f40248a75092202545358edd019a29d46f08eaf166e387c53b852b1bea39c432a809b1452385c7008185002e364a069cb3714f1033e2c88165040103362c886dd04bd026e7388796812729dc0108a7d14e2001c2ac80590b0501260248a7a809f37d4069404b94ee0dcc252836280930124003802114fa29dc1c78a710922026c39d804b009e07ac589404980922cdc53c404994d6012407b80930b32166c2b080cd02fa1232066ca6b000e008453e8a7714e20f840668491158229ac4ea87ed087224344fd80010202055c13d82d31535024e04980f714d603ec3b1409381ee1e344ea862f004229c453b804914d6001c4308a7d02120f841cc838f09221d8c1d1858f042e1b3c39287890006040c50b80cf0ac20a04444884d03f2024a067c8ed0aaa1fb43ee89fb069a055434286f9142a2c6c2d888cb11fe1afc42a88dd114903361f088610922098c0a1829302ad01ce3928103142d012607b8a6b0ec603ec07b859111da1d8c3e08555105e2c8457285f914be0d6c0108a7d14ee001c1c78a71092229ac024891b143a26e43de87a50c9a25542c680050efa23cc1e883c108d6085c3928a170ad609ec0fc8073057a0c82024ca71045603dc2c888ed0ec61f042aa882f16422b942fc8a5f06b6008453e8a77000e0e3c538849114d61c94067842905ba0124039826304a203340c487c50f29033e07b859111da1d8c3e0855512562b941d187ed03122b0c36789950f12172c0b885ff11b6285444580ce83131fb44ea80f70b2223b43b1855515ca24ac4c88a5f0fba27ec4d9880d102e275407b85f70aaa16443b1802114fa29dc003838f14e2124453586cf0f12174c0018b1b10aa22d4064877d067a0cfc2e441038392040a0abc38f10c22a3a0a1c38f0922098c01583b5151d024e53e849114d6024c13283b504c20914235877d079e0f4c1a6404f8136013c1084103866e16ba07bc02114fa29c400380590456156453b82a681d324942bd40d38ea2014c700407b9bea1cc43968e010a56377c0c2405391ae1c443cd4041983e184460e402391da16043a9401794f210a4142836d08f6055c12a809f1359001e00386810fda26fc4d58a7a800f001c53c8b3714f5001e01080230a56001c31f8d9318fa06ec53581cd1a16369c76e8eaf1bea29dc53d8b371ce2005c1ad8c91059a0cec37589530e522ddc55189e50e5a01040298a6a80832fcc435810b1b3636bc5b5879b1c02385c1e4807b0b2227543f6802114fa29c424888ed008219ca03dc2bf07fa277c48b8e791c3e141a00bc00714f62cdc73887ed13aa29dc3b1802114fa008c295863f1b2631f40dd86591a1629c46d38edd1d5e37d4604807b021a3a14375871f09a21ca470f801708da27543f6802114fa29c4248895b109e217442b8a6b128a1e2c0518393016a2e4421c87630aaa0bcc055814f04f626ac4d9815b0d1a05f449781bd12ba03bc4468ae8802f378428c872d0caa005c34687c3125e121a00bcde118fa06ec08686eb0c7e364c53581cd1a16369c6fa8c91002e212c6cd8b5b1b5e190c5b58b77057e37a406985071bfa3804081897081af028c1c9866c8083174402040ab8726028c115893b15920ac45724053804229f41b88a7107c212440518ba70726295c05a805304ee02ac06b40c18d1a1362011c00714f62cdc4ea8a7511da15543b180211bbe1fb431f8d0b1b4e3b7475780c1162a0d6c19d8e1f0e5214640748cc91ce218fc6ef8d931b4e31f40dd82cd0dd6254c5bb8aa3107633846698ce9150a366c6d78b6b1d0a008a060c00714f62cdc73889d5004229f453b8ddf0c7e364c63e81bb0cb2342c53884911b4e3b747578c0901460e4c08680b50dd61c7c26887290a323a144a98b77154620ec03d8bf30182366c6d78b6b1c3e008a074ccf519ee1af43a08956818331f408680a3045629ac0e68d0b0922042c08c801707ca08345b681b10f4501ee1c980a3045629ac2488a99129e))) (q (ReplayFast.packedGroup 6 0x3fc50787ed13aa24b427082c11446296c4db875d0eca17ac34e84b911fe111c28685110ff219142f285fb0551004e0038035173e29ac0bd801700261fb453b8a7b13aa022400e8a7107c21b0c0158a6b083e29dc1b887a1119a10543c880a901dd00ae01582810726032a015ca0f125a250c511878d126a03fc1608a5b066226dc3b288130bd612e447f84470e26143428885cf043609e415480f0804300d453d893514ee283c003801714f2022453882d111820ef41c7864100420ac42cd86d1088a0dfc5bd894314460224523828314f600d42cd84451602001c14b838f01fe005c535817b08e229c43f689d5058210244db8a5b0d6e0f5c015875d145a226425c869d0b5e0d1403088ff096e1afc2e388548043001c00b8a7914ee23041de803501121e3453d8641000e129c2558297071e005c1688433126a03fc5078a6b02f611c4538862f00421fb44ea892d09c20b04370840915361dd43b289b714461e3c19885af0bd61a7425c88ff11ba1afc2e78855096e018444c807302ba00aa044c03501121b3453d4089812a005c53b80bb000e0e4c53880a30456276401a8a0d14d605ec39e81a71376056c0e280e101ba083c0448192812b001c53c801714e208ac0518a7701760e344ec8a6b02f611c44dd8a9906f2038406e88d50fad021e6c98da70c7e211203acd9b00d9012e53e87df159d00f653b80bb059d00d60038017006a29c453b803d14ee29f43ef840d083500f61c98358806b001c53e84ad14ed00be2568a7680431b2c1a086970d05005e010846d14f600d453b8763000e005c2c887050f1a296c5b286cf14e208cc01e8a7500ea005c3958021000e29dc01a8a7b08da005c2c8878d0ec61b3c538803d14ea2d941198a5b0e0a29ac0258a7706da08cc14685d50bde0fac4f0803b018a044457284a70cd219bc3d6802f13aa057416c84b080eb29e448e8a0d0e7a01d424080870be101d653b8a71000e29ac04a8a79141a247406780750b2206a44ea899b0f5e1fa424c881513d1021e40a88d080ef128464c874d068e15fc0e0404b94ea095429a80870e4a02543118497090a138201ec0070e0a16443b18555141e23b427a8a33012e26443398a5f044629ac20e88111006174c4e182db088e07140e48b7b071e012c2d7401794ee001c010828d08da29ec01a87630726026453a836d149208fc1f580b305862bec2ce832d002e29dc0038021051a026453a836d0166197c01e401794f22474506816914e22dec515801700ee12044e486a9102a041203bc07714d500f653b80210726001c146809914ea08fc1f58763006a0b0c1b680b30b3a11b453d8a6b14e200f403bca7b125a01da04cca7b006a29c453b85550ec602ac49a8204809723b42aa87631322297c3a9881b15662dcc54e40218042164453d8035009629e448e8d931c3e29dc3b18d0b0f1a2d943678789012e02644e486a908fe0e843f4409994ea2fcc2508c9119321d343d4876f16ee223c5388a79141a1cf42c88763042e033c003818714f615f47378df514d631f40e6886b0216366c46280fd00f6195404a806d009e0afc514850713be075c76d800d125220642f9845a812f164453c8a0d123a23b43de8327128619cc499853e804300d453d86cd14d629c40518a770726001c3b1804b14f2061c01a8a0d0e7a025c5388a79141a1cf4051839314f613d419280210c821dcc4dc8406812f29d45c880b50efa025c53a8a7114f2283439e80a307260c8425b8325045629ec2368763137227543f687bb109e110c2a780ab0eee115204bc22b0ec6001c03484c3086902561c78b970e4a2d52025c04b14f61b3401a40938d8204b4299404b812a024c2c88a6b0ec61b3c52d8007134216442368a7b0ec617542f78ae508b615541608a75009614e204aca6b012629dc0038b650b221d8c3678a7b173e296c253818314e211b44b7840313421a543fc8a7502f621c41c985d5014617bc302888515ca115425b87ad064a12c41b388d50869024e53b809714ea001c53883930456025404d803514f629ac01e80a3083e05ec2368763125a27543f68099056202fc5c68721127603d41b78405081a024c07c85a705ce1ad40a78497046a1b6c25b808b0191026653b8a7114d629ec04b8a750a5637d431f8d931a162fcc2508c7d07521dbc5bb8035007a369c5518de11076380470b87a9111e27943968e1f1452103c60481cd19c23a143b1832d0d961b3c648886b0216366c6d78b6b057e141c1f38e930e9602843f68a7b13aa028c2368763000e124402b814b0fc212c4160885b10ae217442c82730a92116c04c8ae881433b6c27d83ed0e1a14f416581270082087c55f8cc916ad022e44282e90115026e24a81ae8133081c310409794ee00d453d8a71007a1d8c2aa80ab14f624d453b8a0f0aaa29c4236892d035227543f686e1014216a44ad8a2b1446112c427409594ee001c535841f14e229ec01a803d012a1d8c53b8a7114f6155449a80ab0409025653a8a77000e129c2558ad9006a2e7c538822b01460e4c0bd846d14f61d8c49681a90da6100c4ea87ed00ee0ac42c980bf09461614390893b06ce024c34685a70ed20b9c0ce89b7029e1ad43c284970dc221bc10c869d12ba21a430a88e30de213fc2dc4093814629ec438845501920c9424b848b0db6057c37a40778fda) (q (ReplayFast.packedGroup 6 0x416753810482df1b5c31587d902ce06da0b4c1b70c55057653d806d1241047608c811c82b7128437741578e2a254a0aace8f020b04141fb414f9bbe021a058c9030161048639789610caa39e43a48e8f1d520482028c051150904e609c83a8829b3abc30941439d4e104208ec8e71b3601ec6d7865516d61cfc027811c821321946f48a291bfa0422088c9a513421b6a084c9611ce20442081ce71020622f430980ef02120e9209cc873177504ae07786c113d904a607783a4824303cc09041119cf20442090c121077d048e14e87df0a7504760798a29023a0efa090c61301dd047642380ee822339c408188bd0c2603bc1df810988fa3a143a441079b4e18fc394410593be1d0a081c9df1d290406700873081ff380470c40fd8cb21c7a005c00b0e3d03de76d866281eb3b6c23c40f39dba1872078cedd0cc503be76e847881c71a7453e4013802629da070c8790fc1037e3e284e481af115c53e40a9815229ca00bc495002d02860508a7280972b64025400f801e035a06ec1cf14e9034e2a68a74819706cc53b401f8e7229d200dc01f0035030e0a387ee8167125411740af887629ca028c0510c1101b618d8a7a80a30ea41e24015802a001c53e8a7b125a158c2d2888714ee197453a83710fda26ec2414049800621e2015c59f14d5005653b805100da29ec00a84ad0166001c2b3822901a60b0453588610fda240c4ea87d5091a166c28884ed10a9005653d8051000e1974538802b14f202bc4ea806d120612d453b8491127a07b40f589070ace1fb402480c30ed6210453586450f7204242a980dd075e05ec0658501132e03cc1c883871232005206ec02b14f229c453d800700a201b432e80af0165036e4ea88f88167001c2b384b513aa08a453f40498ace12d43f6804881530b34346827481331d944de8a10812f24043c282ec80db29c4552800700a229ec1148a7114ee1fb44ea806d013212b421c876312ba02cc3f684ad0872001c114895d0ec600ac53c80a908ba12a408489d508f6036c04b80030d9d036e1b8843912ba02ec0158a79000e26ac381817d10fe02540ef80a50bfe0374150812901b6038c06f84210fae094c1868a44816702cc47685550ec6001c3ea89d50fda08ac05d887f012a1b3c052800301ba0a3c424812b11420f0c40386c881670b0438187010006025e003822912ba1f544ea87ed0da621e4424880d012e0d42054c7ed08720f844ea8375067210a401d87071082217c407826d0e060934431409994e229dc0368d0b005629e41f0800714f61f544ea87ed00a2197460486d91b2602a453d8a7d000e29dc4898a750746155429a87ed0d4a1d8c4ea87d510f212c448085b1013102a605986a51d5e377c36988791092217442f820307e202a4003822913aa1a044df84fd11f224c42b0895d012e0252054cda70c7e1b8c32c8c7d021a1bac38f84d10e523b743298e1f1ce229e474280a9159d025e2af890880db00ac53c8a6b137e29dc53d87ed0996001c028865d14e202ec0368a7b14d61fb422e406d94ee012c1574051805629dc0368a7914ea025c0708a6b00a229c2070c7610d02296a04bc06d14ee29d40158a7901761fb455e834914e20d5c535845d14f501b653a8a77005629e400387ed14f627543ea806d16be0eb43898a7110be038453b8a6b005629e402d8a7508f60dc42f685df0456080c2e1866f11b101b67428a7b13aa18fc3f68da714ee29d46f0802b14f2001c60480bb0dc61964538822b174e03845358c7d039a025c1f08d931a1610fc75789fd021a11b405986eb072621e438f812310be134410187290a32127c3468c9110962d6c3218b77010e17846cd806d1bd203bc76e892d16ba0fd423083de81df387c53b8e7114f21ccc49d836081c3275434086cd12261c2a06ec393023902ce53b8371000e02cc2368441078d025e3f68a7914ea11ec214898f04aa025c54182c510be2102015c02b166e29ea06cc9d70d1a26c2069c7610d02296a066c5190e5d02e6214868e81670e7c54b40759b2601d2015ca770056001c256844881631dac3e440ab919e1afa050c7890d9d01f648184b08057001c224800714ee29c405d822b00560284412846d0b12027403e8a7b0162210c3ea89d50961028653b80a107260d62050c02b14e229dc055822b0176001c14b8a7b08da1f540508759013a01f405889d5096102c61cf8903176e036408d402b8156001c53d820b14d618dc3b08365139200aa055ca7703b229d2054c6e318fa04640868d9b0e3601b420b40a183d6053204fc31b15e5026e5cf8168813329f44898a75095a0ebc0ba4097813e29e204ac59307f5022614982990a6d01ce247823080cf0c4453e4061941e236a01cc2c7024100d653b829d0fa5005e116803880272e7c01a4007800e005c0098a77051a019a009c0890e56004a01aca7506e20ebc23d89eb0f4207ac4b48b630f22093c187899e8057181c35380b88043002c38f8cc905c5004e53b8017000e004c53a83711375004e53d8021006a022449a80130b3224a2009c03514f600843de891d002624cc0448a0d128628ac511878d0bd61e4c25c82b6802700d40448a7b00c2004c0154061806a008453d8007002e23045588881077a19044944021800e005c53b802114ea0dc44dd402194f200d40448a7b0042004c015c641126a) (ReplayFast.packedGroup 6 0x22aa0c0ca7512a20602106c68908ed082e53c8adf0c622542100ca75040215544768752841305440b38aea840b033c058413394d613f43b188ed09ea159409941ab957e15dc1654051879619ac2bb8c7d00a100e60d58993133221e2019ca73006600e45378763120a29ea101c6e50f6900ce5378a73007229b40038a7b145e02bc5378a73007229c45368a7b000e00cc2368203040a00e41018a7b001a29bc5398a6d000e28344b588871251081653c89d50fda21e442e89eb0401080e5368a6f14e600e4019800714f628bc3f680070ec629ec236801d0faa03a44ea892d031d01260d58048840329d44768426815f29ec496831880fb215c221858d1669007e53a8555003d00e653b8a7314de02bc256803903f229ea01cc0af095a3abc6858a73006618fc6d38d9317e612845368c9102721bac07e84d10e52387c03e816102ca07dc0e6803914ea378428c89ff14f63a1459b89d51ce2133c63e886b16b6190c5bb8087039e195439f80f3074a03bc3098ea7158a28a40eb8de90bc201d20fcc7ed0f8610e449789a2807329bc53980af095a29b40fd80330fda00e43b188ed14f611b43ea843913aa08a415d84b110f210644ae8565012a240447d885b0ce61b3c40388a1040e2c6c44f407d94de00cc5398039015e12b453687ed03f229c403e8a6f14e602bc2568a6d03f600e401981fc80fb29d453d846d0faa275403e84b110f2133c53583e109ba22b400787c514060acc4d982810582201431941fd8fda29ec236843913aa08a415d887912ba150422141fb8ec6165434b86d300061c020fcc0af095a29e459b8a7a836729d4216827d132e2b4a0d8c7d514ea13d447685550ec62754322822910f212c420c82bb12ba159441a880711421b22057c0af130629c2057c0af159e29c2057ca79166e29ea01cca7314de001c5368039095a1fb434687c314f610e44978570807300e45678a70807329bc539800714da29e453d868d0e8d00ce5398a6f006600e4057865d14f502be0038a6d0ec6241453d4033807229bc53984f50ec623b40fc8a7714de29c4539803909ea02bc0d9876311da155453d822903ea0e5456784ad03be051c1408593012a15c44d1867314be1b3c052869314da08cc1f08ac90112016401987250262280c0d8853683f329ac27e8565026729ac27e82e1137e04cc13c41f58ace0b0452d41b3800e12445c98a6d0d1a29ec0ce8147029215c2057ca7b007229e45378a7309ea1d8c53881b3130602ba0efc22913aa29fa0d9ca790f7a28744768555137208a40cb891b0d46101c43f855083372fcc0ad876716b6061e60f8c1d1402182c3584111800e29b201cca7714de04441ca8039052e12b40cd411180720a5c2568a6f14da10cc0c38a7300b21d8c5ac80070c321b3c4f7803715ba29ec3ea8110830f00e45388a7514de2b3453c8a7314da08ac3b18187086a12b414b8671076201ce039834f070611d41dc846883372e345454141896629aa074c7ed14cd00e601c8a7280d307f40db403994ea29bc0748a6f007201a453686e50f6903a60038a6d015e29e40748bab14f503a653d8ac10f8a137453840af800e29b44dc81df14f501a65378039015e29bc01c8a7514ee1a0434a869714d613040748a7914e20f84050808900b208ac53d801d015601a2057c7630d96007453d40ab8d0229ac34686930cde0e543b180c5018e19d45018001048e0b042a48831066a2b92050c6970d2a13043b1859109be0b0454884df05b629e423d81a9015e028453d842f0c721f6c12b8a07107e2a2446583f30df623f40cd8807015503a634b8695141a259c53d403994ea29bc0748a6f028200e45388a7703f201a453c8a75018a06ca0a0ca6b05c21a044df8a7b13561fcc2b840e994da29c404e8a7914f62b043e284dc813b1a3407489b90ec602740a085950da61fd417f86b906b90276346876315161a444d18593124e287c35982b8807329bc04e8a6f03f229e453883e10b2229dc3b1839500b208ac0fa80c5007102763b18a5a8073027401c883283f32cdc53d41f58b2211b43698a770ec61a4c34a81e70baa1b3a0f3c88915ca152413c800104ee26b401988f509fe13da0efc91b01b1076638783cc83af14ac3db41cf8a561cba0bbc1770065007e53a86c3003d072e26081de81b726fc06d41b394e229f426e85d9036507264338600838328a40e040178862005a097cb3907de0fa409741c7910e1a620e2c6950d9507066fe8174837b0a5c39d838283771fc425d412b895a0ebc23441219d0a29ec7388a7914522b143a4812b024106ce0078a028363092413d41af92fe29aa0b4c6970a4d04ce3f9848881733a6c74e85e306c20fbc09980b8821b04346698bf319d22a1441386bd02d1069605e80fc807f0b7c01f419d8ac2199a0cdc257058e22441824193872a19d428f418d8e2e04120c4c68d13ae24b43f689b5136e27e42d489bd0ef213aa09ac9bf0cf21a2c2b080da817304d454340ad991e29b45f98a6b18fa21ac056403f807e02e2095ce091c16226c07988e502560efa056cb570f3a05ba038ca71092229dc1198a5701460abc05680710ce9040e73c8a290205060e3af8de882fb125c24885a882eb3a147388ac514f629e45a883f112c23a9c73c81559ce229e453d8e8507e205520b8c1270c2d05be5f9816f16ad)))) (q (q (ReplayFast.packedGroup 6 0x194452b89db13b21cec05a89d7041a107c0de84b700d6129c20484e304ba2ce43ca401b803629bc539806f0d1a2a2c2ca8593033a29ea037c01b14de29cc049800514da29cc537806f14e2006c53b81fb14ea016453d807708be07b40f580790112023453c409394d60b844df86810ade25743f989ab14f5023636f85828113006c59b8a7a80f329bc53b87630b22296c07d86cf0d2a17540f34077800e07ec53e8527125a2754332406f94e601bc3468a6f0ec6001403b8a7103da07ac51082b10d9501de539801b00de29bc53e86e50f6901be0378a7314de29b40038a770ec629d4002805914e207b40f5822b111228842368ae1018e1b4c03b801b166e29ea03bca7904fe071403b86cb098202aa03bca6f0036001c53a80a1133901be5378a7314da29c453e800714ee29ec23685a5030e1b4c26089ef133a0a0c044406997e621ac1a3806918f9006e00d84c700de2d642b78a6a80e731f46048bf3191e02b40b8863c80df29bc5398763003629d40028a77095a2d64367823300ca29b4039805900de1702039ca7314de29dc14b84ad0ec62d64367823314da05ec21a8a71037201ca032ca6f14e61d8c196401b94ee29f4537801b14e61d8c032832d0b26165453d84450ac6027a032ca7114e629f40dc8a6e80bf14cc09682270172046a00dc05f14f229c453d8a750036342c6c98bf3094229bc539800702b61bac07e84d1191e29b41c7852b1bea387c7388a7d1bc22a2c015897f0eb60b9c1588b59017e31f4670876f181208cc66485430956129c1b3886b1d0a2ddc086816f172a223c6cd8185157e146430d81cf10ca28ec32a8a291cf2262445e8e8f02aa04140a8809280bf29f4537805f14da29cc3b1832d0b2616543ab81e914f614740b9821080bf29bc5398449000d017607986130251011e0e6839c806737d43a2400594de29cc0238005006629f40038a6d0dca1ed2023c033000a29cc2e28a7a808b0154047400994fa29d449a8555141e23b434587630faa03b443e8937088a161c11d895d001202543fe88071142134a01bcc8f17e631f4435815b13c6066c10b8b5b18120a242ed4009926a1734579400594f60014539803314fa29bc03b897514ee0e4c004868b14e201e401b803314e6058c537800514f6019403b8a7112ea29dc1c98a79083e022c5388a7702c629bc0198a7d14e60014545803714f6019403b8877053e0ac41c981bb0d16164c22280bf16ca29e420f89e3001206a434684c5081a0b9c20989b70ed208cc3c280e3005a22a442c805b00ba213c02f84b70192011c44282e9008a023203cca750ff20aac49b85a902fa0ecc5458017056208cc109896d005a01e2045ca7d0d162a2c2c98445017e0ac45b289e303521a3420487ed05ce26dc3b482330f0a038c01688a910b2016c42780e1096e032411a808a814f05f41774081819e0edc08d407794fa1a2c0ae406594f629ac0198a7d0d9a29ca00bca750aaa283c54589f90b261a1c3e6400994de29cc0038037000a00cc53e868d0fda277400482e70ed21b9400189cf151a21e442c8620800b00dc31f8da717e612845368c9102721bac07e8d93010229cc0ac8d0b09a21ca42ca85930b220ac40e6816314de001c0198a7d14f2387c53b8a7102ae2ddc55189e514f62c2c3fb8a751bc2068c1c58087039e005c25584a71d0a019431f8da717e6128409c86eb01fa364c268872902ae2ddc55189e514de29cc0038595006629f42c98b0b1bc2021c22280d70ac629c41158ce10b22302415887630cfe18b4313855b02be029c03a8077183e280409381b70b42001413d8215043a1bfa053ce85161629d40e78a7d0fee068c538822b14f20cbc29987a7014e0852032cc7d10d6042c03a832f1d363a742998393127604b459c4017806e18fc6d38bf3094229b464881390dd603f46c9808114e6056468584d10e52055c5bb8aa313ca058c53780070b2a00cc53e859314ee387c53d8b0b14ea378404381cf088a035c14187f7034629c42c882b1039a29e4742801714e600cc53d86cd14f9005e63e886b021601d4197801710ee02fc3d3893906de019405c4159806629cc5378a6d000e29ec01b846d02b229f4517892d038d056653d87d514fa28bc3b187ed125a275436981dd031e26d2040ca6b14e600cc53e86cd14f500de5398a6f0066020427a803714ee0e545388a7d0ec629ec0518a8b16ca1fe449b82b10d0e16a40be89f9076608cc109895f0a86099a01bca7d14da001c43e8037146d02060198a7d14e6058c5378a7114ea086c10f8a7b14ee2a2c2ca8593088a2d945ac82b114f2107c3b1868d05ce275c2048233010229ec53e8445145e1fdc06b88af0a61020633d801b0a860c5c05f808102fe0a540af828302b2271c2ab849704320752040c83301020bf417c891e843f086c0198a7d14e629bc015ca6b0cee1d8c37282e705c226fc01585050d5e28fa10dca71006629f45398a6f037329b402c822b0866001c10d8a6b037229ec01b815f125a1f544ea86da843725fc53d421798fa2fcc647886b14da0ea4535819b16b6302406786b082c7058c5398a6f000e00cc53e80f914d908464dc85a682c700cc2248a6e821b33845f98c7d0752334c6748a7114d62a1409d810d07ca058c4c241878da6149a0b8cc09147205c2028cbf300a2061c1e5420f8216) (q (ReplayFast.packedGroup 6 0x7c0028acb0a5a29bc2368a7914f61f7c4ea87ed0036005c5378a730ec621e41c98443171a05aa006ca7b002e29bc5398763145e00e45368037009229ec5398037003a006c00b8a6d14de1d8c00689d50fda071423686cb10f21b4c16081cb0885012653d8a73003a005c537876300361fb44ea86cf0092299a01cca75040213d42c9801d088a1a7a01bca7b035e1fb45398a6f14da006c00b8a7114f617145178037013608ac2368a79083e29b40bd89d5125a13241fa8403081221e4592815f15da110c4c081be806f29ec4ea8a6d0036005c539803714de11b43f88a7b0faa1d8c25888791202110c2a7844f09921b4c0ed8920806f29cc5378a6d08da006c00b8a7314f61f54537876315ea2754258871905621fb401c8187136900ce5398a710d1a1a2c4ee801f09e229e40328593012100ae29e81d703b2040a00fc4ad14ed005e5398a6f002e00ac002801f14e229bc539800714da005c0a08a7914d600cc231849d010629da019ca77003e29bc539800714da005c5358677000a29c41c987630a161f7c195402b826629d200fca6f14e6001c536801714fa00aa00bcbf3094229bc539800702b61bac07e801b0c7e369c0028d93002e00cc4a9871b0e46223c55189e514e2007c53b8a6f14e600cc00b805114ea001c536804f000a29bc539800714da005c0198a71006e1d8c565816502c229ec59b87df0a5a21dc40c86cf00e22e8200fca771ce229e40038a6d1b4e364c00f800714da01a425681f914f501a623d816102ca27fc565800714da18fc034800714da1d8c03787df10ee0cb2034c52d08d229ec7428eaf0f8a278c3f6851b1c3e047200fca75003e236c242812b03f229ea028ca1d11b5013e256809c806f18d43458763141a01bc0f08b8b02961faa019ca7714f6005c5378a73000e29b4031803714de013c53a8a73143a00ca01bce7114f2006c31f8da717e612845378a73000e056c37580fd1b26001400b8a711a1613443948cc912a62ed455189e51bea013c6ef8087020229d44768cd3159600dc5368a7b13c6323c0288a6f14ea15544768005002e2b2c53987630fbe04ac24286f70d0a2e3c1c988df171a12fa028ceaf0fda01cc70f8c090caa256c034874f00a2079403a810880c712b40fc404f94de29cc0038a71006e29b453d804f000a005c5388a7b166e1f7c5398b37095a29bc0038a6d10ee0192027ca79010607e201bc01714f629cc537800714da00743b1832c806729d42aa87630dee23b43b881c3154e29d200fca7511da001c536845308ca007c3618a790e6a292c1ec841f0405005e5378a73000e29b453e801714f600cc538801b006e29f40038a6d14ee278c3b182e70dca1fb4196868d0352273c4e3876904661e1415880e30fa222a442c8a68806f29bc53980070eb629b2019c6290849005e53e8a73003629bc0038a6d0d161d8c53b806f14f600cc253832d16ca0ac42c98445072625d400b8a7314fa29ec537800714da00cc4ba8a770726006c0378a71006e107c0458a7314da03e453e403794fa03e453c401794ea29c400b85a902fa08cc5a283b3064228f408a80d50702018c1c2403394ee00cc3f8807d07262e32019ca6f14e6001c536801b0d1629f453d803300d639c431f8da717e612840ad86eb01fa364c68584d10e52377c28c8a75126a15544768e1f14ee323c6fa876300e625d403e82b112ba13bc63e803719c2055c4358ce916ee04ec5518d9b00ea01ec0278de90caa28a46fe82e7031208cc3078a3d02e901f65378a73000e29b43b1832c80e729cc2c8807c80d714740c040338fda02247388a7d14de29cc0038a6d1c3e37d4295801b0c7e369c5f984a102b61bac07e8d931a1613443948c8f14ee29c4046859114f601cc3458593088a055c5bb8aa313ca1cb432a839300de21dc6648ce112ea02fc1b3836f18120ac474284c500d61014053802d1b3601d4059853d009e28ec02f803305ae39e44c4818c811b29bc539800714da1d8c196408994fa29bc539800701f229b203ec01b13c629bc5398763019e0bdc03e87130bca1f442f981910f8d01ce53e8a6f14e6001c53680f914f101be37287b4808f29b4648804680d729bc086405580e614f2020c9d50fda110c058828e805b30240568c8f18fa29ac5f98073008206aa00dc02d003629bc0998a72805b0154037802d003629bc53984f514ee12b403581790b26077c53d406b803629cc016800500aa29c40358a7903da07ac53b888900de12b422f8a6f09ea1d8c2aa88ed14da08ac53d822903ea077c1ca8059028e164c43f84bd0ae219cc36780a5011e1a4c0988ac906a901be02a800514ee29c40f681eb111201bc158850280df01540378a73005a29dc538800503d607b4444801b14de29ec32e808900ee0e0a044c067076a064a03cc00503da29bc3b1855514be01dc0bb879880ef29bc2aa88ed0ec61d4c1da899711b608240d9406b94de13d43b1855511da1ef40cb806a80df006c53c87bd14de28740168a7309ea1d8c2aa88ed032e236c08f83da80d7287427c4055803600b453e8a6f0cba29ea016ca6f14e6001c5368763000a1a3401687370d222a8453880550ae900b65378a73000e29b4346885114ee0e3c00d84f50ec6155453e82e715161b945078a7104660ac42c9866113ce05f401680a314f606745a2820b0506) (ReplayFast.packedGroup 6 0x141b6805d0ec60f840048285007e08ac06589ad00020ed4124801d06862a2c34a8693001e1c9406e827a8013008c002800308f6013453b805d14e61d8c53d89d500b21a5c23680090fda26cc43c856110162044599405994e61d8c365402394f629e448d89d514c900263b18009004501365398a6d0d1a29ec02685950b260672026c06714d9011653b80c5074d000e5398a7509ea29dc0018a7114e6011402685910562018402c858480c329cc34a8a7b028e067453640178b5a005c362404d94e6011434a8a5c808b29dc0018a7114e601142c882b1009a01642c2404d80ba29d45398a7714e2000c026800f14f624bc0a48a6d0d1a0e22022c05d14ea29cc53b8a71000601340078001008a017453a8a7b14e629dc5388003009a003c497814914da1a341c4404580b20e54002828514e2176458985830cea17e405b8672801f10641ca8005050a15543b1895d15ce09e40078a8b0cfa15c43678281014a01145368a6b0d2608cc501805907c21c9408b853715ca092409b4045872a031c022404d80ba1c7453c4003800629cc27a8a74800729ec4ea805d14e629d4001887b10fe29fa001ca75000629cc53d859303be0172001c06114ee29cc0268a7b14e2017453a85550ec6001436586cf0ade1a54180800314d600ec349806b00da280c3c38ae5032a06d43f688ed00c901b653884910faa275414081ed0ac2145c3f388b7109101ae476875280cb06c4411406180ba1c7453c404d94ea013427a8a72809b29b402e8a75009a106453d87d5116214c2026c05d14e629ec536868d14e229d42aa8a770ec60014032859305621584348804d07120a4406c82330c8a1944061806b14ea10b453682b10b26164453d80970d1a27542aa800511520e4c051805b016e08ec4ec86c50d92285450d86ed048615cc0308239117e162a035ca6d14f6275453b80050a1e1b1400b8393016d01a65f9815b19c229c441e8a85104e2ae41af854a80cf29cc34687630d9501965368a8a80c729ec3ea819e80c31f54298851680bb29cc0038a6d0fda29ec4eb804d13fa24bc4ae8a8a80ab18fc0154053841e2d32028c10b169d013e6d3818280930184537404790721b8c2f440419d4e03da01ccea701e100de753814c8067367446240319d5e03ca016c9e5020100ae4f2872c804b00b453640238062001200fc1f914e500760fd8a7280370f54083401783320682007c95d173100363b18a750aaa1bdc34287810639002600288ed095d00165f984a11b260014537801b1b4e18fc5398017001205840b286bd001e342c53b8a7b0a52003423184ad19923abc59b81f9034a1fb44ea81f71ce229b4648801d09a2133c70f81391b3601d43948c7d0e3636bc551879b13ca3a1423681b1039e195439f805d1d4e2b1451481d71bd614f455f8ce1008d003600b8a7b001a002200eca6d17e61284648813900121af4181400f94de29cc53d802303f20014537801b14e6005c538801f004629ec59b8a7914ee07ac0f68a6d001e29cc5378a7b0012008c322801b13aa1fb400b87d5003e1d8c00e81a9125a1b3c27380e90fba000c26084b110f2240447d8809101a204c10384f6801f009413f846d16be003a012ca7314de29ec004864500361fb400b876314ea06c4114800312ba1b3a011c01714f61f54538801f001205940b08a6f14e600ac01189e30c96037c012806714ea265c46d402593c61f540b281610c96037c3458a79174225f45c587aa804729b40028a6f003629cc00b8a710012007c53d802b03da1fb41158023075e019c23681b0804729b40fb817b13aa1fb43ea816502c2008c200858901be00945d4402b945e02ba011c76314f226e45d08b8b0eda168c2ca8340803f005c0048a7b001b29f451780ae8013005c539801b14de29ec006801f001229dc031801f1bbe006c31f8da7000a29c453d8a7314de003400b80091a16364c5f984a11992069426887290a3202f438e8e7114ea194c4f183ad0faa008c7578bab0fda1d3c70f8ce10056164c09a8c7d02320ea46cd807512a62ed40e48de90e5e1edc32a8121006e0154387402b803e29d400b8a730036003453d800514e229bc00481eb0e3a29e453b876300ee1b3c33a823301460e4c040804080470014537801b14e6005c53d800d003e0024538871d14f229d453b87df03d60e4c5bc8b8d00ed007e53d800d14e629bc0fc801f004600cc0064023803e29bc539876314f60074196800c803f29ec00b8a7d14e60034345806d09821692006ca7b002e29bc5398763005629d4476855509ea008c537802b14e629d4099800d14fa005c537802b0e3a29e40028a7114e629d453b87df003e29b403c8393056212ea011c7ed045210e40ef8419004625742a08822806f29d400b8a73045200145378a7114fa275438e8a7914ee13d40f5800f0f3201dc2c98a7e80570014538800d14fa2b2c53d8a73005629ac01b802b14e6003453e800514e22b2c537801f0a5a0ec453c403794ee1fb434089bf01b6132c274402b803618fc6d38bf3094229b464881390dd603f46c9800d1a1613443948cc912a62ed455189e519a629ec00b8a7314de073401b8eaf166e1fb44ea8e71040a302423686d310f2387c42b81b7068e0f2c6cd807500a6073c32a81fd099e378463e8de90c2e00aa01bca7714e229b4539800d14fa))) (q (q (ReplayFast.packedGroup 6 0x2ec1578393000a29b43f68027112e29d43298e1f14e61a344ee863f1b4e015453d8b3714f239c400c8485007e25241da8e85023229c44558799169a00a4018812507e100660028a6d14e6009c53d80970faa1a344ee801d14ea00e43f68019004a1914363802b0f660aea012ca77000216ac1ba801d14ea23b40028a6d000e1fb4013889713ba29cc0128525006620140604035804e001453683ad14f5009e0138a7a801f00146478839001e254a010c005191e0082013c011000e2cdc53c802714e60014536868d13f1009e53b800101760abc1c98a73000a29b4119878314e2028c248804f03d607b434d8321004e17f2008c007000a29cc536806714f5001e003801100c229aa008c01d006a00445384035800a001c0008a7701760abc00e8a7511da29b45398043007629ea015c85b10b216c425c8b1b06f600da003c00714ee000405d82af053e1fc401a801d14ea23b40028a6d005629ec4f187d50e9e00ec0b28a710c96037c031403b800a29b43f889e30faa1d3c53b801d14ea10b4538804b008229e41638770806722bc45684d2804b0074012800514da261c46988ad0a4900ae00e800714e2004653b800101760abc14f8035072629d447685ab0096124400887df008222e40318a790eb201940a2807f058e03ac07387c508160fe43de877114f605b40424007803a29d453d8007161900660028a6d13c61f543a7801d14ea29cc06981f31146230c46386c70c91001e0028a6d14e629ec00e8a75144e25d402b80330f8e29dc00080bb062a0a743f88b4506960de45c4803d13c6180c026803909c2284c1ff840514f21da45388497007600b402c80b30972256c13487b30e26213c13582790056016c003825b0ca2148400c815304b2012409783dc807b000453b80bb081a0c52011cc0914e600146478a6d109631f40228af2803b29ec53b8a73000a29b4346801d00ba00041b889ba803b008c53b84ad007a0002004c73f131201340048e710039008e537800514da007c53d40078046001a015c113021e00aa020c0110246000a01cc8eb013100260048039008101a600081d114f900261d280f5001203ba018c009006100e6004803880cf2eac53e404b8012012a008c00900210196004849280c700245c0406194a229f202ec50914f901661d98a7c80af24d453e40558012119a029c6cd14f9013e0048ace809b03e453e404989c629f2022c4ef14f900fe004846e8077288c53e4033910629f2016ca2b14f9004e53e888309b5002653d800914e62eac536800514dd00265388013001203e4539401394da00145374009801229bc53b80bb000a29b45398a7b005a28bc53c8b9f1182004c01e86c3141e1fb43ea89e30066192c43a81ef09c6195c0ff8513075618e2016c00914e62e7c537800514da230434680a30922002453c8a7314f62e7c0028a6d14ee004c01e88ed13c625141c980bb00ae1b0c5078437007e1fb43a7827d0a46192c2db81a7004615e2015c13f027a1ba200ac63f1b4e364c6fa8aa3005600b4295814e800b0014000400d921629ca004c00114dd001600a8a72800729bc000c00d14ea002400182b10002001453b828d106d00360018005000229dc14682b113c1000e5398763000629ec00381690d95000e0248a75001a29c400187630aaa29b4000804f008a01340b3803b075e29dc2568005051a265c1e38ad506ed013653a803b14e201340038001075e29c453b84ad0365013600083af14ee12b44cb88da808b018c003403b800e1c7453c400d94e201243b1800714f6000401d8a790006275423687d5009e21240068001075e29d453b84ad132d0036000804914ee12b4002828d000e22b4006403b800201340038a7b009229d400189d5143a11b453b84ad0ec6001414687d50076013c424839f008a162435680d104ae0e7c4518a9e809f269c365404d809229d450e85550ec629ac31b86f2809300045248004800729cc02480030002012453b84ad000a29b4026800100921ffc002404d94ea1a841dc83bb000a000414383828093001c53d8005009229ec003865d14f9012653a885314e61d8c0b48342806f28941564031819a1edc32a8a290e7e2b14018803701de0e9201fc86d14e900ce53a86c3141e24fc22188d310f2143c1cb8426804b29d42a988c90b91008e02d85151125005e6fa886501fe226c5838dfd03a6014a004ca7d000e29ec49680ec800f001c53a8a6f14e60444000800514e61d8c53b832d051a0ac44f0400794de00240038a72801329bc0048a7d141e1554000800517e6128466480bd1bea29ec536815b13c6254c5398d0b16ca012453b8b0d0ec6062c5bb8e1f18120a341c9888311020cb45d687c713460ac4477836d14e2338403489f909de24dc28e86511bbe2dec0f88233004a39c400b8a570a8622a401981e505aa01540d6804f0caa21940e0401d9166050a005c7150015003e0238714801329cc004800714dd00265378a6d000729dc0028001095a2594545400194de29cc0008a7d14f601740b4892d145e29dc002865d14ea0db42248a7914b20954185876306860a9418986d48003000c53b805d14e629ec0028a71009a008c00485910b2a164c1588561019608ac4ea8b2314fe1fb4535800113660f8401d8277101e1512004c00914d615ba004c02314e601345388a770006) (ReplayFast.packedGroup 3 0x6c39480250ed2009c6fa802914f239c453d8e8500ae004c4ba802314ee387c5c48a7102ae129c25580bb07260dac6c98b7700be021c00a80170caa28a400487ed0072284c2708053136e1b84016805914d6151c19281e300a100a60028a73009a29b2013c01d14ea180c17a88a701a622ec45b8a27000a29b457c826e804b0014539868d14d900860038011003a29d4017801914f5006e68584d100d2364a00cc00514da29cc29782ab0ff100460028a6d003e29ea007c005191e29b40238c09099a02a2003c011000e12445384007803a377c6858007002200d4604800f16ee29dc00085ab06ea021c6c980210036)) (q (ReplayFast.packedGroup 2 0x8ac1738a6c801729c40008a7701760e5453d800f0146276407286d0800300045374003803229dc001800b14f5000e256800314de2304003400f801229b40028a6e80170024536800514dd0026537801e800f001c0088a93004200440028c8f003a29d4003800f0016377c6858a730c7e29b40008da70c06) (ReplayFast.packedGroup 1 0xa6f000e29ec5398a6f000200145368009000629d400587830c8e0ac400640038006002a002c00514dd002e538800b0466))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000400a000004400002000000000000040008400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000400a000004400002000000000000040008400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000400a000004400002000000000000040008400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 102, 157, 178, 182, 205, 207, 218, 235, 250] 0x40008000400a000004400002000000000000040008400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
