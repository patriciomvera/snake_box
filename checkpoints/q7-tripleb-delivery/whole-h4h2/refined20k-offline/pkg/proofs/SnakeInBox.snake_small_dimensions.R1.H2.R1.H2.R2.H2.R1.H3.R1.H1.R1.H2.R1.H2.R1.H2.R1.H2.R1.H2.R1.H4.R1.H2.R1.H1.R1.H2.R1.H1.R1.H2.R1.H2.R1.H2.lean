import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d84f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437851) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1171a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3945686d)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43685d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b45588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b435865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1da3ac728e3)) (leaf 0x16a2cc51833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842e851) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2744a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1181d3)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x13e26c4b88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d432845) (leaf 0x124818))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1ec3983b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba344668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5602c)) (.fork (leaf 0x16629c51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e2444788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c72869)) (.fork (leaf 0x16625449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1121d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b23544c859)) (.fork (leaf 0x14622c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca1b432863) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e43b875) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744680d) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11a804)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e2644b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1111c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846c8a1)) (.fork (leaf 0x15623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1722dc5a8b3)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12589a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1b23542c855)) (.fork (leaf 0x1622bc5388f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x72064)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239c53867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbcd722e2)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc29833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x134838))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61cc35863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x110197) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110a1f)) (.fork (leaf 0x1822844e899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15a2744888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb1d5c2b6)) (leaf 0x17a2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea354698c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21e434865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x6604c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16626c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xda1341680d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219c32829) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xea1a432825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021e43a859) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20230440841)) (.fork (leaf 0x1622b45288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10d1cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x85)) (.fork (leaf 0x14e29451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e18d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe619431823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1422741081d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1962ac45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10f19b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10616f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d452825) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de39c638a7)) (.fork (leaf 0x11318f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233464851)) (.fork (leaf 0x1021c436851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12681c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62b45588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb0d5a2b2)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842c851) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba354698c5)) (.fork (leaf 0xea1cc32855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456891) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5a034)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23746a89d)) (.fork (leaf 0x14624c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56891) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca19431825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021e43b839) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec5588b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4d62234)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1762cc5589b)) (.fork (leaf 0xd619431823) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63b4758cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc2b837) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d639c728e3)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1da394668c5)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd219c32863)) (.fork (leaf 0x15e2ac5382f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x79072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x11018f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xee1cc31833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x105163) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d638c5586b)) (.fork (leaf 0x117197) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43282d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1422744c821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xce19431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ea35469855)) (.fork (leaf 0x102175) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d21a432829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846f8d9)) (.fork (leaf 0x19623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de3ac578ab)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3585b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da3346288d)) (.fork (leaf 0xde19c2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13a844))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842f851) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c64869)) (.fork (leaf 0x1a62cc49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x10f1d3)) (.fork (leaf 0xf21d439865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1111a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1be2844f88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15224444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1d436865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1722844c889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e434859) (leaf 0x132834))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1942a845)) (.fork (leaf 0x1622b45282d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1181cb)) (.fork (leaf 0xe21bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x87)) (.fork (leaf 0x16629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11718d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6d66234)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec5589b)) (.fork (leaf 0xd619c31843) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1b235c6a8d3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d88d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43a86d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x15e29c4782f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c43786d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x10c15d) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c437831) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1c61cc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac738e3)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842e821) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10e1f5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fa3746689d)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b454831) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1d432825) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5702e)) (.fork (leaf 0x1662ac51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x15e27c4888f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431845) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722644b889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e43b869) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d63346588b)) (.fork (leaf 0x1da1b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4561234)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1181c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ba354668c5)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc34867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20238440861)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3344684d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x73066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x10d18f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbd5732e4)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc5a839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xf61dc39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3783f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d638c6586b)) (.fork (leaf 0x114197) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8)) (leaf 0x1ea2f45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe619c32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023846f8dd)) (.fork (leaf 0x15623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1622bc568ab)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3a473867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45a839)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a626c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1101a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0x13224444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c457891) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43a839) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xba15426845)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x10f1cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7)) (.fork (leaf 0x15629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6565234)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4e899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1da3ac668cb)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102a03) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10c16f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2402803004003004)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c53867)) (.fork (leaf 0x12223c46889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10215d) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466891)) (.fork (leaf 0xee1d439863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x19631c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3282d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb155b2b4)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f62f45d89b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba35469895)) (.fork (leaf 0x1ea1d439865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c456831) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1ec3983b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xba16c2a853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba14426845) (leaf 0x5b036)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e27c4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb956b236)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d454839)) (.fork (leaf 0xbe15c2781f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a473869)) (.fork (leaf 0x1a625c49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746689d)) (.fork (leaf 0x18624c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1b434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b45582d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1da1b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xe619431843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf616c1d81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x19626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3946a8c5)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x118a2f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b452825) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x11218f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c728a9)) (.fork (leaf 0x13625449883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646a859)) (.fork (leaf 0x12622c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219431825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13225c4a889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c63897)) (.fork (leaf 0x106a0b) (leaf 0x105603262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822844e891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb355f2bc)) (leaf 0x17a2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xce19431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10f1c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128820))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846f8a1)) (.fork (leaf 0x13623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1f63ac5d8ab)) (leaf 0x360300588ae1582a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x6d05a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c638a7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbc5712e0)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842e859) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239c54869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1111d3)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde13c1780f)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4781f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea19422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2944682d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1c629451883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2444788b) (leaf 0x139842))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae15429843) (leaf 0x15a29416825)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844f89d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639471863)) (.fork (leaf 0x15a2444688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1d239c728e3)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33847) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3946686d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b859)) (.fork (leaf 0x1021f43a85d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437869) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9457542eb95c2213c3a182ea85ef144c57a42eb95c2173c53a8764859b0b34163815685d32b8c386878685cf0604374873f0dc90b8e11f8b530471077e1d883ad02dd07660ef8aff03b206f43c441df8382077c3c441b183622b8a170c42b0a350b1629f850e857f25c415f42c386ba0d7c0ab42c18266250c15fc97502ed0af62a1850e8577228450689d88573244c48a8158856f143c15ac35906ae055a099caed127e04cc4a142a986560cc40b742a59f2e3e9a108c2111bd50a861088de8853f08446f3429d8422379214dc2111bc5067e0cf8cfc8533067c67d4291833e33e2144c19f19ed0a1e0cf8cf4834f069c6774285834e33b2141c1a719d50a060d38ce884ff069c67341ab8356334213dc1ab199d09e60d58ccc84ef06ac665426f83563322135c00b198109a60fc8c6a84cf07e4634426383f2319a12ec1f918c909660dc8c4883af075c61c425583ae30da0edc1db185508060ed8c288353306c10081a9181909361008c08813b2b6c04e424587ca0f4a114c35302ad089e159831c843b1b143638b008437227c50689da843337f46ff8215856a2baa108cddf00023782107c803100a201c4048177120e242458041fb87e60f5a0d6c1ad15c507d6570876b170a1da20e9cc41188607463178ae48137190c04d8ae6835733140c08cc6834f338c67281438e2a2b8c0a18ae70e2d068e6698b3f19a9068667f8d0102d705ac0ba8ae10e762b8a0cfccf1032a33ca05accb1195e2ce4642400b801632ac64c400b841e02d40fc8c6d03ee317c0fa8c4f03ae30fc0d181a1034e06ac0e8819f00163e947d18bce8017002c5ee419f833e2faa0e8c1d117e906ae0d58c02834f069c60941a18342308a0d1c1d3186102d60fc81f70372075c0ed8c81190631c46358c5b18ba314c6258c39185607ec0d481a3181630346038bfb016a2fe20fdcc1b182e07ea107c1f903ee06e464a8c97190a081c63e8c6b18ba31246208b211885081e6428c6f165e31c2100c20117ee05e45fc420183462fea0fdc6a115bd07e6630818f18c507de0dc81f5189906e60fb81f9037206a40d18c1d183e305c6058c0d180e2fec0598bf883f3076c61641f783ae30ea0fac1f503b6074c61741f583ae30f20edcc250006309a0ebcc3302f630d20e9c1a1037230820d0c1a7034230420d3c1ab034e30020d5c1d103562fca0e8c1d103a63e8c7d08bcc83a7002c5ed41d1833e2fa20dcc1a10352303a0d0c1a703422ffa0d3c1ab034e2fc20d5c1ab03723e847cf8bca8373002c5ec41ab833e2f9a0d4c1a103462ff20d0c1a703422fba0d3c1a703523e7c7ce8bc88353002c5eb41a7833e2f920d1c1a117da068c0d38f9b1f322f120d3c00b17a5068e0cf8be0834306840d18f9d1f362f1a0d1c00b17a906865f1819f95b62f7a005cad717a100260048b83001506760048b810015066e0048b7f001506660048b7d0015065e0048b730015001e0048b59001500160028b11000d06560028b0f000d063e0028b0d000d000e0028b0b000d00060008b09000506060008b07000505ee0008b05000505e60008b03000505de56e8ad915f905be56d8ad715f5056656c8add15f1055e56b8adb15ed0556569800a82a72b440054151959e002a0a7cacd0015053655d800a829726b400541499356002a0a3c8cd000d05164658006827f23240034139918e001a099c8c5000d04c64618006825f2304003412d917e001a094c88f000504964458002824722240014121910e000a08fc88500050476441800282371cc400341198e5e001a08bc72b000d0456394800682271c9c00341118e4a001a087c723000d0436390800682171c7c00341098dba000a083c6d90005041633080068207197c00341018cba001a07fc659000d03f632b800681f7195400340f98ca6001a07bc651000d03d6327800681e7186c00140f18c2e000a077c6150005039e308800281cb183c00140e38c1a001a070c60b000d037e304800681bb181c00340d18c0a001a067c603000d03363008006819717fc00340c98bfa001a063c5fb000d02f62dc8002817716cc00140b98b62000a05bc5ad000502d62d480028167169c00140b1800e169400240af800e168c00240ad800e168400240ab800e167c00240a9800e167400240a7800e166c00240a58006166400040a38006165c00040a18006165400040998006164c00040978006164400040938006163c00040918b160022046c5850011022e2bf8008810f15f400440858ab20022041c55100110206282800880fb140c004407b884a002203cc41f001101de160800480eb0a240004073850e0002038c285000101be141800080db0a04000406b84fe0002034c2790011019e13b800880cb055c002406382a60012030c14b0009017e0a4800480bb049400040598242000202bc11f0001014e08e800080a3046c000404d81620012025c0af000901260528004808b028c002403f80f6000201ec077000100d603a8000806701bc002403180da0012017c069000900ae033800480530184002402780ba0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xf6c57743d987b22bba1ebc3d715dd16060c786628aff2514576457d92822bb204ec09b01390a2e000828a8aef250c57645698302049a1bfc37f15d90e061c08aec870b0e145764427832e109a1c1c38315d9158e0bd807e805b05e401641b383662b8a0d7c1af15c506360c68ae0830f061c570418383062b820c4c18915c1062e0c58ae08abb0604372420984122b9a102c20515cd09f6003827c8417082c573455b8ec62b822acc76515c1155e0ce8aca864f0c9c575431d863a2baa004c00915a915563ed8ae48a23144457a45538d662b7a2a8c17b0c3d153e35b8ade8a971ab456f45498d6a2b7a2a2c6af15bd15063588ade8a6b00242c6452d83021f040f286e50e162b9a13cca7d08b6275a021c0430baa2b820edc27903b632e46578cb10d862b7a0edc1db1931105e75284171d4d06160c28ae085bf0b5c16f81568a57212c316868c8a530d3457045278b9e0d3228acd350f2e34da21ac43502ad14364c2898d1601142e543850994be2eec52b44a9895230620edc1db1945126e24d8f6a8a0b126c7b441d383a6311224ac49518a9140e5418a5e8a032b9431584ff95ca201c3ef44fd9e8e2a247a443339ca60ccc72a44f9831e18ac4c8866289ef36244058d8a89df2b9440286ef0fc513965728ae7100a1f8c08587fc89c73a944bb8ea689b71e7c0ee817709af00140b744d59b8a09846e144d39b2e36646c48d8b1afa2d546ba44cd81360254262c7f515cd0f4657783d1165a0f6a0dac1b515c513064318ae2897b0cf41eb44bb87ae2d8c1e842c5858a2bd2256caef07be10041ed44ab89ce058425f44118e7e1d140ac426184c22b9c4398ade878b091c11b43af83de07b40ab43ab88222b7c32086ac86772b8c388841c84f7033c07088f484d70f144bb8aec84cf1d4c3aa815884b305e42dd42078e9e1d240ac41f995ca1f8c5d187de83ef1bb43ed41b980ba01cc0ab41ab95ce1c2440287f8834f29b44df846a83470ebc1d58afe833f394c19d8e548017068c13d819f034e075c67081ab04ce096400581b903ee07e46608cc3040e09ac6388cb10cf6310a135cc4918ba09ac6388cb118a61a5456f426b98d631646348c7f19223264653425984b231e413580b51919099e13580b504ce3244654800b198509ee0d08d0a8347347c68e827b1a1a068c687427b83ae3374142829904c7068468441d784f6098c0ed8ca903ae099c6494263997e076c6518c9883b7075c6478c8d040e06a463a41d78352096463d41a984c612ac25681d703b612a40d444ad83a6311a255c49518ad12a657584a915be305c2f38c1489532b8c60b805b1829129e6e880071ba5129670580051c19128e5758e1915de0b7470d44a19db60d7476e449d9e7e29fc79e449b9ece116c7b244999f0e06747c442699f1e00247c8426784b231fc134849503ee316a12cc2670932074c12c4499892a3162101c20315cd125e37a87da826f04dc0dd81b4892b314404d8c52892732bc65886d30d9a05da248c2ab05ae0a2a247c45b0a31123600082cf05260a2a245c6270fc910163f08ae487df0fbc1f284050d1912265378a5c890f050c04d87f304051216332866702b1120e5368a5c85d30ba40ac447f9e421274791447795ca043c08587dc88eb276c5db89dc88e724f457644718fb22b92237c08f02dd11b66c48d8b10362b92114c34f045108361068ae688d729645d68a6088d3145457a4467937626f40ac44658ece2b8222fc36115dd116e54e8ae488b32b7c358844308af1af40bb4453888e11140ab444f8986132457f444d95d60d74193444b920a242c0bb444995da250c5db894488872b7c35880f70d5910be49f8aec88531b3c3688b00884b283c5058a09141a05dc36486cb1601108e7908a111e4510864c5899102ed107e53688d114b110763c38ae286630d04198441b8f521e9458044199eda15347b74417930225f40bb4413968206ca207ca1314322c02205c9c313820562202c62915d9100e46888f687ff34ec6a84109928e2bb2073c0e7021205621abc42b06ad0ff608f812511ed0fd657181b7168606c21f9c6eb0dc90f2648083c887ab03d407e86b287a73d440cc8f52879f2d3c11b414781f6051a1e5c25b06190ece75283b31d4d0f2636089b287832bd457387110fee2ad41dcc3410a290e6657783d516ce0f4204dc09b15bd0e5673b8e8c87273b9c0cb8ee886d73dc41b5439195de0d441e8438f8876143a1c5cb690a2d0dee3ff8ae686f310c4288431f863e3dea1b5c31f1ef10c961928aec86cb282c5048b0086bb1064575435b90de21a443a830d15cd0d5e292851886970d2c359434d909e19a4345434b97161ad20f8cae703e20d24572411395c2213c0894349900a1ffa089c74315c21d9c0898764823304645704345880e2baa1a1c6650c3d0cc629285128233046408b8762865f1bc40bb432d87a62bba195c7bb0dc90c961c08b5d07050c8e57184e703610c86790849b1e450c7e7ba819b1eed0c6e56f86ad17321aba18cc84f0cd21a2218acb6b07a50c3e3a18a5e85f70bec577430d83ca08d20dbc1b715c50c2e42a8ae48613040408a8176860f0f4457743058d122e64343430387aa2bba180cae10eca2eac3b142ff95de266c4d28aed068e0f4a17ec103028f051c0bb42fb93362694576833d07b10b061608aec85f3) (ReplayFast.packedGroup 6 0x165a088c11b0222165a342c54f172a1502341ca6d1146037647b80dd11fd1a062e586bd0d1d15fe15f8177113a15fa33fca6d136a194233dcadf0d7618dc2a941f183ca07c45734679898e12aa33bcaed11462a6c21746638b9e29f447b46618c7a154226cc4d9097d197e4cd85cf0cb5197635e83088cb718b442a86888cb31ce43a883c515c107c638281f08caf2b9c38886411562131232ac0e101ba1a2a329c6bb0c4e1a32328c4350c55186630c8ae68c9f143c326c54315cd030e05f80c302ad192e3848596839707940e5464994ce29820a6c14d1601191e5708187167a0632322c5c504b1190e04d854a8c671d0439e81588c6306540ef410181f204042a943f38e7a0fca317c6290d761a321a4cae70e120d22315c9df13ba227c30fc6f302ed04e64ee813913ad164637985908c3b26dc4dc81588c372bb43158593020a15da30cc635100e16e61bd8ba90b1d072e06285b8838b07140e581de886b2834507817684172b9c1058b290419104e5718413036110ce219843484af095c1368afe82bf00dc061815f0059185e158828a86af0d5c57a405180a60144287461595ea150c28781eb03d2055a309c295051518460dd81bf03bd183e09d85688c1b110421f81568307060c5a281848c1706ec0df816e8c1310e42e8c5250a3516e612d824702ba09022dbc6710aa10fde1fb899d15d904a6094812313f916d67598eb507663a6473d8e848b673c0c78a429d9dee3b4c14e45b19d023a6a2d7ce811d2916b672c8e6e8433086472145ab9c5a390a253ce2d1c91128e25384a28b53363c6d145a79b1e36a22d2c3c91af115ee6b18d7889b7358c6bf4287850e35420d0c1a11a5913566898d2c894b0684693429b9a26349a140c2810b723b02140c2810b6e3ab2140c2810b6a3a5a140c2810b663a0a140c2550b6239c212ac25509aa396a12ac219094a391210cc21904aa0a0414d8df4843308647174255893a09542d78dba893b126c2d68da4893712642d58d9089330f242d48d7a87930f242d38d6487930a1c2d28d52850f09fc1438d3c84ff068413f8d28834309bc0d08d14832f265c0cb83c886571e640ea84da84eb1d1c4dc81810e1a1bb4195427384ea09ca1fdc57b07f506a60d485d0840306a464f8201093a32da137c1a904de126465043d387a6126a2dfc3d30b7d16ee2dd85be8c0f3c7c79746059e3e3cb2301cf1d1e59180677e8f0e8bff3bf478645fd9d960a822fdcea31d7117e67508eb88bef3a8c75b45f59d423ada2f9ce771d1d17c673c8e8c8bdf393c73245ed9ca2399a2f5c2911c7108466d782108bd336c410845e19b0e366a2eecd851b35176e6c38d9c8bb335646b745d79ab635c2005c00b1a9117560058d468ba3327c13741a98ba206a463b45d198e6322a134cf7f04d10a667be8268850b3dfc7c142639efa3e0a0ebc1d71a6109360eb8d2e8017075c0058d3283b7093468b41d78ba2098c14c828503b6075c66f45d1849a346a2e3c24d1a3109a67c08268863f3dcc18f449b9ec6126a2dfcf61093514167af85048b7b3d7428243d39e760f4a2ddcf3907a512a679b84a889433cd425444959e661252150ced905410a7e76b829e87273b541c984a11dc10e4e1c98eec8b733aa42dbce930b6b39fc2d9ce6d0b63395c26ace41094b086471542919bf60a42144cdf905110a0e6fb8282894737cc14042198536128c2528df104323802252c4a51c1d128e2518e1c8423370410842779b7e09da12ecdbd04b9129e6dc8254853716bc14d84a71b6e13546e344a7894e37522d7cda10b5b36342d5cd770b5335842d3cd4f0b4b34e4143cd2504ff0684688426f996a08020d0c49d03420a1c13f8cd7196609ba0d0c1a11a05127664e849998e6321a0e9cc0703a50a9660281d284d30a9413484991f1909a61348f94854b0a9424e84991f1512761348f9287a70f4c7a7849d1e890f4e1e98f58895312a47a6849d1e8512a61e98f56892b12547a5849d1e8112561e98f5485430a842508ee485430e4c778429f853e1284771429f87263bba14ec29d09423b7a14ec3931dd50a46148829d0432382214ec4a51c2d0a462518e2485130a2414882191c0d0a462528e148513128c711428385060a2410c8e0485131294709428389463882140c281050608647014283894a3842140c4a31c3d0846108828109aa373a140c4a71bb909de150827709aa373213bc4a71bb5097614f825d09aa372a12ec4a71bb1095614e825509aa372212ac4a71bad0936126829103b6336c141424d8342341a100c20105120a0413b8cd88403068468241d384ba12540e982550402093425445198df22b9215bcaf50a7a0ada248c169078910a6000849087df0fb41f7433195ea0d04292833116a61462212c33115e90fce0c083f280ff05ec04a807e827b282450584290849049e0c0816d027a049a1a1c17b068507c60f281f08b4729a45418a5c84e3098413845a199621b0c657459f8d162e3c348459d846e2d2411d451395ea14645a9851287ab0f5456f459b8f162b8a28bc51715e9143e2878af48b33146457a45978ffa2b9a2cac7f915cd164e3ef8ae48b231f74572458f8ff62b9a2c6c7f715cd001e003887e8b171e3c57145898eda2b821bec37d15d9161e000889083330664548458583362b022c1c005119d06760ce858287b7))) (q (ReplayFast.packedGroup 6 0x1e0a3f1c8a314da23fc3418783827e05da0f3c78303ce2b9a3f0caf503ca0af20eec99b134a2bb419e83da83ab34d469b81d503ba05ba22bc6bb08ad1f7e56f8541172615223eecae10dea29bc2ac437995ea14941bc405b80b62baa3b6c66b0d1909e644c82788ed706540bb46cb932e268c580410995da04242be44fd89fa3c6c30387a10d95186e27e876b0eda398c73a8e5d0c35076e1528d2315c62b8468786e103b634ac69f47d989fa1b2a2fec76b0bf90a763b6876b0539125627e849487271dac1c945c7854a171a251c0e509450a0e072828289370a940e9849b1b510a2607282888bd703942f5424d854a09323ebc2a503b506860e982a50341075e15281d68433074c15280e50431169615281d30b49126615281d3093109560e982a501ca095473744a583a60a94252449d854a074c24e47d583a60a9424d8da2850f0a940e9828684ff0a940e9827e84df0a940e9826e816b0a940e980b487930a940e983c91afd176600585d88baf002c2eb45bb89fa16ea1e9c4fd07a516fe27e85be895313f425444a189fa1282300c76d0c0117fe3b685fe853f1dac14f42a18ed63b3415047d38eda3be23e8c76d1df51f2e336866f02b10efe42583be80570614015818a82db05b40b88156847f08f459b823e8f83199c3a78644808f2b8426881850082011c18247b989a635746b347b194ca29ac58047af95be02ac2f184588f5b206440b81768b132b943d9880703f10efe434874d10890ede570858917421192169c3b7077e2bfa167c2cf05a6055a25ecaef07d212f23d4c165078912ee25d8aee8d8732c43618cae8f4f31bc3358c7084032bb473e83b304011e960b987a384b608f23d0cf2908451e7642a85588f37074c152827f07fe0a1c28a8d228f2f2b8c12d814103691e4e71f8aeb1cc2398c3c7c3331c8e1e367138e308f17397472f83331c4e16aa3c4c31f0b7a0dac3b447878b1a2ec426241a990ca1f140d447838f722b923c0c8070c6a16523bfcaef07b61acc16a80c2862b0c541814775880e0cf41ce476794da2982226c2150899175644d89d680170a942ea87751a421dc43b3800a8eeb093400547718dc234323b6cef3138a3bd2152ccd30a3233520e9c1d30ba60a923b5ced1134a3b3a3b4cf8504d11d9e0ed81d68aff15fc57644df89be12fa3b2c5151a1d1cee0b3873a8ec7264423940f381e603c42a5476195ea14f41ab475f9c7e391a3aec893116a161a38bc717140914b60ac86ed040e2b940ac84670a591d6e1f483dc8e831bcc44c89d68e7f0acc20383a685cf0564205870f05cd18e631c8ae68e7b2adc2cc473b806e00b239bc5530192152a39ac1770c56227c0a288fe8e671af42e586810e632e3434546ad95ce18d4356472f8c761a82396c6bf0d822c02395c90314ce23fa394cadf0d7618d42a74109971e042238ec71d171a1642393cadf0d7618d42a94725880e2baa391cae5015202b4379862b02361012270c4e1097d1c8647e88ff0ba629fc0c243438c760d0a38fc8550b9e0c122c8cae5100a164238ecae5100a1bcc202430195c229f437a83008e371afc4298690826323e409888f68e33174c2e7802d02ce2b8234ac85910aa08e40ae8ae0822b155408a8592855b0ab41454297852e275c536403b807600b223bcae515ce11dc34a4717825e27f238acaef05b21c4e20383d08c3739cc7458e9d0c351b7636e88fe8e030cd40b746ff8a7e146a358c25b0d611bf63c981768df722542c346f99e2e3c9237bcd35039e34da375c5151a460a6a100ce851d323aba0d4c63b098902d60d480b504011b967188e468dc734d43d18d368dc334d40e18d368dbf3a941e18ea68dab1b5457146d195c60cec38886d08db734d43cf8d368d6f357c6b344219d4a108475340f581f603d42bb410f8b1e043c26243f785b60b540ab41e183c2078c0ab4147848e057411c40e59bda229c6f740e395de031457a814701c62bd457780c515d6101c35b40e38a1e14442a18ae7156a2bac3598407060e0b6c16a845b0db62b941f683f707d22bb4062859d01ca038c357863b15bd1b6e57186590dab1c44543833b0da3032c2c5461b8bf616d42fe8ec70bfe0a7c368424b90061b520a3caf515de031457586b3080e0fb41f4830705b60b5435a83f70c2a143c2888ae70a7a2ad45728ae715da116c325824b0b3a2b8c3888a870b2e131440381770db622744ff81470211092e576824b048e186c570817714ea227447f813f02111b765c488fc8db7227409681088db31bcc50789d48c972b9c402864a8daf045c20244eb84ca13ac29a46d590122c02369ce9d1d651ac60b982348b9b01540af42af855e0a2a2a2c0cf018e1512077c6ed02b103962ce824b048e038c570817b01de03940ab855502da1bdc1e5856902861312071c24b048e2b842e68a750d620374071889708221192368c6031df61b2c367cf090d9b3c64794426b84d605ba365c5bb09420c7c2de826306d60a62364c0cd01c21512363c80702ed1b1640385808d73099457f46b7860e1ad616d82d5075d1ace57783d716ca0cb2358c5cd14ea23e45d988fa8d5f18942a846ad900e163a31cc8070c72163a354c00102b11a9e44f890311f51a8631085508d3f2bbc06283e907ad17064eb811713bd08ee11a8b47047509662e082588d332b9c3828695900a) (q (ReplayFast.packedGroup 6 0x15b41a38378920b394c4828e5492632bd4498850e92b71ff478c442595ea10c457a85430849254e3a6850a929f28344ef494b8b56251e2d484a28fdf28343f74945874a2ca41d349439b12084c6c5494188be0c1a49fcaeb09ce0b6418e493d934a0f6a13fc7a715be3264361827e84df09bc3d3c7a715bd23ae6b48d7d11d50ee62a183b892731f04725493795da266c3168472926b23444698158812b02541ce493394da277a498cb7708d10da61b483a692571eec3de815892532bbc2b688ac84df09bc05a86c31935249e54389b514b9249657783db166e0f62093c60d024d239e47288e70d11248e3a9855c9243280c5dc8a048caf2b9c437865680c30ef44c58060923f09746c98da6923b01940b7489180b2080a27fc20110e50a7627f889084bb0a7412e40e5853a0392251c29d094509de14e82768bd30a742f44211853a084210cc29d0431095614e82548ed71bcc22b40618ed605ba02fc06100be062a48dcf1105023c6430387d908463ca248cc25b0469244628f8523117d243e573886f0e2218d43c3490d874e01241ce490b80aa1c62367c99b0b9e1a222f8ce311c9a24242f68e750be23a242fa8e9d10f23acc30188ab0d9e1f62484ce4d0f25241e334884b108923ce4de88888d6f365c26984f70d6d23c62a1870f15cd23be2f288c88f5734d43d58d3691d736546ae857a91d327f45df89fe900321bc38888008e033c94211419f9ca639540cf87008fef2bb43fb82c091c317942fe463195da25c431848dd886a22dc50348db82ea0f2a46cce530896395246bc70f0ab923560e68b850c5d233e5738aa7119b20242ca429d9b6a1e046d941d7853a075c4658d2a83af075c6a148cb9a6a34dc6918b4d1a410d5673583551cd113ce2798aea919319bc32248c78dea228c462c9d5177e275a461c86f15bd1efe3d987bf15ce2bd429f83470ada0e3a460c9d9176a277245fc1c1037a2bfa2a8c6230aa122b6577833d080e180244acd0f09aa2b8469f8d410dc2348414d43cf879e08e2300caef05921802280c501112304540bb44d989861362445c8650cd2154a441c26104b6163a42ec6691089138e7578eb109c63a442d746fd950e1bf439c879080b7016c56f485983a21a423e8c711150e27f21aac35515dd18c645081088c030f941ed45ff9132198a2fecae310de0cea2f0c35315bd073631486bb0d1d071e0e381cd03bd176e2f085db1b12362c6c08d7516aa35ca0aac56f08a6143a07ec68b01fa1a220a6c15502990e4e008801704520aac203839c870b03840668548854b194421a845b17462a6c4ed821b114e05dc3188384852317f414842a185420a42141c2a10bfd097612e8282849b09346a1429d83ae3512148c7d10c010a063e88f0a83a70e4c7558ec481cb0a7407281d3054a0a02144c28901ca0a4471d47d3851238da3e0c2891c690e4e1c987d2853f3b2414f47af81a6222a279ca8709e62b8a335c66b15bd1e0642c8ae48ceb19d456f473b88ce225238ec01511211abe051885c88670284357433f85be055c219833e877f19a41df4695933622b232cc0a31105193e3c08ae680db02a43d7406b80da01ac1b383a68c4b1c74572449f90961a5214bc295052d12363a6865888ff19a442f86bf0a81072e2b881ca887b2bd43df87b30c9d10b63de86250b6d0b5e16b843c86a7234c3e04097814a025a0f1cf211e4611fc24f40c181821cea03fc1e301a60d4c03f41a983522b9a158c42d069e0ac424648bd8ae6116c23444d58b8e1352171c26110ca0b8a45dc365027a214c34647878f0e2b9a459ca75026122c64518a6d11ed14b62968ae4915f2bd42298510915b18b44518a9b129110f621e82ac91573b1c14f48a9938a14420b8c171114b0154016489582b2081c38587b51111224630682ac911f03541d7488d8b9e23da445c0d502ad2226376855c8f8317943e04887941a22dc50048858e2e05da441c099122622e442e488195ea15c423445579532155a37fc1e50dfd21fe21b843902ad17462e88609086e055a40ecae5103a15522b1cae110421f743a2846685cf034c2b140978142025c3da82e690fb228c331487b88ce11aa43cc5fd0bfd21de19b885b15fd179e13f828707fe1b84690405b80b6179c57148759d5e21ce3e98ec3072521ae3468b850d1d1bf63ca86fc90cf1f143e181588f431b0c56f47699dfe3c1478d86070b760c7c3b4836b0b7a1e84250485b9ca6216c72a485d88ce226c2c343379caa394c19b8aea86730cdc19c8afe90b70ce4575484d95fe13740e081b0907b3954471483991d2389a41acaf50a222db428b47fb95c605cc3fd45738ae62bba418c7531386295a417cae1031a2c640c5482b8b1e2e942ca464d8c6a1932413c7b70c7e1a82410c6f514de275a357c2b90d5d20765d8847085bb0b74575481b80ee05ba40bcae71ae613dc6be8d928f3b2b842e7879c902b1284367c7d10d9d204679484a0826f04dc57144ef95ca215427744d39b32134c6b98d7c901b10d4502434b86962b7a19fc2ab067e184a24fc49f15fd1ffe6c487ad1b151ff63e88f088ff7139c0d647f9909a29ec2ab47f78c5205da1d0c3a316be0e823fac86509891fce5038ba714011fc6425862d0d111fbe4ec8ba113bd1fb645c8586810329b439a407b80f6020457f47eb831214623c1c8ff01ba) (ReplayFast.packedGroup 6 0x1aec07a854e84e7228c4994069812213cc03442719a6a34dc0ea818f0f3101f66b4897c80d301f403484f504e209cc27d47898ffa3d6c3c4497d9ae6205c6be897c93c73a4474589e288df0e9c1d182a708dd27e66d3825c93eb0ffc6b48d7c93e70aac1ce49ef990a2b7c64c86c30b49278e74e85fb0b6a21e44ecc8ab0c061ff43c4cf191e5212843c449d585560a2a20cc84b08311f664da8766893b127425146cd8c061ff436687d892d3172c47c4315862a2bba271ce871d32138c4b48eae93a71c3c4444715914629b438a49d18dce1c0c491460f83d2183a48dca9b0cfd0fb648d815687bb0d441f680c507b926ce18b828a901702cc0ac442d8c7a10b23acc8a314da2a6c4eb4659926a19640ac47158de62782385c5ab0b591bee44b87ec8b171ed43db8158896b22844f0449795ca2a6c24b44b39b12202c6c5406780ce12cc57a84b50cd62bbc1c8840715d5157602d802c860726cc5b583028963172435e859e885322d437d430b8e161572033c06715c20c2c57a84b10b1612d42598aeb15de0d442038429111e0e422c5c99b096612c441a8af500ce2b84572862d15de0d44287854315ce116c40e89d30e221ce427989d115d62bbc1a887150cb61d64461858a93a72b8c2738aea93a3139c57542bd86a20af24e6c4570b3d272e45184728aa31f142a849c995ca2a6c4e3c6f51039019e0338aee8bab34842ea8ae2937f033c34641f78c5a2a6c0fb406780ce2baa4d9c9a506591f3e3a4870b11e518fe57a853d0c2e188e1d7850e80cf12d4259806715ea101c1c845518c7e15422eac4a513650c0e4d2830289bf18b426f45b78ba6266c45188f680cf019c1a88af48b37188c31e85b680cf019c2cd84b115ea272406a85d5075e10a457545d595ca18b454d89c715ce16444618adf018a19ac25884b30a1e26fc5738a9b0c5a13cc4da87110c32120455a87170b2e13140bb84570c761b544bb820714761f3c2ea49c995c6139c57549c7896212cc3f049bf89ce2baa1decea5077a3a9a4d9c3ff0eca179a3c5ce3f15d638cc723878a936326a400449af9142253a3fbc6310fed1d8e31487628f3f226c21747998f321e7c0bb4109913604222cdc1e7096212cc2cd845b1069166e2cd862d15c91cbe5ca854e8b372b94033866b018a2b7c4cd851d936a29b4451868113ae19443e4865289b3032406f859a896f063c0bb44af857e2522200c86b0d1e174c0c2406780ce2bba090c72f02b1019e57a835100ce2baa046c63b0691019e57a8067096a12cc0468407060d02360f684b10f5e10a4575406795ea0d4409084af15d612dc25982370476019c57a84b10a22143c04685210a3a12d426c8aff08020c1a4d6c24304a608f21a1c7b7068512be25884b30a222b9456f862d08b6143c4d68967133612bc25a84f315d612ac57185e112c210a457387af11862ad438881810f0e18ec0ac8897025210ba4d6c4b109662bd41a88af50a7a143a4d5c24304a608e24b4c3b31cf5246e15a84288e033c4478b87008b7b16f41b545f186a21c5220cc62d0cbe21140c2435586aa10642f847a78832246a2f3c9690f4e179a072c3550f4e25a4072476988321da227ec41909f9186e1aa84190c351e6e4b487a70f351f6620c87d88b5b0d542d6449b8f4e25a424d45f386aa17ca1cac355072906863d381a084331e9c4b482188b4b1e9c4b485a489331e9c4b48498894b1e9c252449d8f4e25a424e47d58f4e25a43ea42878f4e25a414340b58f4e02d21ffc96907fd0f264b487a7079117664b485d8801725a40058d591ae10c7e20c831e86d710641b549a186aa39ca4c7c9691aad26064b48d5492830d5473a48459336174c34444df933619da090caeb095e12c4572862d15ea048422f84b3087a212c0fc84b5096e13cc25584df15c61d3442284b109662604577484595ce201440388630e221b540bb8aef080e25043358845045e29242878ab50e2d1cbe205870f13f90486090898f15ce1cbc57549998b9617140bb840b0e2d264e57a851d0a621662397caef096612c425a84af09562b8c3a684f310c60cec57a8351080e10a4572872f0cea0e42397c7b3060e1ebc56f81810bca1cbc0ac498f95ea12c42598aef06a21f824c3caf50b322d4428849718d1219d418346af8cd2115c349430982660c22280c707141e2482090caf5096212bc25a84b315d612ac571874d15de0d4409088b513022b9c43186d515ca212c316843d0a01048609080990d5d14062808a9a8d8f20143634569825615a2090c4b3096212d425789c109562b8c57a812115de0d442038971045e0c1a4c0caf506a21f8212ac96906aa1e9c71f82548f1310642df878892ff0314577497d9b2a357c2bd497b94de1d0c52c45d792d21e9c25283ff0ee20a1a12cc5df04b1169e2bd804b8b4e0972018c04b0062206a20ac4150a69106620c8f6d156a3dba20cc41915cd134e4b48d570bad071e6c184d2838b0c244bb41a3838a071c0d149778d1a2e1c34848fd8cd22b7a36bc11b0dad202e405821715cd038613d80e1177623f24b9caef05ba19d4183840715d525c64b0893115ce25be29e8ab50fa1058e3a8816315c50c262aa83090b25183e095860e92d72bb444e893692d3352c0f38d4c8f732b9c6ba8d810f71259e57a8525068e14424b0caf506a2150c498437995ea)))) (q (q (ReplayFast.packedGroup 6 0xc4624f830481232bbc0488aeb06a214f439f8ae506210d262f1854e8623137c5b88694849f0f4c24a831f0a0a0a141b5826882cf061c3f58a3a81232bd404840e987ee289a048c0e915de02440b384f306a228c450f4239869205da0cec4cf0a420fc4127819c83f710e443f83f702bd059e577857115e9010e5188ae1048e031453688a300861c940fd406995c2091c0b3803700d103a64da8ae10122091c57780c509f203a40f383c50f5216740b1816715c608a45188a4a81d32b84577809109f2091c0628311079e05940b3822915d60314359871301d201fc1fb40698c8e01a411c431195be2b9c5708aef012213e4062831104c221bc0a38ae286232bbc04884f315c213e45738af5062211dc2178aea86232b945778091133613cc57084f915ea18641e0835114622bac1a88ae7048e0314217859d15c61c44071831116ee2ad44404477848e03141e2859d02c61b42217c0c50a190f061a88a3112361a0c1ee8aea8623192c442430988b6149418441538d8e1fa43f38716812302442798153108619bc41f866d0621054e5728091109618b44cd8aef0d1217140a989c508162bd41a885710fc22b9c1a18ade82a702442798aef02a62b7a188c40b0a11054e5728af5133614ac425862d0d12172c5308a8902a607944b0415395ca266c295884b0ca618b434485cb14c22b9c3d98af510ca054c117850d15d5054e1a88ae515ce0d0c2e285cb14f6054c55a84370872192c54087af0689054e288896708b60c22048c153012227044e1848515bd024656f815315de0244544866b15ea1434575409195c22b94544809115ea0d44335854309a61acc5754091953619ac57a834506a208ec048826115ca18b44cd84f315ce147418887b51762121444b8587085e2524575821516e2101c35983a7074a0f7c1bb83e70a62026c1e08ae302ba26ac2d4431195ce2b943168619123629ec55a8477062205da36ac6190cef192c0bb45a989ba2bfa28ec23b04c2172c1828781046e16740b186d486231c5c3ae870f0909054e4da8adf02a62b9c18881e515e90c460a98ae715ca2bbc544831089f315c457a44d38c5a266c23483770ced0d1616e83448623266c399862d15ea25841a88543123611a433b869513220ddc1888aea82a72b945778a8909a62bd427c81e502a6147457a80d514ed1476575850d880e1ad41c8415394da266c399862d0a3a29840a9897710ae143227ccae109e62bbc26984f902ba2b94544899b0e6618b42d4825b047a1e044bb896114c116a657284f315c22bbc54484d309f205742d4862d0686266c3998a7b156a1e64570815d0b5229ec55a8af50c5a0d0c4cd873309e6293c46b80d301aa21fc4b384de91af08dc3c089770d12194c2e28a810e12281421a47998f3224d452e8a6c8f331ed446b870f0dce1c5c32781768b53266c399862d0a3a298413085a889f32b9457a8a8915c621bc27c81e512fa147227ccae315ca18b41a18a8b15c62b94316834313361ccc5278207112e1d742c38aeb0d8e0854203879915ea25841a88a61123613e44a24a8b93a624d4525497d92fa2bac35a8a3901aa0e4250ecab514f513e631a84f88f332b8c437871113361ccc28e8a7b156a243c502843489a72b94316834309ee13cc5778a891aba321413788951302359c6cf850915ea3d6c3cc81e51ae6205c6d3825d09a61f623ccc4f315ca2bbc4cd873315162b842848163151218b43cc896104b629842d4479989e614245728aef151235746cf8af51eb618b41a184f7190a09bc44a89811ace35cc40b8da704ba134c3ec45a9943a08f2269cd0f0fae075c4c78d6b112a26046b381c71b5609dc3e983511d7a134c2ed85e905123cc446882dd126a2bac71f82070302101c7258a35072217b43c9857b0f5e25042d489d50be6128c21b879895171424316834315c61d2449a87d8951315c457a4a8188ae26643ae88f102b129ee57a8351126129de57586b514711436316899b11462a6c34a89df141204f44bb868f10a6172c286891a94e706540cf4a6b8e5a25da28ec99b0e6618b448d8a9b0a3a1862534c4f71ae9298648d81030d29292e536892680872b84021818d9536191c0c6851913ad1aa635487ae8c3f32146878ae115be326436185e68c2b056c30744d78c3e11d20dccaf506a2258430a81eb0371085e57a81e50ae224c2109cd891b161ffc10b821309ad29161408f1887bb101c16483dc947b21fc4b34a3983de07b41d7887f147128ee3c0881c93a71ed44e94a39856a27524dfc9bf0d1101a60c98068946b343c5708ae31a461b8451543c5818a0f12519ce47145928c616e871315d5206e1f188bf0c8d119e2338a22878736ac13b4345868a0e42030c3c300c100ce48680331035185e69f898086b30b3c30b409586b20252516ce5d1341087610e843494570a6c1ff4a2985ba289e57783510e271c4c57740438086010447b42dd85ba2bba511ca5d175e298250fca6d136a1f645d78a5c943b1e044bb4a1b80960d5250cc3ff1ad11e6627a8798942f2b7c64c86c3079128561ff857a94230cf44f1c1df08dd25f62038aea92973a9475386df00c11e667888eff0846278a3c5c50506d516b64a585ac80c3264403042e995c6081c174431195de101c1ed8311128913ee1c987ae866b394c19a8e5489eb1e2c4d040f595be) (q (ReplayFast.packedGroup 6 0x17143f84481890211e428745eb96f214420fbcae50f76212c0fb45e9816a0a6a2d9ce6108fd16061a885808b3705743d1458784c208fa2c1c7b3120d160629e850e86433c1c78b8f2b09420f4c14282690f1612547928f2706423bfc2d9454d9c4e15322a2cd2115c6343c5708a2d0a9a241419a85448af33a7c7594551955e26c22a6c4a7093e38fc2d5454584e212644a3450d8cda15421c8caef080e0e42282c177057e16021a2c34515dd049e5778b530a19004e0f68013024d07760ee8aee89c7270c3dd89d0851317a4144421184220a2226fc5e90bd50c7e10885ea850b0c7c1424263863e098a257c9410be5128e4a08e8a88ff2504744424d849a263a0ebc1d7131d09de6d6827688ef35044c04433956a153457341b983722bd2217ca3d15e903a60748aee82ab055457a43f389462bba021c04315dd0ee623b8aee86870ee457a43178e9623ba188c88b15bd0ba604984328587004438e41a590ae06920cec55f033907ee4dc89d283d71ed43e741e98c420d0a070c4df15d9033e06780e0822f11fc56f40c18f8626e438783f28123138c1004037806e0304048867315bd0246279803715de2bd408b80910af214120dccaef06a21c4c16d81b8812313cc048803703d200dc060867115bd07a6205842f0a1103064da8ae509e600dc25780c10f66079c57785790a8a0c5c4b08ae682f3178c2a0415f8e1e126a060cadf09e600dc57a831115c22bbc2578579022e151418b8aeb0182057c0f589608183045c01b8aef09e6024457a831715c207a4571886915de05e416d8587014a0ba406041e983f607ac0f4887f07ee0b0c2c141fb95de258418b415f963e07ec30a83f702be064c2c1c15713660f422abc27512690c5e50f8a9b126a1bb430743118a8a00dc2578ac5175e2b0c279809115be2b9c558864110ca126c188858f0e1e24d42c38a2304b2299c36a82bf049622dc18b454595ca00dc048842d15bd14165758a29143d12be2798091006e14242178ae5085a2b7a0dcc2d50371128e1a383e90d6510be3a987550b0d045e01b81170cd22b7a174c4f300b62c7c1744117822e26d2151c7c10af6286a08bc037054620ec2798037085e288c53382a3158a2b0c04884af022e128c57244af806e10bc04886fb15ca266c3f885c502b2166c56f44a3933618b43f8852b0b9623b415f8949152a1cb456f449b95ce19043fa442f806e10bc46888d312562b92217c091006e0a8c24d842f15c9045e3818921022e248a083c4a302ee10d410d81071241128e5078703124110be46988d102b22b14561899b109618b43f8852b13a2239c2e588e3057e10bc54a8adf0e5a115c45b8a130b05126e2cd8ade885f266c34488e70b9612ba151c037012213cc21782a315c910be572899b0fe21714217840b085a2b7a217c8310b0e10b456f42a391a60a8c205842d15bd0a8e468850904ce10b456f428b85460a2a207c921140e2acc24340e39eb6038a1e7c7d509450f162b880c50cb209021afce4b1cc10c5e4d3896c84bb21444238364848b21e475989d8834b267c2ab419386be0b0c43f8614831b364c025415395de0d1c1e74147885e23aa071ce9f1d6622ac15089610b5101a64ca87b080870d1c12240418936097201bcae10a0a054c01b8af503962bba01bcaf515c2054c123850502ba2bbc2b880c5078a051c0f68ae5032626d40208bb314da063401b82c30085010657080910a0a054c56f815d048e2bbc2b883c5018a051c0d2840f15ce19041718ab103ce2b9431c819300d2246c53688a30d9215140c6804111e901a60f781ed03ce03142b8806910fe0ebc16180e305ba0c1c145831715d5183e53688a313ad103e1ae8aeb0cb21ad40af415395ea14140a9825b15c205740f2840f0cd608d42b88aee881f14140a981e504b6266c570815d15be2bbc2b8823f07962b943c080d301aa1ccc329891b10fe183c1618aef0a86085a0a9caf502a626d2188cae715621c24490811b0b29054e5778ae10a0a057404884f315ca18b42b88ae71562266c56f86410686054c33586670b0e1c3c3da864f0f0e06ac13089990621054e573862d15be0d0c3208ab113361ccc207826102a61ea42c381790b8a2bac182868f0f02298411f86b51471103e4cd8adf0e662b9c31683430c822ac43c387990e1e1c244d489a7126a161c37d85c5060a1c6c1b58857081d1ea6573870f0f6a1652207c8b7081e281a3cccae715be190455887870aa61c2422b82bf116e25b2397c87f0a211c9656f864115621c9c2a98737086a24845038709116e115a31bc6370b011c3656f84570e5e116232cc57103da1ad416183d08b533c4477f84230d99161e49a86fb02b114864cd8a710a410ffe1ff84da8a43215c2ab451d868e1802282c09109e62bbc57a857106a214144e287e115ca2b8c2698ade8a0b2b8c57a857106a22b7c1a9851d0a8607944b0888108b629b428089af08ae14844ab894d0a0a0d2c38686650cb1148634a8ae48a3b2b7c2698ae4849f1284127450592a2255447444f985ba2492269cae71562190443787110f0d076e0ed8980899f22544c0449f9cbe2682233ca6d0ea61d5449a846688ef0b2438943dd8ae20f72217ca691b250fc65718d230dc20952019c033074d0f66577833d079f0f941ec43c1859e00ea1b5c457090a1a3a048c09115e9) (ReplayFast.packedGroup 6 0x159e2b3897c82d71d0c39c816b12322b8a3eac1e515ca35743ea42c583ce0b122c2ca9b101226245128584951f2b9c21987110f0d2a360f68568946710cc1c545a795ca35745738d7309ee169a2c4cae50c4e16224e8caef05b20e424dbc16309e62eb43f647f18dea29bc09c42cb8fe20b2c570498190e60ecc75745eb95ea17ac234414182860504262496d886614f447449038cd2197a47fc62112ed07d60fa88fe8813102429a479b8a6226022f3c54308dd13860b084e08bab09bc2ea41058f36179c57040fb820a03ec2c648f58b9e213c3494483815e029c0568482912b1e0442582368fb7049444a424d849a34d40eb87d71a1e34345a58d3687f32bb44ce83f88e431eec3ed43c5878a2bba1acc90315c501060208ae481bf037c570422984520d6236ec6dd0e410a1e14388f48e2b0a1c51943cf81520f3a339c0b10ce51ba654d8714814b029437448c9812623223f6c9d115c516064db87ec85970b2c4b643218b022bd2127c321049d147628e8aee8b0721942c146fb92261bea1c5caf50716143a415c82b15cd173616d85cc8aa321c42a8450d922a1432216c9150859004e007801284d709ac7524a3d947a0eda545c01d0032072200fc023003e0722244c73909111e5e571815d0f2d2a26130886504051926541864888031a343c084009123077c4a2418383062b82247c433091d017602e88909503079c219850e94570c740d6807100b21eba2eac5d51455247621a89da85530aa417c4327836a00a448e42f995d60be458f832694f329bc197481781a6205a4d5c45b052e1bb4572497988ae26aa0cbc979134e065a53bc4310cf1044e5708a750b9e044a3e6c7cd0f9225da374cae1082229d4374420587ce0f7c45f4049809a01241024a5b914e0df2135cea70dbe09aa4d5c95912be152246ec0af01562a1c46e413182b224d424285c50262115c34548fb809e06c23eecae110aa1f72374c6e90f3907d65c388fa839f05bc30581cf03e9232646982671191240e20981b5009e26aa014c1b5005206b2375c90314b506be3758b45035d23b64da88ec94e7212c345868d0b96189c21a43b7876e133a538caf506a2085a534cae704961ecc2dc4a6788b6261a530c59f0d221a2c0e889a506f9293e536846a947b185c28a84ce945734845718ae11a1a14545154a3b8866143a3f6c8990fd928e657780c507e5051e0a38ae4946723d44fc4a1b8a321bd40c54a1395ce21943c3470195c6058427389d0849f3c447838f170e023cac127490397862962480caf50a7a1834289420f9206240410749c78f02091c344430b8f6a0c2a4d0cae302ba26821dbc5c715c6348c69583b68d6f359c3dc8d830d6d0da65728855138d0d8e1b1836893df0b741cc403f8cd60c1a01ec03d007e0c1a4ecc40713a70acc48648f584de171c69586171ad20f240a38ae48f33266c3cc46f795be1cb418846af8b9623d21e7c0ab0b961aba020c499008107566ba83ce839334d469b81d515c2145457186f70391267e4cf8aee93a306fc027841283c31ebc0f08918939b0d1c57a47f18fe20b6457749038496240c10747f18fe22bd24d9c99b0b9e1a1a3f8c9b315be19a432f8ae48dd7098437547ef91421fba1a7c34f0fe1270e53789b50de126e61ca85f493672bbc2b68a26935704d40b749a1917e06d24cfc0c306591bc63788a0f08e92666136897c8d73094c35c487d933621f2463ca9b118d263e44d8820865f10d44ee89af065d242642789cc918f29f4463485d909e21723bdc1730aea12fa0e4c1c902dd091671889091c9a11fc2f68e9d095e17ec12246eb82861dec0d643b78dd61dc430b40df8b92167c06f83b6930314e457f421d9412282c10e497d8a72105238eca9b0e3925b626584aa8dd7135430b86eb08ed25562e78a75126a23da34ccd5d1ace1a6457249518ae62bd23edca9b0dda18b442587da8d931b2457249419b2609da079c35d01e50d661ac8156926f281c5d48a0282bf2b9c558815e912b2ac44da8adf10ca1c944ac812113fa281c05d88949247392c2f683951c620d5472386df033e186a477c829104a295a339c0a90de619ca337c5cb0d7a1a2a2f9c66f0be516e62dc8ae691db283c38a48e38b961a2a470cbbd126d235e73084ae912b1c24506870c911f27bc445c94709ee2b922d2cae50b4a13dc4a348858f0218b42aa486391c22b8a41fc8a311ed20c61178126902f08bc06a81548feb2b8c57387110da2044626281110b2d1fc616a89d48c4b116c312411181f204423f5caef0b020e4422087ae8fd315c429e8a7b111e049a3f3c6c70fcb262c4b547d59ace205a282caeb1c7e0ccc51944838c521412142c935090504465028717022205da134c28504d11f3e0f3850e822b0454572465995ce218c3d986588f871e6421a404b8cd61e044bb4041809629a4020429f9d5e0a7a3d4c45712ed1e8e53c8a0913bd1d2e3e98e4a8e0b29cc46c41158c5a212c08a465995ce1c14402865887db114c1f6433b95c6218c3a585e50675187621a861d14090c5e18b8ade8f3318a44ba894884f7172c13d868e8e3b056430e86ed13ad1c0e22d88348d9318b4425881c8d33136c0a346738f661b1c3f2467188b6144214cc7110e2d098e1318298812b150c04a465986f62e5c34c4615902e27e226ccadf15c613641a445f39336))) (q (q (ReplayFast.packedGroup 6 0x2b8c17289b5140d1d4e4da88868e43212c2c4471b927a1cca37bc59f016602da354cadf08ae1c34059859e8d431ecc572410f95ce2194320810e8c4b1894288428d851a2b7a342c7090cf7283c4da8a00851b0a34573864115621c245098ae48ab72b842e7855a8c872bd429f838a881f29b44da840f0c4224d2146caef15ea00ac119822f05790a2e146828a8c67016c0a1877d0ff500ae0158ae48b072b7c43287248b0301640d6445d8c5211722a7c82510521422221c2dd143d00a62798a87005110b629d84f10a69103e4bb88e70d7a1aec48e43cd82861b8a1afcaeb1c7e067c1af437d95be1b044d3855285cb016c2798785035900ae17289c5005620dc41d837d1256107a1e3c9df1746276a1bec2e5005620dc41d89c5078e0df41158aeb150e08c4279805b035a016457780d307ee101c51543c794ae02ec1bec09911910c4e718858285cb2bd422384450f5e2bba10dc6f50edd083656f88b712f106066ae8040821b1d4c0fd404995c61b8c024860a80572bbc06a80d30056114c57a402b805629b205bc68515bd01be4af89590aa500ae33a822f008e00ac57780c515be01bc1df80d301aa2bd430680b7109627144bb86210c4e043452c8509126a138c44486ed13d2086c4ed817711ca19ba086cadf046208ac33a882d04ce119c00084f30f5e0b9402c8b95035a016c2a040b78d761af448d8a6d020e1af435d80b7152e19fa05bc6bd0d7610d44e2810d0d7a1aec21a8aed15de271445b867f08b62a4c57a872d068e2a0c05b8880821b115c37989dd13b62a4c3968a8314462484086819911bd041e555886d150a26c205bc433140d01be5778adf01a603544e28047045e2b0c5628af50c1a29b41898a3f00de1aec35e813d07fa2bb41a380b7116e281c21988bd0cfd02de09e892108ae1bcc08689dd13b62a4c396819911bd01be536831315de2b14561883315be031442589c5008e19d4037842d0a56167c4ca80b7079a0474390815880df29b41898a3f15de034c06a8af50c1a20cc4208adf018a00ac42589c5008e08cc33a8aed068e01bc4d286530eda1a2c31085cb020e0a12037c3db041a0d7403785530f5e18f40c08934841b2bbc576834701a603543068adf018a00ac42589c5046608bc115867507b60d7433d85530e4a150404d863d15ce02ec1e38203041a141c1be8a6103a2031c21a81f9081e22dc3d643fd953626bc3b58474879b2a6c4d7862d15be277c2e083650e1a031c21a881308b90f1e0a1805911e61aa2189c84100562714511892709e62a0c5758ae315de2bd45628ac310662b7c062884b008e08cc118822b0cea21744bb81d10c4218b457682e5068e2e54256854100b628ac0d681b1078e103402c87af000201bc319891106f90b96118822b0cea154c2a7835d03bf016c515402b938a011c118822b0cea0b7403984b9005629fc51184f315de1ebc56f805903be20cc5618ac5150e2a0c22141df95be12e44e282dd144613cc1df8a59035a20b402d81df12ba259418d41df85ba1604133863d0d4100ae03982dd008e08c41158675044612e457780c50f5e0f3456f8059005621044198ac3158a287c52584f31506110a015c05900a6060425c89c505ba25ec0c58ae115be0efc57181bb030a00ac20c8aed03be0b743aa8a6d14b1077e57a8adf05ba212c5368a1f0c92174c1728aeb0dd613cc542882d035a016c18981df15be18f4310854b0a9e0c1438d89a70d761af44d1884483bf05642c083fd13461bdc4ae86430a86077a221c1ad00b6110c5ca854f10bb1aec42e444395be1504221885d8d7a1cb4549867e908b2c0454986508b0714147424047808e2bd421b84390f5e2bba1c4cae511d6160c6ba4387950e1402154caeb080e3a9436f82a900e20e1c1c4879d80ba1eba3c1c40714210aa657582c905510c9e193820a8d5b1d0c42e402580e600940ab46378c4e25da319cae10c660fd653e86f50f39009e57181bf0c8e009c1fa42e18a4a0b82151c2770545011e0238aed046608bc57a8525106915a62928af48ab32b8c0df88fa869f2b9c2c18ae4852b0a541a744e5880e0772023c04715bd125e2e78558851f0a3c145445d8d7625d431b40478466011c577822f12c1011e5778233045e011c2198a7a808f07dc573886512fe125c1198aef15ca1ecc425862d09ca1ab4118822f0cea088c22e812b0ad2050c0d4804688bb2b9c432897f04662bbc572884b0c5a08bc33a82230f5e000448185f3108a056431d883514f6116c547881d15c6146422e8182808f18b4425899b120617cc4a18935008e056453f88970f06259c41a845b08e5145e21985169013101c57546f795ce19043d988650b7229a440489a70ded125e117823315c2213c54c8aef092e2b943d9896115cd2a663168ae49503101c1ed4943908a1b3c0c246078b8a22c22ebc62d0ed912ce6918ae3190a1b0c2eb432b9a6e34d46c48d8b09662064195424f8c0e093a1d4c4b3128509165768e7d076609120efc34103be0ea24eac87f02ae0ad4149c29313a90b8629e82e0871f14f41c740f98b2e03e4262458d86f62a042c64a91886624c206bc0c501ae197a4e0c40715d526ce32f88550c5a2e644d9430195c2173c180494389ee1ffc5738003128605ba4c4c9b510411bee4e086fa8dc72b8c0da8b1f036d12de37184b70391) (ReplayFast.packedGroup 6 0x21941e487df10122bac06384430dc6053c5768185040626941028528840713e41c088ef10b105e606280e7010627140698af501aa18345038a0f141a115c47481430cea08ac117802b02022b8c229835104622204189805b036e06b4122809b0d46080c40483c907462bac06384f1029e05e457642458cea283c5068457138a154c41688330a1106160d183e707b505e629181a2829f115c2cf854e82032a1c3e887f311d22b9c5078a0d0a86115c243834a81cf2bd404189c500563a440238233046208bc115867504462bbc06a80d3018a183422980e713822a1c434806d079232141378c990d86171c0d08a3d03ae35b43dc8d751d7a002c2ed8f311e222bd41a884331102116c7ad84231dfe0bd426f810102f2053c4a941799336254c4148ac310d2116c317817904e504065768e7d07662b944258101150e01b41e48ae7090e0d2c1e941019406283421a87ff07aa040413384710dea187a073caef018a321413785c703ae002c64c86c3034228f46b685db01aa2bd404180d308a61834788822f00560d44219888108b627147488047046608c433a8223096635a40e380e7105a207c419886510da217c1c48d7504ee0a2412282f5030a14244f28272830b321413785c703ae35b46b481c71d7a3cc47ad84231dfe2bb473e83b315ca099c6c48d8b08da2064536867f0a060c62073caef01ce101c57540e7844608c411980470056020c4e28aef018a2bd41a880d501a6114c11784331102116c33a8e910c1a3c4475e80e703090f4e35d867e87931c9c1a6c435126d0c66365866e85eb06147134245880e2baa0c2ca6d15d60b24456892503ba2bb417982f504e6183c4d78a0f0a32115c293818481cf321413785c703ae326436181a1147a35b42598d69038e348c571800b0bb63cc457a83510866220422d8f5b08463bfc71384df01ce20a45618ac5048a173c1c789e5027a110c0ee834c848b2b8468786e10792051c13b87c1048a279409e844312ee07741ea8392848b09cc5768e7d07660f4c1aa40e794da389c79882450e8625ec2e7830f0d5a107c16e88d313ca07744ee80e706310916642826f0b8e075c36181a1147a35b42598d69038e002c2ed84df1a462b8c7ad8ae11a1e1b841e4814704ee1f0412243d39aba01021c9c66f08690e3e53689dd0dea2b92122ca6d0d8632142118eff15ca3574020824504e626bc4cd88ed08ae29ca187ca6f061d0d3e015822f0cea0c4c2a48059013613ea0efcaeb046208ac33a80d3080e0fdc0ef87de86272b7c2a0854901362a22188c3930f39020e0418ae3150e08cc1178af5051a0d4457742a3871e2bd2146caf50fc2143c573871112d9099e6ae86990545020e0418aee843b2bd429e838a82f32b7c21a821d02f103fe57a87e116da0e2a041c233045e099c0238aeb0106389c06280ff0c3e2b7c0158e91046608bc33a88650e4e05147ad8321106a1f842878f1108b638fc2198685190a09bc2e381d719322b7c36181a1147a35b46b481c70016176c26f88d90bde01f413b87c11c9639842578423028a3bfc57285a70ede38c475e84971c8e083430d426782122b9a12cc9b5086a05dc44f8932841b0b6479841a98866050c0ff81a8828b0d4457a408381060d4457a408395d605141178233059203fc203823104460f6c1f583e10e062b8457a88350fc2143c0418ae70a7222fc41785190d9105165758233080e2bb419e8600824304d40dd86e281ff2b7c0628047046608bc33a89b514de173c0a2833d109e1d0c4da88350fc2116c5728ae7012e208437a81210b12226420780ff02b105165768703028907de19e87e1069d05163f786f112110486572862106d1042615e8af481ff096433f406380c601940c5406f9c7e1f4c72585ed0f260e5423f8e9d0bf621e43018eb311561ff478c8f2909420f4c131878b092a3c9478b8f0510e63abc1898e98805701bc0158233045e2bbc57382bd15e902ee4258636817305140fa406f95de03fc576828d005608cc1178675018a2b7c286864100de0484106845706221c0c05c80bb03ee2bb205dc159129a042205ccadf0c82115c18889a910ca0df405c85df0d5202ec0bb8829108e2144241880f16022a0c53289b514c50836381863082432b7c432870d0e0618c2037c6a115be08bc119802b01fe2bb448b850f1476126c023867112262194062850d051a08c4115867504ce2bac0378233005608bc190406f824226d456f88dd0fa2115c037412195c6083402d87fb136a244c56f88650a1a0b942c187db12b21a7447786f7024108364da89130e1a08343a989af141a1c3c5038159145e191224dc14303fe126a32bc159113207d207fc22f046600ac07f832115dd125e56f8177080e1c6a12ec49715c103fe4da822f046600ac02380ff015602bc39240ff8d421dac5778adf0cae2b8c1178233005628cc24d814310ca19042c7815f018a09741468231045619d422b870d15d60c4431982e50eaa256445c87ad017602cc2ef88ef02ee03fc34847ad82b2209c572472595de2bd41a38ae50a22116c33f425d8ed608bc119802b14661a84146822b0cea283456f88650c82126c32b89e915c62bbc0628aeb08ae1c341be8725080e18cc4d4844304ba16240bb80c70d1626944e683da8edf02bc055867e8ed708bc119802b15ea150c1c547558e22)) (q (ReplayFast.packedGroup 6 0x29b451383db026a10240da8aec802b1ebc577401180562bd45738543046608ac104802906ba08c4117822300ba00540088017055601d40398191056a243423480850e860be45708077024205bc3058049006200bc0c381f304fa021c03d405d9a46093457a8c99016a0edc6b687b90016176c0378e2709be00ac57385431aea3d6c1ea80471dfe00a41ae8e91046208ac119874315c228d409088eb04ee1f041d1832900b2111c02e86e31e62023c30581bf06be0ef425785f5055239ec23f8e9d1d660a0c2d48ebd11550ca63d78aee8553150c154406f86521d0c0378aee86531d0c570420989e225f20c0cc850d860602022cae7011e011410442a98682278a037cd23049a076c6b687b91a1e08c41158ae702421b846ba80c5190a187c56f8c990d8623ac13b8181046608bc0158af515ce150c1a8846908b6034c06a84531e622b7c06289c5008e0f542118f111dfe00a41ae8e910462088c1158ebd115a0bd473d80c5190a09bc2e381d700162b7c3618c99034228f46b685db0f72137c154806e864f04845714191855601d44a24135929e227a019cae7121a2b8c193835900b2064409a8033004a0ca2204c99b114618bc33785c102ed0f561ea8408856f005c0088af5087e0ada204c22f04662bd41f2844106422bba1f2c7af15dd0f561ea843f15e90f565778233045e0c821e9c5f115dd0f261f4899e874717b471f8e4a8727026c1c4c6c70b710e0631d840a856b055c15a89f2853709bc14d434f909618b454d8672822f045c576431d913e28341e343199b3e1f544fc43139a56185a188caf5068e220215ec56d05790a960f2859a84bf15944cc425184a2097c57f424594022f0c4ff41df8b9e22ca0c2cd811b2d045e57a853d0682144a036caf506822402026caf506821d82022c045009a0e8a014c06d00522bd433a811715be21a435d87270696026c3268aeb02022bba08bc06d005208cc117867515de042456f8ae710d21c9a036c029046608bc33a8adf10d201b408b80290cea2b7c434806d03be1d3457a8047045e27141228aef01aa034c3068a87086a0a942198543030a2812152caf515de0d44414883b14da22f43918258848b27142854117822e10d4577821595ea04241a88ae70a1e1c44219820283bf2bd40ef8445088e1ebc57741df95ea00a4119822f0cea077c577810906a22b7c573850f10d21c44393843300da10d4101c9b5150e2812049c09315ca212c49586210de615520efc22f0466045a0c2c71115cd053e16c844280fb1eac25b4037867a2242014caf515c600a410a8047046608bc33a803700fa2bbc06a80d3102e114c4578adf0a86116c57388650e4e2bac203893f136a016c3ef86bd0e4a10d41398aec825f18b4349407d95ea0d44577403795ea00dc1a88aee806f011c798814f1e223d6c2118d23049a002c014821500563a4477f8233045e04bc2798185076600dc73e807d030a08cc4568aea80fb389c50f8aeb05ba28c46428aef1d7a09bc2038adf19320edc1ed84b31ada35a42ed81c709be06d403e82770f82169c1aa41b595ea150c1b18342806f06140978047029e00a4119867515de031456f84f3136a068c50f854f15d624ec49682dd080e1b3c01b837307b506160238029046619d45768adf03462a6c572412f846608bc0c2812f15dd061641a845b030a2bb40148047046619d456f81a3936a09cc4f381791462287a0c2c2330fc22b9c117883508b62b9421e862515ce011c572884b0b12043433a8adf10ca0614575823311590616536867f0ede1cdc22c863b0bbe033449a8656825f00ac0978aed076639f4798814f1e223d6c02384231a4609340058e911dfe08cc11780c5190a2b7c64c826f09660edc6b48d6d038e176c0c280d3025e2bb457a8ae3005208540158233046208ac28385230812068c2038aea83470e9c1b181a3036a01640128924830b0d0c03e827705122bac75e88ad1c4e1f042d38354825f2bd4119822f025e00a433a818513ce2bbc0628adf02f1061622d8047136a09ca097c4690a862bbc5738047136a04bc1398a9b15c904be56f8865005208c41158675025e283c22b845903be016c2c04179936a266c2a7862f0725053e57a8233045e045c220843f0f5e2bba08bc32115dd042e02d82dd0566101c276831c820300ac115831080c710cc36a405f80c6017c10540e788ae02ea041c2d909c900a656f8aef01ce2bd404189c5046208bc115867501aa034c3068101029e13cc57584070052045c085814300b219ec01284571456016c1a7410b822e08bc57a83510052220422d814f15d619d411580470106271407380d301aa18340808ae304620b941a786bd0d76115c21a867b0216230208bc22f008e2bd405780b106a200a4440845b01560962014c14f09e608ac57a8aeb0ace2a1433a822f008e020c4e280e701a60354306810106a208c4298854315ce1a14432872702f22834500814311e21d5401481170fbe152c360863b030a2b942c28244830b06d40558ae315da080c4d283e5040a0614570420395ca080a122c7b107f9080e53682a4830b227c4aa417990ca13cc5718231045619d422b845903be0164172414f8cea08ac1178083138a2bd407380d301aa1834062810115c6114c1a882330462281c4748a0f141a050c22b81790a0e14c429c854315ce) (ReplayFast.packedGroup 6 0x33c34340fd8b9e03f2090cae70f66219430c41018dc22b8a07dc2b90f3103e62db818881bf2bd41a888808183127c71f85aa812b09b4104408b89d214d2043c747120d021617682ef030501ee03280c70a9101de45382ae80eb28240cc407391320562038ceff1e0a1da44a884fc80df0b442b684be80cb1cc4347405f8d7e214c2eb405d86c2144202cc99b03bd014e16e8a4e80932bac2038226808b2b8c6908515062500ce35b83c280632b8c0ae8120805f29b444c8402802f2694359401588d22dec17b400f95de003c1178233021200541ea8a870e9a00bc56f8869001e08bc014823315ce1c442fe833b028a1b4441a8215002e1a94146845b13da10d457684c50c5203ec433889b025215f2017c00f002e2bb4014822f008e00541ea8a8704662bd41a8828d0a1e10cc0848ae70e2208545068a0f106a116c4da8adf10d2031433a8a6d1336228c0d1840909ce0b641658823089a03e4088844b0d5d005e0078233045e2bd41a8850f08660f5400a8215141a2b7c507845702122b9c3888a090e9a21a406280290cea07dc572883b02a22b0c2cb824b029229ca00ac00f008e0f542118f111dfe00ac748822f046619d4691824d00162bbc75e80c5190a2b7c64c89b504de12cc1db8d691ada071c2ed8015076622b419e8e2714da137c7ad883501fe1a6422d8ae50b4e2b9c13b8135109610f43e984090b121c8c73e8497041a0d5200ac22f0466011c0078aed0e062bbc0628adf136a19d453689af0812212c572401188b620d2007c01114da003c5718a8715de2bd406a80d308a627145118032802300a41ae823315ea2bbc1a88047001e2b8c54380d501a6114c22183db134a2b7c06289c5045e2b9c2a1846908b6005418781511586004200ac00f15c62a1c5778adf10d21d3433a8af515ce150c080809b09b208cc117835108d2116c014835d008e0354069845308860f6c4d286c3018a27141188223045600540ca805f14fe297c09a882902ee194c57240159a1e003c690824d15de0314642826f0b8e32640d08a3d1ada17546b481c71aea23ac13b804715be00a41ae89c504662bd4015835101aa034c229822f15ce150c234845b15c62a1c33a800b0bb60a242218953105229b400a8135151610241548aec802b3cc4119822f00562bd42a1846908b63d6c4e2804707aa108c7888eff00520d747488231044619d42a78a6d1c7e2bbc75e8a2705ea04d40c084090f8239f4491400f95ea003c22284470f5e2bba007c00f138a011c014835d046619d45368015002e2bbc062814505922b7c49e8ae5063a212c1a78653092d005e00a8233115a2bb200acf31002a343c3eb81d700162b84370800f1eb62bd402383d508463c4477f802b1d2208cc713803114523af46428adf0c3e1b0c13784cf1ada35a42ed81c709be005c572802906ba08cc01882dd15ea28a40ee8adf008e29b44e28675005e14ac0bc83fc802f2bb473e83b30066348c50b814704ee1f0400b8354806708cc16e8af515be28a40238aef028a29b44e28675150e153c572858904ea0c7420786f3092d00c657289c514da288c01780c515dd00be1ea8adf002a343c3eb81d700162a1c0ed8d6d0bb6348c5708e270dc2003c7888c8504de28d46b481c709be00c44cd84f71c4e00ba018c0151a1e1f5c0eb83d5150e076c6b68c8504de28d46b481c7001e13dc6918ae10dc2011c00585db09be212c56f8f110cea19bc329891b005f1b0c0158aed076639f46428f311eb6011c2118eff1d2208cc50b8d9304ee1f0400b8ebd06a9005e64c8c851aba010200ac00f138a011c014835d046208ac1198675018229f400a8af5088a111c3d78aee802b1d0c57780c501a6051456f884f0b9e219400a86ad02a22b0c57286f50fba086c20781c3124e168c371885d00b2149c1fb893c802b20ec3e2893512f5003e57a89c5008e00a41ae822f04662b9c2a18adf001e2bbc06280d301aa0d442298469150e116c22183db134a005418781511586004200acaf5193202d42e381d715be2bbc06286c3190a068451e8d6d0f720f54118804701a60354229802906ba2714119802b06a2088c1178ae70a8611a422d82f50016176c26f800f150e110c1ed8f311d7a35d47ad84231e223bfc74886750c3e153c536813508122bb473e83b3036a2b9413382a7075100461c7813d0a4d003e57a802b00520d745738015012a003c570801115be150c4e28047046208bc11582330cea2bbc0628351102e11a44a28a6f109e116c00b8ae1036a2694576862f01be0cba00bc3db05ba110c16484f310fa00cc1d68aec802b003c570801115ea00ac573854300520d74118822f045601c41538aef06a21ebc0228a6f00b2082c3718065039e1bd4572400f95ea003c1a88aee801f08c41158ae702422bd4015854300520d741178045002a05bc2f382a700ee003c03982f8801f2bd400b802b15ea2b9c2a1802906ba08ac11780450462048400a816f046611a42f38085076a0aa45768209001e08cc1158af5041200a41ae823109e62bbc3d7844300b20f6c371808b117d003e1f2800f00b2014c4d0808715ca00a41ae8231044608ac33a83c50831005e22383e4802b2b9c118822b0ab21c040df804f09e606dc02c8015046608bc0158af515ce150c234845b15be2714023802906ba19d415580730a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x17441fb81dd0eb61c644b8403585d629b41d681cb063a0ff2002c0050cd22b7a002caeb15de101c57683410052212c02d800f068a00d41758a6d136a287c0ae828709e6147425e8017019a044c57382e700b62bac0ae811315ce04341a0800f0d660f7c2038199002e0e4441884bd0a3a28743258adf024204c436a8435000a22d41228143045606b40d983f704a618440e0860b0f3602241d042e7863a02cc36385b90d2e2b7a089c543071e104a021cd5d142900d65768113109600a40078345080e2bb41a0805b0a4a010c0ae84bd10620e443598017033211fc4548a9105b60eec57380e70c7205dc45b87d1006a0f7c1a08a9102ba1d744b28a7b0f0e14e42988143040a06cc37184dd0d7100d653d842f07360b9c56f803502be202a0dac90b0609031e4d283e908fe031a073cae71562192a003c9b514da0c7425f84571096039c05987cd12ee19444d1899711821f1c0658006822706d44e28287022619a456f411394da0c741a380291096016c0158a390d66005c23f811305d6212c0ae8a6d068e079412d8241018e090c1d6853b0a66112a089cae71562044a143c7790f0a09d414241b5868e00a40da866915bd06d64da8a6d063a212c0158a39002e11fc0638a67091e044e31c8676818f0c740e286270ca102be05780e6808700a44258ae10142044c53a8743126a031c57a84c515ea14941a38987086e10e4575804305922b7c3348a390369010e1a388fd050e010c0da44c595ce2ac431c817715d624d41a380430056005c0ef41b5805606d2066c0cd12d112fe05480ad0ca109060f28240896f19a456f44b58592003c1c84007800e0d92245c6c7091512ce28f8876895f26d453c4043859215c4007804289570ebc50e424184b600ac120427784ee13dc4a044a588660eb213bca1904ed128e16c856d14ed127e16c84aa892b0d1c24a449b9cfa16ca24ac5250dfd122e2458176890f228c38e445d88b61942061c3c708b6296a05dc0c307e502ce4da8a6d063a212c23f868b0176117453980b302ee0f1c2718072836b005c0da42779aea35f4243827688e31d2c23844659c62125219ec7a10551031e06580c708c9054e2d984950e9638c471e81531c4d00a60148aef0ae22bd2014c82d14da2b7c57589b509361aac5768aef080e0cf457a802913a10cf64198a59005227ba172caef080e0cf41f48a3105ca1dfa09ec8e702790b9609d82e5143d0bae57086f505d50a5621b82948937212c3168adf173a1a6c432899b12ee23d457a8ae115ce072c57744999586148224bc53d0856166224ac2e1079104be4cd812e890f357450a425d84ba2b82241c53d0562052212ec6f504b9032606480c7025d11fe06488e2876f2bd429e843b0b3104f609e83c681eb04cc07a8176840334845718201094a0eda23bc20107cb34845718c99190a1b0c25283e488e316cc3c7830e88db14142a6445d909623fa226c5310a3e144a225c3df07ce081457f84dd0361110e0c28d5f0d6d04be425812e874b1c84572439f873e2db41d2441995de15b44e8411788b62a6c08b4325864a2694446403583a200d444a8304846b09844328234849f0a0478c824e8807116c2f543fd8b26155432e8976835f163c41581af0b290f9656f8c990b420eda037c4cb00dd0246748809087b314f44e9419f833e2baa17bc3c505ed011613780451a1d0f561d18aee8403348410043c9861e0f1671f8e46877b0b64273877a87772bd42a18a70876f28643b282a8876b15bc21884be84bb2b8453e825c84df09bc30b847711960a6a165cd5d15ca247c16584f71aea28521d6c45b08d10ce60bb843509690a9e19c81f4806f2b7c64c86c309490076203801d054e00da1d1c40705920f62157ca150ee20aba1c7c1bf03761e0a1afc60b076a0eec45f4359857a1ee21aac85506010d3e572862d15360da219dcd7d128102d605a861708ee232c2f44201840234ac23b80451a1e17a2197c32f15d904061548a191a1e14540808d0c865f228c54d88e101c100ce2ec80328417002c15e85db030a082a194c00b057a176c3dc820a83ab07545724215864208520d0c20103410c3e731847e85f3398c25142f79cc612ba10cc219093d0bd63e983a285c31f4c72642d18f820e8a166c7c11c9909de6ca8276859736544fc42c79b0236620ebc1d71ad50af60eb8d6c8017075c0054105820a136a157c1050af50aa60828d6884df09bc26a429384de171a05ac0b509a9084653e8210851b0adc3f58af4810f1eec043428787922bba013c02715c109f616689d480830a1c020418395de1fa457a40a383062bb2029c2d900a5024e051809284cf0af457a425f89e2097a126c2c7052508ce1a082e084632a5c3fc422b88722a32113c543151d005600a8af4820f2b1408340a591a21bea04cc0991191028605080a4844724d443d42118dea10d44518a9b13c1083657582c9009100ce2ed803284170f0c108403380660842100c0b50b8d07de21d84e0830b2b9c6b984f7030907ce403845c836f056c09d81b683b726943b641d5910a08da0e7ca850b0a1cb20d1c499034506d657080fd0226077c0bb41af95c609840a181ae82a72bbc16481528347222c0ea419995de157c1f383d6832b271408441918a8e14d20c1ca9b1395060623989a507b505e674882008293188c57a41478b96) (q (ReplayFast.packedGroup 6 0xd441cb83d681b3068430b40cd950e1d3452f40c9936a29945418a22818f2bd4577857115de03140018af5065e0fcc57540c38a9a3a12060c5ad1d0d02fe0d981b1028609843c340bb95ce2aa446640b38186277202dcae71ae613dc19d400980122bd2001c00300b62bac577800f05b2101c0a283068103003c4e8405b800615d45774007953626bc21a84d680072bac007800315ea001c577840706a215c41ee869f07a2005c57682dd118e0eec56f868300b5001e575800f00061d0c4248af515de101c1a88571096a001c183801701320b740ef8a750b9e1bac47c88f71086195407e868902ee18842718159113100d621989308007000c575800f01662bb457a8a8715de101c2b889ef143d000e01a8aeb04b62b84018800f15be2bd40f280b315da0d042a18aef0746101c53881cb0ae21e0c1d689b5002e000c05789ef14da12fc04040af8cd202b405740b395ea2bbc1a88adf006a150c57081e514e2072c2b88195075a29b44258669063a1022048ce910165013657783eb0abe0f6a021c9bb083d00d656f8aeb15ea003c02189b5009a2bbc418840706a215c425a84bd002e0c1c57682dd14da1a0c01a404d808626d4575800f15be2bd4425866915de20c41a88571002e19bc536803480872b840ae8aeb001e2bd45778831080e0d442b88a7b07ae14c429c8043048e06741f188bf01d6191a021cadf02422b9c43287b315ea2bbc2b88aeb1062287432588d914f614f425a8e27001e0d4400b84071d7a343c3eb800b09ee35cc2ee8f311d223214425866904de19bc15e86d5030a137c05d8d7d12820b440218ae715d62bd45778571096a1ecc56f886510622874334800f06a2005c425866f0daa101c18382dd0a5622743958499039e287a021caed1cfa0ecc2928395115217d40488d23008606340a98e9d1d6622ac1508aed076639f47488e3108ca3a7475988ab009a1d7c51640bb9a1e32141378d5d1acd010e6878c8505362b843708042816716d40478e9c814f3a442fc85f51d3a0ecc73d846481232a1c14c408f878a0be2044c565041102166b98ae709ea16943d04083811e0ec41d0407d8fda13cc2844027804e05ba03ac5e705a60d7a010c0230042067a00dc0a70152236200cc0190036067a038ce270a9a129c17c4063812221ca02dc9b502420842026cf5b15da05e443982810f4e0134038405991563d6c36640399506299403a403595ce04843d98865006900b651680c1120a0cd403e85a4805727141c540298c420a12003c05915de001c002884b0a7a0d44041899b019200ac3d98029005a08b411080390b12246a015c84b15ce079456f899b0056246c17581cb0c5d00e64cd853d0c5a10ac198849708b6155414e8519113a25ac09f86dc805b0c8453d82a30bd6271422d8a1f13d609ca015c53d14f500a65778351000a14f4003862d1096016c009802b045a07bc110822f059e0c0c01489010c1a08a422d8483114e15544c48519010a0c52015c00515de0d4402d8481041900a616783c1005a2b842e980390cb5001e5778aed0682001429e80290056079c3df87cf046617ac15b844108b62b7c3348083143e2bac54280bb000d00ae015866915bd00ae0318aed00560d04002853d136a2bbc014805b002629b40418089087611e423d8a1f15d601244fb89fb0eea13341fb4089800a212c1908117045e031c40483d68107042c575406395da0014119883115d5004e0288012805700ac3348ade8057018c0148ae70f662ac431c80e715da2bbc1a3884b00562bac1f98017010611fc0bb89b514da0c72041c525000a0d1c24b406381062bb45778347000a14fc031835703ce17ac22d82c5088210fc3df87bd0f7600a449a8a1f15d62a1405d800715bd018e031866915bd020e3348ade80c700141a3884b03ca26d40158063080629b406386b315d5018e2158494800b001402cc66915bd00260c98930800b001457a857115dd00160318ae7000a2b7c57a8aeb0f6600a4007834515de0d44090899b0192246c24c8831096a1acc53d8a1d0a7214c436a889d00b21cac570815d001204bc29585d3033a091c40d40098d821a5c34e8a69158a2a14004406395ea018c2b88aee80c72bd40028aeb01062bbc03181cb15c1020e002899b0192212c56f862f12362bd4577854303ca29ea031c65f0372231a002c00515e9015e02d81430efa06ca00ac3ff0595001625b8057000a15b45774005800a2bb41a0843d138a2bac02b800d03ce1ecc57384250a86005422d8a6d063a12fc56f845707a602ca02bc0570ae22bba02bc0050f761ef449a87b315ce150c0f38aeb15da0d04014805b068624c44da845b0a3e148c1758a6d143e0a1c2798a8515be001c02b84130c2207040de8aef07720fcc172840704be0fa406d80d904ae0e0c21388a7054d015e0ad8aef07e602fc07440358ca20c7403183ac800b2bac002800f083100360418aee800b00142b88aee800b2bac57683410052212c02d800502f61884336800f15de00d45738017001a29b44da831d15be18ec1e78388801b0d04425866d001e005c0bd8621006a2b9c2038345052a05b456f863b079e16e4363808915c20034115805703521822044c51d03bd0036203817b02ae00341fb85cd114a18842e982fb0d1100d6425834103ca150c56f8195006a101c00783410c12) (ReplayFast.packedGroup 6 0x357435b83c305a20e546b3823f049226b43708aed11b6034c06a80b71e62348c01b80151c62119475e8e3f1c8e0ecc04440cd95c2028437a8087081e156c4d289a3132e1f643248a8510ba25dc0e886270166282c20d8434818726d43bc8777070e1c32044caed013e39f40718e85145a02242598342816f1834321404195be00246cf8e271ae632141498ae515ce13dc005831f1e6239f457686c315de0d1c2b88c99016a0af422183c305a20e542698d23006e010408086151c62119404f80b715da39f40048d9f1c4e35cc642829315ca2b9c27b800b063e1b0c0ba8aef193202d415e844307860b441ca857109a6348c01b81010c2a119404f8e3100820d1c79886e101862b9c64c8d731b3e39f45768c850eae225468781bb0b4a3bfc2a68e8503420632061c05703763bfc061803719321b0c57384f71ae6367c64289471aba0aba061c54d1d0a068414181df1d7a22aa05bcae11a1a3af4043801703763bfc43c8e3f03be391c455802d1d0a0682043c5cf0e3e00bc039c6210821015e73e8e271b3e321414986c3193202d415e844307862b946918037020218542328e3115ce2ac42118f111ae613dc005831f05a20e543208a6d1e622bb400b82351aba1e1c153870f0e12251c2a68e850342015c33284851d7a24d444c85ff01ba343c20b83f1059d015e2118f111e62389c32987331c7e236420b870b0b623af40d6404195ca2bb45778571068e2b9c2f584030a4a0104004817515de2b942b88aed068e17ac28f852509da2b9c3208a6d136a2ac402b8aef0ae2034c06a860d0439015e11d823504ca1e1c38789f113f60f1c3ec8899090a015a020cae1014221541b485cf0e8a1884039856280132b94004803180062b8c0438ade80132b940188ae500120baa018cae3010e2b7a004cadf14da2bbc1408ebd0cd21b0c7138c850526357412781d714da033469181dd0d6e137c6b382230dc22bb457783471e6239f457281630e86343c14d83ff04ee0b441ca800914da03340c88aec8013001464c80411c62119404f8571001e096c0188837105a090400b80b704921ccc0618aef068e003c2b886b307be005c118825b020e19a453680cd136a0eac08989ef07321d9c06482db09e621743968009033607fc4d040c39aea03cc4db826b0426038c24e80c281e719a450f846713de1884079866085031bac16e8571001e0e420d9c7330cfd064629f84ed068e096c2b8800f0f2e0c440c881b30d65088e5728ae70f660e945368aed15de0d1c56f866910ca19041be8571001e005c3998231136a2ac408385b9086a1b54125831d116e2a0c2b485eb140d06ce1ef8910810f29b41df808706a61ef411140cd936a03320d8c5b1130106861d98578813f0ecc2fb409d8bee21d443c81b080f31d8c576403d85ba0f6c01e8079013a0fe41fd809e80af27bc35983ab040a015a0c6cebd050103960d98ae280373a1474c818d053e0a842d781a101c900660d4801b1cf62bb474881a908ca00620dfc99b137626f40ac89350c0d06ce0df804f03650b9616e84e515d50b8e16c84ad05a7113c24f410595be1b0c64c8c851ace02d408242cf8b6206b2162caeb001e005a110cf051e520b1411042cd95de111422384b90f5e0bfa14cc445088e1ebc14c41ad915617dc150860303590b1678884230df1074e23281d28553174c2ae42a7990a326401b82ae853b0b341e44287850e0dfa14cc2d90aea0e62024caeb09da015416d804880770574164805501aa00ea148caef07ee101c1cc80d5067d0a1e453832483972bb473e83b30395093e0eb816e8383321456f8c99038100de642803681cb039412741b791ae0bdc199878c83273c140ce819302da098c21181b6850321e445581df9e22077a0e0c6c304a906f679484228327064c21141bb81a60354217404585260112063c0c715e90646206856b032101d60df81bb038206f403a41b183263c140b6819d036106e64ad8f310371063e0c7890f0c9e182c1e640c7818e15c457740198032252c02c40ed8dea29bc19c40c795d6031c5778a27018a0d4435a859d01da1aca123c4f1048d09b639c8a4a84d3193c21a425781d6247a129c5610a4611a2123c265082907760ee826e82b70a8c0ad82459e621282119c2e30e1e1e1a116c5250e5d08ae4308871160108a6377881c844312a40ad421185be19e20e7c7a1055d056e0ad81ce83bf256c21181de83531d2c71880a71c8e21e45168603012206a20d6c16d10ea06b2106ca4d148627f2104ca45036d077e30181b8835b29140d641dd8ee20c4a0e9c6d3072a22ac2fb895b0522064c0dc41cf82a6098a05ac0b50ee203620e5c5f50b6621e4369860311561e2202cc5f50da621e402c41b982da06b679481ad04c506a60b688ab0352098a0dbc81102a506c67948269035b12840a941a9902a054a0d0ceaf03a5067e1408604833b0a0478d41938ffa18120c6ce9f1d6905e674e85f88017002c2ee416f8016176a0b6cf5b0b75056e7ad85be82a73d6c2de41458a8a2baa09fc84d15c501f6380807c816711d405940bf882602fa097c5710969004e0098af4810315bc0404121836e2b8a08bc0b50679044e136842c82170d042264023892e2bd200ec0230039021e4348086820b11dc56f40fd87ca2b7a075c0e7020903a62388aea81cf09bc15440db95de))) (q (ReplayFast.packedGroup 6 0x193440389850f461f2411585b8813b2b8c38888c315be1ccc06980d502aa10cc1138a8714da243c31d861d0b8a218c05e883e80b7228c54d899b0c5a29b406781bf13ae170437682bf126a252445885c50571010e3358418804b2bbc00488a315ce266c57285710086016c33585e11186033c56f8ae703d62bbc1a8802511a224d42c5863b0c32089c498891a80b70d14012404395ca00245738aef0ae23cc475e88a3153635cc642829309ee002c4cd862d1c4e2b8c69181dd057a110c26f80430cd6016c3358ae500122bbc2b88a9b133602940858adf090a021c37687b502ba075202dce9100060e441a28d9f0b3a0b5434188b10cc60f0c3c0867d15c2343c1688cb10dc20a6c50c8d5d103a185464c888f04aa1bcc718854d1d0e1084170807105ee024474c88ab084606b404e8f1103063bfa021ce271ae632141498ae515ce13dc0058ae31a46077415e844309be002457785711e623af44518a9b133618b432f80cf15c2343c370829b1432016c16880db1d22000c6cf815d0c2a38c444782e100e20bdc2a6809101ca389c5728ae30012197c57086e1190a0a4c69181dd1a1e0a6c50c80db0006367c30a8e311ae62b9c577888f0a9a13dc00582bd0886137c02d82d105c20bdc0388e910ae23cc402183b31e22108c08340e59cf611cc7428e99084626d407c835109020c8429e847d0e7e039403040f99e2206b407c8420821704343e540f9941e1ba206dcae515ce2b8c004865f1336228c0678aef0ae20cbc56f810b15c205745368aef14f606ec4b380db0a6214e41a2845108aa081407c410b83e6246a083cd9f1d7a1b4c0d68e991d0e35740e0400980122bba067c5cb019e019200dc8791d0a077c0d088aa8013006c576800904ce101c14c41018d621e9406980d50f0222bc329845c81ff15b40068ae315ca0364043cae1010e03ca06cc347080e0b6449283e705320ef42b684ad010205cc4d684c30f36091c28d851f05c50336570841101e501ce1aa8ae0803700245768ae5003602dc56f401b95da0024573801b00e62b8a05bc3470ada101c00682d9053200fc10a850f0e6610d4219890e80fb26d433f84a5101901ce0b0856d010226b4019c40705b20d1c2b684ad0532042c287853905a5006e1bc8ae515c21bd407983470ada293456f8087059a144422d827900e60da2004caed15ca006c0048aef005715c45708a750b9e215405083bb0686042422d89c504ba1bd43f888c102d61d1413c81190cd6056456f86210f51002600d8ae115ca21541808aef003600cc74880091e62004e20385711a1a32145718aed076639f46cf8e27052609bc15e816f063e110c1e182d1072a17d45728ae110aa0d0412e8adf1932021c08b8017127a185475e80d3037611941fb8eff0da621e445581df0a7a004a00dcaef0066101c004857100362bb41a08e911e622b946428a6d00fa150c041801d15be32641d6802b03921b0c235805301b227bc172803f1c7e034c06a85d11dfe367c7138c8505260af40b7831f1d7a014c73e828d1aba3c44211831d097e1adc22b83c300ca0b4449c883d072a072a03ec57106822b9c4618ae703d629b4203802505ba23444f782e5126a00fc0dd89b5063a2b7c027cae706a6162c31d87330c3208e2012ca4f1369006e577800915c605745768033068215c44d6801b1232150c12f834304b60c9c3c1838f01fe034c129851f009e048401284ad027d006e576803307663a4473e80091b3e389c642829315c6348c0ee82bd02de0c7c370815d006e28640e383c305a20e542fa8adf0d8632642b889ad00fa26d47888a6d06823cc45728ae71ae6185427b8e3108ca02dc77f8931037614c429c8017068a08dc52c82491aba021c43b8e3f003502de2118f111e623af402c401b9a1e391c0e08219003501f6576803315c62bbc021c3410a7a0acc2b8840701be004c15b83630f5e1aca020c57112ce10e41a381bb002e05ec310822d07ee06d2019caef00820334572804101e6010c0048adf0d8632642b88d9f1e6239f45768e27190a0a4c2cd86e102ba096c05a8249048624646ae82bd0d6e034c06a80331ace0f0c05b82d1072a26d4285807d1c7e3af46918327006e09ac00a8e3108ca391c04440cd95c6041a021caef020200242b88aed068e2b94573804101e6010c536815d15be19040898ae5008203cc5738ae500822b7c320857102ba033411a89b5156214244fd8786822726d426981fb0dd62ac424288d3126a162c31081e90356044c0dd889500ad044e18e845712ee25743c085870aa5041e4da850a82032b945718adf09a503ce1fa8ae0819b15c457680d301aa183410e404180122bb4572804115c603cc0668aee81e701045718ae509a62b7a066c73915c21d245d6875114da0d1c2b88adf019a2b7c2b88643138a10fc22081a700a61ebc46889ef126a0bfc1ad8237090a0d740bd86210c7a271c18d82a9016d03364da87d9070e234449a84850c4218f4066831d15222372066cadf08ae25dc1a5878110a6215c4d489a7047e0d9413089210ee61c32020caef0012010412d817514da2bb457283470ae208fc46d8adf0f0219ac0dd89b5019a0024020857111b619ac57680d301aa02dc57289b5037629b418e80c31cfa00246cf8e27190a0a4c0ba8c9915be1b0c05a82bd02de0c7c2b8804104b6) (q (ReplayFast.packedGroup 6 0x389c6428293049e0c7c08281d7038e0f0c16883951c7e24e4572831d15be2bac004857315c6348c370815d135a096c00f80370062022200ac0150a2a0cac6878256808726d4536831d15be12fc22b815d1232166c3358781018625dc525862705ca06ca018c0150dc9007677f8adf0d8632641a38e3f15d6367c004857315ca389c64282931d2200741a183b30a860ea422d85230a3e357404181d7049e04140e481c7063e0f0c16889390062389c71f8d9f020a321414981d7038e0f0c49c8adf0d86326457580090ae62b9400f8d21006e005471884651c8e023c73e89b3028900c602c8395036e39f448f89b301b1007e0ae89ad1232166c04a866b0f0221dc204849a8017009457380530e222a1c00c8347136a29b457580090ae62b9456f800b143a06ec4878203002e0d1440689cf01b9002e00c8ae5004a014c56f84d307663a446cf8e2715ce13dc64282931ae6002c18f8ebd084626d45368f111c7e3cc400485731dfe0c7400f8eff00322b94012805315be134c1d98e910d86326457380090ae6367c71384f7190a0a4c6b9800b063e3af42118f111e6202d415e803107860b440218e271c7e367c572802500a62b7c2698019190a0a4c64c86c3016a0af4004857300620f0c49c8ae709ee35cc005831f05a205744d686e108463c445758f311366343c13f80e70c2a38c40db8e47009201c44a38d5d039d010e73e839500b2119430a8d5d1acd007e690804501fa0af40188615078638c416889391c8e0bdc02c81a90086007a029cd9f1c4e2b9457384f7190a0a4c6b9800b063e00641a38025084629b47888e3f15d63cc4004857315c6348c02986e102ba26b40ee86151afa0af471882c712822b7c01b82e11c8e0b440db801f00922ac432080610376005c11a88950f0e015c02087090e1e0294098406195c6057456f8ae71c4e00242b98f31004a3c4421180191ae62b9427b86e1135a348c01b8e3f1b3e014c30a8e311c8e2bac642829300160c7c0ee82bd1afa0b1c4a082d105c206dc00f8049013e326475e8eff00be21e473e81df11560684742846d128e35740e74049868e3af471f8aeb1b3e3a4420383b300b21b4c77f81ad14f606ec74c85310a72066443b8d5d145a2854060401f95be35cc573830f00e239f444789b31a1d006675e8025084626d45368f111c7e2bac7988d9f001215cc5728e27190a0a4c5768e7b065e0384316899b15360d84051840700c225842a18eff118e0c7425f82731932343c24980cf04de08045718d21057a05bc0e3831f07860b441ca80190e2a2a2c00f86db009101865728aed133618b405180e1065e39ec75e802508463c447988d9f15ce018446181eb15ce1c445438e2715ca13dc64282931ae6002c18f8aed1e2238fc5758f31001215cc56f8c990d860d4c4d98d0f04de039c15e86151afa0614718894105c20b440db80191dfe29ec50e8227025203c40ac40619b3e389c5728ae709ee32141498d7300160c7c7488e3f15d600242b98ae31a46014c37081dd0c2a35f415e8e31058e250456f8c9905c20a7416889b3036e05e4687888f010a3a140488e99115606b41508ea50dbe180c4c8870502da1c2c131806304110126030846e804b00242b98ae515d601241a385eb004a101c1598321056e14f414684410f5e0fdc359837506c601fc56f84d2809329b42b980ea804b014c5718d2302ba00242b989ad0dc2389c71f8d9f190a0a4c0ee82bd038e0f0c49c816f063e0b4401b8aeb001215cc572802514da3bfc0758d5d07fe0b2c71881b71c7e391c1a385eb0a3e148c6ae8ebd15be1b0c5758d9f080e0c8415b853d009213ac22087af03c221dc3598ae71ae628b41ef837709ee0a9c04781e31cfa251c04f8e850e1621e40d081b111563c140cf819d037a056a075c02515da0cbc070862d1336228c54d83610146101c15983210a7a0a341d389c505ba26442e087e280971aec57386270c32098411a804b0479039622d81148013002457540db88b625aa06ccd0f01d5014e5718c850526348c0ee8d5d1acd00c66ae86b6804b10ac2b8832080132bbc00480250ae22582004c00915ca014c2f9884b0062228c54d899b0c5a29b40528147136a0f1c24389150f8500c6040803080a7014c570800915ca26cc56f405395de002457280250ae2014c4b08adf00bf228c54d899b0c5a29b44da80a5063a231436c86ed06d6172c2e280fb0cfd014e02f8c850526367c0048ae5004a2bbc56f89b31a1e09bc1948e2706b20f0c1688d7519321b0c0738d7d0ae204244e283bb1dfe150c06f845b06a2101c75e8e911336183c53682730de6033c571805307220a3401f83db01a60354788873306ee055421181350ffe108473d8f31123e074a02fc009004a2bbc1dd88a306a2150c2b8850f138a2b7c06f845b080e266c572862d0a4229b43078273019e2b8c029886f072200fc1ed805f0e660ddc33f87a3026a1b1c051862f0c6a1c9c4c287c9029a2002067c8a315be15c44cd8ae50c5a05742cd83cb0f0219ac3178147086902f65728ae113662b7a04ec169098e019c1da4043804209c2012c00915ca00940218aef0ada2b9c4cd841906a20a8c04e8aef004a0d4420c800915ca010c32f8ae111462a6c573899b0c5a128c5368adf034a231436c827b01b2034c06a847302aa09644da862f131a) (ReplayFast.packedGroup 6 0x6e0d58ae70d8e05dc441818e8033229c5718ae70c821bb44d582970b321cf454b85370a5e1ae44d08143028223cc2ca887114aa006a00bcae315de0ef426184c909ce2b7c3208347095a05a406a805502e205fc19180bf0d72147c39e400d95ea000c0f681ef16a62bb41488af500062d4c0068ae5002e2bd4576834100062d4c0068ae503ca07b40f782df15ce079c0b48aef024e101c335822501aa1ebc56f8299124a0fb4155828b0e6629b4035836708660e7c04d81ab136a0c7436381771056063c5714017810e2b7a00acd2315c62b7c36182a680232bb473e8014801f039c6be400b8d862b9c27b8d731d22389c64284ff00c626cc68783f08007000c57a40098c4e1aec36240058b961ccc0178484800700140078ae5001600240018aef0ae60d4421e896700222bb2001c00f00062bbc002800b001215cc57289c5175e005c4b08658802f2584010401181ca1442001c00515de00242b9800b15ca003c571896100062b9c3d98ab1021e2b7a002cae500220cbc007800b001215cc5778347000a006400b400595ca00441978aef068e003c0048573002e2bac572800515de004419780ff15bd006619789c5070e271457783470de6212c2b98403118229b408d8741080a024c3dd892b126a0c5a00bc0ad0152144422d867e800b2bbc00580050cd22b7a002ca6d001600245628ac3001e27145718ae500220cbc1a386f3015a02a44258573141e138c33f89db1526100c44c80050132056431088e7019229ac56f401195de003c572800b00120044577835115ca002c001800f15c602b405480090ae6271400b866915bd005e00b843b0e0e0062008c57306a210f4008800315c6212c36b8214802f000c5718baf15862b14018400f95de2bac00780810015003e0048573003a25844da8aeb15ca0024005801d003e00ac0128347158a2b0c5d7802d15ca0024005801f00560d1c2b9840315be2b145618baf109602bc014800f002d00b656f8a6d063a212c057845702ee25dc39981d10c4226944cb802d15c6155c525403194da212c5258275126a188409e8976805b29b418e800501321c3442f8365078e02cc44c80ee805329b4337873502ee18ac51f813914422894376802914d500ae3348ade804b29b41a38baf109615cc00181090a862b8c4e288bd004a25cc5254025863a292c543827511a623441728285125618844df81c4803f0074004857312c22bb4572801d001600242b98a9b0212271400f866915bd0086573800309822b9c3d9800314f610cc29e802c803b002c5728ae70f66002442585731066210c00e8021138a259c576862d133617cc29589bf004a00c431c8a3b0a2e0d841844025938a000c53d883515c60c2411380f108150086005801d008e00245728573004a259c2928347085610e4188843315d6005c5d78ae70f6620cc01680050132000c421884b075627bc1cc83f702f600840018833158a2b0c56f8ae70f66057c320819702b229a4449872a8043008456f40258012002c4198843003a011c572857315da266c295884b0c5a26fc0128a9500562b7a018caed057e266c316857f02ee036c02e402d95c62a1c3fa402b95da266c572800b109618b42958009158a2b0c2b9845714d622741a2872a804b2bb44cd862d15ce1ecc01286c702ee040c07b85770b1e117c01a402595da266c316813312d6117c5de812d1262000c4b78ae2803b007453680090016210c4198ae515ce1ecc425857308b62a6c57683470622144421989c5063a0b140108ade803b26d4004800b10862b942b9801f068e2bac0078017003a2b7a010c66f0da90076536884b0ae602bc33783450039007e4258aed0c5a266c139852b014626fc17e401d8c5605dc44f80b88037083c0fa4013844e29ea005c01315ca002c0048a5301e50066520807c802b027c00d401380162bbc57582d900260de4576809d001610c40048573106a1182009caeb0016002456f81690ae62b9400a800b15de2bac0048adf02d215cc4d68033001600245248a51146e2bbc2b98ae515da03844cd88a315361a0c1b0894f083219ac0808012802b2b8c00a8aef080e02dc14c8108802b002c0048a4914a228dc577857315ca2bb44518a9b129e106433580d501a6004c2298108802726d453680090ae62b944cd8a9b0d06246c3ac84090f92012a005caef0026002c57280bd00562bb2009c00b15ca00740058aeb001215cc00a8347003206ec00b89310a4a004c57280bd15c229d442a80a115be1c7c02081d1126a0e34143401d95c601ca00ccd9f1c4e3214149800b1a1a09bc15e816f063e2b940c283c305a22bac05e8e7d072a00541a38d7315ce2b8471f8f31001215cc77f807301e61bd46918a4715be326436180e70c2a3af471884651c8e027c01688791d0a068445581df0bd6100c13c83690c420332009c0bd1d223cc45728073002500560058aed0179002e00583bb15ca00940058adf1e623c4453689b508463af400c831d003a017c73e86c3193238fc6cf80090ae632141a183b308b6148c28f8d5d020a007c0218d21006e00546cf8e27190a0a4c127831f020a075c0e383c305a20e5457289b514da12fc18e8adf0d86326479880090ae638c42328e47013e038c7428a2d066e216c01088d904a20ea4313823b028a19ac42a826d11ce208200fce7d1b3e)))) (q (q (ReplayFast.packedGroup 6 0x2bbc1a880190cd6270425d4019803e2bbc1a8800315ce2bac01289a503d221bc3888a8715da18b454d81eb0032081c0ac80290bca03d201bcae710de186448781e7143900960128aee803f007c2b88aee80531af42f1806501a21e4200fc03d003e00dc01440319dfe108c018402995da2bbc0f28a870006150c1a8819501be116c2808041005226740128aea808325744b289630696237422b402995da18b431884490fee115c4a6895700f5007e577801f00060d44014866b0976101c575402983ca06541a8854315da085c01a8855150e000c4e18a9b09121fc425782dd08ae0fbc1ed840715d500961648a80803f2bbc0f28037007a0d44575840700060b241dd81951a1e24944d289251d7a000c19984231dfe3a447888aed0c5a39ec6cf8041008602b435d81cd0842007c41c875914960bcc28c87510801007e642829304de0af43618c99003e05bc1e1828905a226e443c8603004a098c0a9802912b622ac36985b31c7e24e2021caed12350106576862d0d0100f6001866b15de0d4425d840715d500e62038003059213441a88391124a1ebc4d2812b080100de57781e500062bac164828c806b2154258402d90aa1bd4016403384ca14dc206808a8063180c0dc402f95de0ac40c1402d8fe2122a015c29303ba0112014cf290489009e71982e0804b3cc40b64021872a05e200fc0e7038d007650c81c6803704bc577401995da2a6c3cf401782d201ba008c855002100562e1865a80231e542e4821a801722b459b83d48007000c575400995c22b8c3708d2315be1b0c64c8d0f1b3e32146ae81a2800b18d4004400395ea002c0018ae5000a2b8432f866b024d002e0058003045e049c57a400b8006002c0f28af480172b7c572800b000a2bd40018aef0d6a2d4c316899b0d0219ac1c8400b80062b94002800b15ce004431681e7153607ac2c882bf15be1a541a982b88023000c57a81ed03de2d4c0058ae700221c4457280050c5a266c0f38a8715de049c35a8351080e19ac06a85e111861ebc56f861905561a0448d887f002a005c5738433091e0ad41d387e50725005e08883810f0d00561a081ef075e21fc155861280232bbc57a853d000607bc5a982b315ce002c57280050c5a266c0f386b506a2101c1d3839d0136049c01f83db01aa230c56f836d120216e4340845b0fcd002e001800b03ca2bd2006c1e515e9002e5778af50016003400186b503da2d4c572832f07220a543d7400d9d7a000c57a86b51b3e2b8c64282931a46077415e844307860c647138e3105c205bc18f82d105ee35740f681ef16a6002c5728ae709ee35cc0068f3102ba1b84002862d1336079c2038351072200fc56f8c99002a089406b821f01aa1ebc34086c3128e343c43f829504aa1534038828f1cf63a1c04885b100222b8c27683d9026e009a008cf1108462a6c2c884210359002e572800500223af40018ae5000a00345738af51c4e2b8c64282931a46077418c8e311b3e0af422183c305c213dc6ae8d730dc20d3c687829b142a251c2a6816f063e0b4417b800a80232b7c02f400b96a63bfc79880a7012221e44558adf1932002c0c9400d801a000c0f28af4801b2b8c273815d00062bd40f781ed05be004457a800d15de000c0f38ae5000a2b9c57a856f15c607bc0f682df03ee132421d862d1536164400c832f068e005c56f83af0c820b5c1b9832d0cd60ba402d4019800a228c5728a9b0c5a266c1a882b30a7a101c4ec83b70e7e0e741b7807903021f8c01e4011898e0ed2006c00d000a2b9402f8ade801b3bfc2118f111b3e2b8c64282931a46077415e84430786000c18c8e271c620b840b7831f05a20bdc0538ae515ce13dc6ae8d730dc200141a78d0f053628544a3854d01220a0c301856f1d7a22ac56f8c9912b6002c1104005800a000c5a98af4800b001457a8831000500160028ae500062bd40f28ae703da2bb456f835310de2bbc09386b50cd61ebc2728001052a29b44da852d063a013a002caef15c6367c572800315ea079464282931aba075c0c283c31c4e39f469181dd063211947188ae709ee35cc00a89470a9a093c18f82d1072a001479886b5001a00641c8400d95da3af435a8eff002200341c8401995ea2bb400181ed052a1eba006c6b5068e07b40f780d50f5e1834156840700da0dc44924005800a2bd40068ae114fa2b9407988550b9e000c0f681ef05be07945738b5303ce29545218a5315de2b7c04385511346265c17f866b0f5e000406686210d2207e4277824b0d4e115a002c00d15ea000c0f681ef03ca2d4c57280050862084457184d315bd00160068af500062b940f28adf09a62bd40018b5303da07bc16f816915c6139c536800d03ca2b9c5778adf0c822b940f38019138a111422982cd0f5e0154558831d02e206bc05f86c702fa08cc002401995ea000c5a981ed03de0b7c0b48ae314da00340f28ae715de2bb456f8641068e12b457281e7077a1324261801702ae0a2c55889b5063a06ac22b801b0032268c4cb82ff127a19ac112835d0fbe0e142a980cb0c6600e405d822a8033000c0f38ae503ca05a4573864115c607b40f782df05162ac453689b5063a006c2e5801d136a000c0f28ae715622d4c0f681ef05be2b8c2738a6d15ca079c16188a700320f1c00289f104d1007600281fb0e1e2954106807711ed) (q (ReplayFast.packedGroup 5 0x4a406a8001095500de576801908be000c01b899d004a2baa01bcae1003e2b9c4378711150e10740ae87910386003c576801908be000c024802909a22bbc3168aeb059200ec1c880d304fa04ac021401395ce025c576800315de15c41a8803700722bbc1a8857110de000c0bd863b1382004c25d81ed01aa09f45754039809e012c20581590002048c4b78a7b03da1ebc40484ba806f2bbc2b8803706a22b9c437871115da18b4001804f00a202c401c86fd0d2e2bac435899d004901460f48aef06a215c404b8aed006a05dc025840b02b210a45758001116a0b741c8896f01aa0ebc53d404f95de000c33584bb080e2baa025c003002a26740128aea808b2bbc3a7820708160004091896f14f607b43d7812715d500a605680a915da246a011cae70f6e0232007c01908be000c577800f0cd6270425d400f8032000c576845f001e26740128aea801f007c57384d30032117c0228d9f190a343c1378293057a110c1e184f71ae61b0c0018c99001e247c10582f50096013c577803710de1c445438029004605dc2f2840b15d600bc16484070e2e0c1c50e80d301aa07b413e402395de00dc5708ae710de1c445438029083a1e440bb81c302ba2b8400184d115da18b44da8a9b1142059c23985d3025a271c1a6882f08c6008a027caef00061d3c103840b0002048c4b78a7b03da1ebc40484ba80972bbc22f8003009619ac4e084ba80973a44576845f00963bfc75e8aef1cf62bb400185e30bca108439d8aeb1c7e26e400082c9080e03a443c83070da6035445583af00620a34788404b8006012c4ce802515d5012e5768a9b136a2bbc22f886f0e222a1c316872900961d441038001024a047c091847312da013c055898b069a1cfc575404f88ae1164027868d029629fc42b846b13be054445d404f95de000c22b8809080212ec02887ae80972a6c4da8ae110de1c44543862d005210743c88177000e070c0ae82bb14fe059c01e8a1a808b007c573800315de006422f886f0e2205ec33287b70c761864467878713820dec55684bb100603540258045002607b413e8aea808b2bb431689b5000e01a4022404b8d7a0d22022caed153626d40bb800711421ec44c18472803300642b88aee807307c4113893080332bb40018aef06a200644ce802515d5006600f8ae700322bbc1a880490006201405680a915c221bc3888a8715da18b457580250592101c1f083eb060e034c06a804b09a221fc13e824d132605242c6812b02ca00e429c86970089012e576891a80932bbc001866b0976101c57540478dce0c2a022c1d9008720bc020c189007b174c4e34019803215c457740198006) (ReplayFast.packedGroup 4 0x26576800715be017a003caed0c5a001c00488551391003604b89c3136a2a6c4c784850b1600d4016400995ea00045718ae10dc23214691802b05260af4687829b003a05bc6cf83c30512001c27b800d1ae627d448f82f502ba3a4475e8aef15da18b473d80030ae20d4456f8009004e2bac19982c9080e00ec01285b3072200fc02683e1134a0084069800f15de15c4164839101a60d44203804d004a2b8401d815d0a7a0a34019873f13b2183431f821f06be0bb41778186801f3c4400784d1000a09f443f8a7b0a2204ac4c9853908b622fc0b3803d0315003e576862d1dfe26d454d8879006222ac3698ea51d4e264453686810ca100360008ae315c205740038aef0006096c575803b001a08fc1248af5080e2b8c12d815d0ae20d442a1830d04be034c03a86e303fa04ec15a400795de001c2b88af4800f001c56f8aed1365001e57a8aed000e2674577800306a20094575400795de2b9c0008ae315c2057412d830d0cd60a943c08adf15da18b432989bf0776246a000c00115bd00160f681ef04f9000657a8aed003e2b9c0008013012e1ce454389b5153612245378821023a0044003848511aa24bc0024001800215c45774001803e2b9c437800f004600643888a8700062bbc0148045006e17942058aeb008e00bc164839102b2))) (q (q (ReplayFast.packedGroup 3 0x4007809715de2bd42b8800315d6001c57681f30012001422f89130572121400a899d004900264e1800d153603b43338034800b003c5778af50ae2000c57582c90002001c1c8800901a6035422d887f000900265778af50ae2000c42a8aed0c5a0d4400480250d7a269411482c0800b001441a400f95de2bd42b88ae703ca06545768a9b15de2b9c1dd8aed00022bac5778af50ae22b7c42a862d13861fc422b800980062bbc16483510722076c012400195da0004571862d15d60024570800309a22bbc57a857100760b240ae8351080e0e440028a7b004a013401f80d30a7214c41f089a504fa22fc09580410315) (ReplayFast.packedGroup 2 0x3144da8af514ea0d141e98a5c80032bd40018aef06a200042b6800515d624a420c8aed01a6035422987e1069e2b9a002c00315de00042b68ae115d624a4002841915da034c06a8453002e019c178400195ca000457a400595de0d4401240018002000c00d8aea80032bbc000800300162baa000cadf136a)) (q (ReplayFast.packedGroup 1 0x2b8c0018aeb15de2a1c389814e80072bbc57a8aeb018a049c57a8aef06a228c400180c5018e2b8c24684911495000e0638ae3150e2bac570873915de) (ReplayFast.packedGroup 0 0x572800115de000c2b88af480072bbc57a8351018e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a004006000000000002000000000000000008000000810000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a004006000000000002000000000000000008000000810000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a004006000000000002000000000000000008000000810000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 59, 87, 157, 205, 206, 218, 229, 231, 235, 242] 0x408a004006000000000002000000000000000008000000810000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
