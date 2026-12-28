import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x176ee65ca)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1be17c2781f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d639471863)) (.fork (leaf 0x10f18d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10416f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722c454889) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19631c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x2b9)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18624c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1558fa)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224447889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ae35469853)) (.fork (leaf 0xee1cc31833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21c434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f43a83d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1a433847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a473869)) (.fork (leaf 0x13225c4a889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1de2bc5388f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1962ac45883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda1341680d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1538f6)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e639c718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e2b45582b) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422744a88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110a1f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1bc34867) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2c45782f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43282d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2b452825) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14620c11803)) (.fork (leaf 0x1722d452895) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15787e)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xca18c22825) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ca31452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844e821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f636c6585b)) (.fork (leaf 0x2022043f879) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x5602c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b875) (leaf 0x129822))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744888d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xda19416825)) (.fork (leaf 0x1ee2e45b897) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1528f4)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842e851) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d639c718c3)) (.fork (leaf 0x15e2444780f) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437869) (leaf 0x123816))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac6586b)) (.fork (leaf 0x11519b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1622bc54831) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x63e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a25449815) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2c4578a7) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19224444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(finish h)⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15687c)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1c61cc33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da394628a5)) (.fork (leaf 0x1a224446889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec558a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1111c5)) (.fork (leaf 0x1d21a432849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1422744c821) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x85)) (.fork (leaf 0x16e2d459833) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c64869)) (.fork (leaf 0x1422644a889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be35c63897)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1141df)) (.fork (leaf 0x15a2744688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xba1540e815)) (.fork (leaf 0x17e2e45b897) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xd619431843) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x11318f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x124818))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3746d89b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c456831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee1a433847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d636c6588b)) (.fork (leaf 0xda1942682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1131a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15623c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18ff1862e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xea1a432845) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14e29451883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x6704e)) (.fork (leaf 0x1762dc59893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x18e31461883)) (.fork (leaf 0x1ce19c23827) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b62744d893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a453889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1776e75cc)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x11518d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x108a0f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x2bd)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43582d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2d459895) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1857032aa)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c31843) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239452865)) (.fork (leaf 0x14224446889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10e1c5)) (.fork (leaf 0xf21a432829) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2d459893) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722644b889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc33837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x10d1df)) (.fork (leaf 0x13a2444688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e6f52a6)) (leaf 0x1822e45a839)) (.fork (leaf 0xce19431823) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e234466851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ba2744a81d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23646a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1161fb)) (.fork (leaf 0x1622b454831) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45683d)) (.fork (leaf 0xde1a433827) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d432855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2c45782f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10f1ed)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x19623445883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18bf102ae)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239c718c7)) (.fork (leaf 0x13625c49883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d61b43582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x20220438861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x5a034)) (.fork (leaf 0x1e62d459893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1101e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a3144684d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2dc4b837) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17aeee2a4)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d639c71863)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233464851)) (.fork (leaf 0x1021c437831) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19a324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63bc758cb)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c457891) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822f45a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2c45788f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23746a89d)) (.fork (leaf 0x19226444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11620c05803)) (.fork (leaf 0x17a2e45a895) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1887092ac)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xda19431845) (leaf 0x1d239434865))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1da39452865)) (.fork (leaf 0x1a228448889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ae324638c3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e891) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x102159) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10a177) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e4748b9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1161ef)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x181efc2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619431843) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da39471865)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762bc558a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e434867) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x104a07) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622b448831) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1dc39867) (leaf 0x128820))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x10d1cb)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15626c45883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d434865) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10e1f5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c629451883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18622c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x73066)) (.fork (leaf 0x1e62dc598a3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b62744d88b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1822c4578ad) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x122894))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722a452889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d6394718c3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x105603262))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1776e72a2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x10aa13) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x11218d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10716f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22c454889) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622bc56831) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x2bb)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d232462889)) (.fork (leaf 0xe21b435865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x18628c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x184f022aa)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xd619c31843) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239462865)) (.fork (leaf 0x1a224447889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21a432849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021f43685d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1a433827) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422644b889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x112a23)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x130830))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17def42a6)) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431843) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e234466891)) (.fork (leaf 0xee1d439833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1141fb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a815) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d432855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2c45788f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0x1da1c43682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10e1ed)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1578fe)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19431825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625449883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844e821) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043c861) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x5702e)) (.fork (leaf 0x16a2cc51833) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023045c8b1)) (.fork (leaf 0xee19c23827) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1b22e44c889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b869) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3346284d)) (.fork (leaf 0xde19c2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x15229c52889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc53897) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a6ed2a4)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842e821) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d639c718a3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c437851) (leaf 0x123896))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1822c457891) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc5382f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15226444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1568fc)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac31823) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da39462865)) (.fork (leaf 0x16228448889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635469893)) (.fork (leaf 0x1e61ec39853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1181c5)) (.fork (leaf 0x1d21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x118a2f)) (.fork (leaf 0xee1bc33847) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x1722644a889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x108177) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x116a2b)) (.fork (leaf 0x19a2744688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1816fb2a8)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431823) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1131e3)) (.fork (leaf 0x11518f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14a19414825) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0x124898))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d62b45588b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be3746d85b)) (.fork (leaf 0x102a03) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c456891) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee1a433827) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3646b897)) (.fork (leaf 0xf21dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1da1b43284d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1171a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x19623c45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x19222424809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 50, 82] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2b3)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xea1a432825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c71867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12689c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15629451883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x6a054)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19631461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a452889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x152874)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842e859) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c43786d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63b47586b)) (.fork (leaf 0x11419b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c4578a9) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2bf)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622bc5388f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b435865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x185703604)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c31823) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3b472865)) (.fork (leaf 0x16224446889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc39833) (leaf 0x12581a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10f1c5)) (.fork (leaf 0x1d21e434865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1c22844e899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22644b889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1101df)) (.fork (leaf 0x19a2444688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x154878)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e63ac71863)) (.fork (leaf 0x11018f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233448851)) (.fork (leaf 0xf61d439853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17a2744681d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822c456891) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1161ed)) (.fork (leaf 0x1111a5) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1a432845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a626c49883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45288d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc35863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1101a1) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x20220438841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x6604c)) (.fork (leaf 0x1762dc598a3) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1762744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3344684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a453889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x153876)) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c32863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e639c718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c234466891)) (.fork (leaf 0x1021c436831) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0xd219c32829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3583b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10f1fb)) (.fork (leaf 0x1622bc48831) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2fc588af) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21b43284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0x1922a444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12620c09803)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x188f0a2ac)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1b432863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea39462865)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe618c29833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1121ab) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0x104169) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227448821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f636c6985b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x109159) (leaf 0x4e01c)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722844c889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10c177) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1ac2782f) (leaf 0x121892))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4778ed)) (.fork (leaf 0x16e2bc53827) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x15a2744888d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc53837) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15587a)) (leaf 0x1f22e45a839)) (.fork (leaf 0xe619431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61d439833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021f43d83d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc778df)) (.fork (leaf 0x1e22c456831) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c23827) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba334658c5)) (.fork (leaf 0x10a16d) (leaf 0x120810))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19626c45883) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x2b7)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14624c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x79072)) (.fork (leaf 0x1e62dc59893) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622bc56891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163c103817b048d121e34f8bae88fb158429b447993be27845e5446d92f611b223ac9bf13722f2a238c36906d60b2a237cbbd168a22c45318a4888db25fc168446b8d462eba233c0df01c20b3a232cb37164e14fa231c91b123e0b321b0c36106ba0b2a230c36706ca0b2a22fc34306920b3a22dd03920910e6e1cd8e9688b30e6c74a445787363a4a22ac39b1d21114e1cd8e8e85ff0bfc6d4445185fe369a220c2ff1b4910f617f8da288770bfc6d0431d863a366a215c31d1b31108e18e8d9688430c746ca441b863a364a191c3231af910661918d7a881b0c8c6bc440b864635da204c3231ae9101e0058d6c86a70d4c691440586a634821f2c3531a3d0efe1a98d1c86330c646814329865233ca1dec32919e10cbe1978ce4860b0cbc671430199aa0c041828cc687730c0466143b7975222821dacba90da90ec65d486d2875f2eb430642bd97560af208fcba7023d024e5d58092810f2e9c043403f974e00fa1d5c3d507850e8e3718774873f1dec3648740873b3aa445a8eaa87373a2c0008e8c871b35fc3688d8087072014403880910160b44487891317950e060e48bb282772eac09c813a86ff2b845d9805917710dee040807a86f3284c50a82cc86eb2e04552419b83361d0a1b9cbb7061a019418a437197621d0461b873e86df33ec67e83318ca62ed2191cd7105c235ca18ecd8f1b2204e63778bb302721bc45de43099afe2fcc6c043039b5636b40b4c16902ea2ec43888bb285ff36741738d9e85fb357c6ae8d3917de34ea005c00b1a9e356a005c36f06e20d4c69283331a2e0cc4683832919f20c8c17f830306120c7417e800b208e4114644400b8016325a17ec2fd19490c7618e8cae86130c2465e43038606333217fc2ff19b90c8e1918cea86e3349c69b436f86a60ccc18c8d4b1a9a34e469d8d271a66348c68a8d0319f62fac67e4301860232c41698cb286030c0465a43539a320b8c68d433386320cc4682431986660d4c18c83050602335c66c8cd1198a331c6608cb502c632ca1a9c32f19cd0cce1948cf486630cc4197832319d10cc61948cf6865f337c0018ce0865333b416a8cee86470bfc18c8cda85ff0c0c17f8cca86070c241818cba86130c741848cac863b0c7419190452086321a191c00b19290c7617e8ca286330bfc1828cc885ff0c0c17f8cb886070c241818caa86130c2418c90432082321218cc00b19250c2617e8ca0860b0bfc1808cb685ff0c0c17f8ca886070c0c1829041207e320a182c00b19210c0e17e8c9e86030bfc6538301060640f481d8c7e8607002c646430185fa326a17fc2ff060240fc81e8c808603002c64742ff993a0bf65d58c9880172e9c6454009801230d400542fb801230cc00542f9801230c400542f7801230bc00542f58012309c00540078012303c0054005800a2f6c00342e7800a2f6400342e3800a2f5c0034003800a2f54003400180022f4c00142e180022f4400142d580022f3c00142d380022f3400142d1975a2ea45e342cf97562e9c5e242cd97522eb45e142cb974e2eac5e042c99746002a163cba100150b165b6800a85872dac00542c196ce002a157cb6500150a9e57a800a85332bc4005429795de002a14ac9ef00150a4e4f6800a8523231c003428f918a001a146c8c3000d0a2e45f8006851322f400342879176001a13dc8b9000d097e443800284872214001423f9102000a11ec87f000508ee43e8002847321e4001423590e6002a119c86f001508c63828006845b1c0c00342258e02001a111c6ff000d087e37e800684371bec00342198df2001a10bc6f5000d0856379800684271af400142118d76000a107c673000d0836338800683ff19bc00341fd8cd2001a0fac667000d07ce332800683df198c00341ed8cc2001a0e3c6370005071631a8002838318bc00341bd8c5a001a0ddc62b000d06e631480068347189c00341a18c4a001a0cfc623000d06663108006832b187c00341938c3a001a0c2c5df0005060e2ee80028303176c00141778bb2000a0b7c5d70005058e2e8800282a7001c2e7800482a3001c2e68004829f001c2e58004829b001c2e480048297001c2e380048293001c2e28004828f000c2e18000828b000c2e08000827b000c2df8000824f000c2de80008247000c2dd80008237000c2dc8000821f00242db800a821b00242d8800a821716b400441098b4e0022083c57b001104162bc8008820715d400440fd8ae6002207dc509001103e6205800881ef101c00440f3880a0022074c2d300090376168800481a30b3c00240cf85960012066c2c9000902f6161800481770b0400240b9852e0002059c295000102c61468008815b0a1c00440a982a20012053c14f000902960a680048147052c00240a1828e001204fc1450009027608280008133040c000408d8152001203ec0a7000901e6052800480ef028c0024075813e0012039c09d000901c603a800080db01c4000406b80da0012034c06b0009019e034800480cb019c002406380ca0012030c0630009017e030800480bb017c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xcd45dc45af8fb22ed224cc2d50c75002600485ae881b124c24c8bc887cb2ec43878ac30e7d00ee17087b30dce1afa01cc03b00722edc2fd8bb0865f10341f28d6705fa35a46a78d531a7e349c19743e59a9e0f92382cf4f0c1a3d42381cbb50ca22c9c36887d8834b06945d842eb85d60bcc1654701975e211432884868dff378c3c18de48b1300242c485ae87472ecc3bd83a28dfb2b8437dcaad18ce2a92342c68519a50f961f28d568b6f16dc80646f98b6e402a1b7c36f19fd19963328d0c8def0b645dc46f591fe2eda379cbb510121f72377cfe71fd21bbc27a8bbc8de313c42728bc88ddf3f9c5718fe886973bf41a58efe8dd338d44068e368dbb2ed440386c90fc108565da88070fc208543ff46d59e9e26047a846d38f1e07e41688005059d1b2e738827f1cdd1b067218e35181638da188c311176d1af605f8bae813b2edc18a8bdf0621026604e809907011aee15683908d73164412841d183a22eca35bcb21163e2f2a35ac3c718360f02355c97d12f22f2a351c54d08891a86277815d09811a7e46986978bda23f234ac7150e360b32349c25704911a4612b82490d1f082410382ca8d1b2ecc37686268d132edc0d081bd11f50cee19d8bb88d0f1ca439582cc8bc7105c264844488ff11fc5de440785a6178a1adc7250e3e0b32199cbb50fc231243ee43238d8e1f6218ec6e5100e1fea18cc92712460b32184cabb140218e217fcefd06b63bfa005c3090d0e0bfc18e83291b1a0c8c0058d27063234bc20382fd1a85002e20382fd0666351c6ac800b1add1a1e1818db68613372c6e486871b720c246dd468786523624215845108330c0c6da432988321a1c1f28d5906520ccc6a446879ad60f946a78d5687cb0ca46a28d27065f0c04695432986020c64698430187ca1a1c3448329065e1a14180468986de3402343c6651a1d1a16667805b19a1001e73e80071cfd19ce75b80051d7119c65dc8ec505e23b1a1fecf8307fa3e12337cfdd09b63f7a202d02905f640aa1a9d031001240ca199c3191a6a0d4c33283331a250c66202866f06de0c62337c6651a210dbe67d8cfd06de02145d7439d97723aac754839d05762ef2336cbb5164a19ae36787d88cd31bb443087fe8ccf2ecc0ed804d09651996684865f1a15198e6ae8d5f0d5e1aa416841cd8dda21842b941c9976e23444e385eb11f902865d981c901420732330c5ef0e85196637187728cab27444e58bca8547000416f82a28c93190c3238649175e15341ec82a507210a8e151829a8ca71f7c5da46418d9e1f7a250cfc309423f1231ec7d7176918e65538c55155d18de4fe89ff05990dce39e8bb081bb2edc18a8373089a111406e80a7059d18d63508bae8c67123424782ce8c63243448b82d08c5f153420b85428c5b2b0c56382ad061918ae3c58bca89b7136c5628bb68c5304642bc46278eda2eca312c48f0232112a311c27902b2093a310c48517ee11fa02dc05b1771187e35886b317951876322869a8c331e6c3cb8bca8ba72ecc5dc85d309de16fc19a81c9017a185e05082ce8c2b232c166460d931e26241684063919a284c553402797ea073a012c063004a009c30680d88c27282c50482cc8c23233447e433986722ee2307cde91bfd18361fc8bb88c1310442e54605894e2f22301cbb303a62fdc25945c58b8a2ec2300c27901b517fe5d882170b8a1ffa2fec987179517967f882f71fe5178660282488bbf09cc2d045dd9f863f145348a6b05a1176e14080da8b832fb406a4093878a30841e040278b82018c01280d517da009a032c70f1555009e32f85c100ca007400c8027004a004400680928bb33c8479b45d19f1e0bd47c842bda0261742049c2bd0125175e13c80d48bab308c29f45c3882e14e215fc5c3042e172215ec2bd012e141415f45d3977213bc19c45b58b6a40722e8c5b52035143638486e90a19173e5a58b3f1795173646788fc8b9715342a045c9949a2ef2105c20b0b922ed22e3cbb11092171a2e4c8071001171e38c821b97621cf410d873a8b87170c5d845c5844a087c39c4217842e2ec22e1c22d04461ce22e0c3f9177116ae5ad85aa828314140a04397872a30541cb45bf976613bc25945bd955631f455445bb8efa1e045e545b99f8612447e245b7a00e155480445b5a02e0be480c45b3919624e4446888a8b6330941e44217842a085c39c45ad96a616ae37687f68b2f24d42cb45a98f7e1ef416645a7977a281c5a88a468b4719e434d41c7838e0b322d0c201048d15de4e385768b3f1c3c558459792660b320e9c1d317650cf64288bb4857b0cf42b882bd0b0b22d45de457d93ba271c1e2457b97621cec62887388af3112460a844a8aef27741af83c28a5f2ebc424852e8aeb24ec3df86790c7515ce3dd8b530fed15c65dc833d182e0ce22b6cb89119e2aa219ec33d1771159e17c857c8ac70fe45dc45519762212438c85168a9f224447e452f975e271c33f869a8a470f3c5e445198cbe024a28bcbb10bea2b0c39d451585ba0b5c1654513888a1134053848d059d0a1e4b6828712e5143e5aa87f68a1b0b843d886c50d7d142e09b847a8a131e443cb846c8a0f0b8436287150d7d1386170820b0dd61afa269c8b312d9093e1278c09049512fe4ba8c6512e512ce0e68bb2894b212c4298bca893f2c9c5958390893b283c50882cc892f)) (q (ReplayFast.packedGroup 6 0x17d45d7865110a21a6a43bc70f0e4e1a4c5d8487584aa09b4127426b84aa09ac126420b8dc2082a439c27501a521c60de81b90ec113365db84cd006e0c32437c6e50ffd1b6610086d890db2ad45574721908606b6385883c834f2ec40d38bf103591c762f584068e2f1c8438e82cc8e271c5c38982cc882b105420982ca885310a45068bbc861f0c3c609831290d71b343c5486991261e1242fc8430e3220f2426c801189e1ff2420ca5714b20b42198c331175d009e5d98027096520d6015815b0e7d1f36152829a8f8b04c43a547c3884e109416547b383ae076c167479f976e0ab426c830c8db715342a146d984e6095c0ac82508c4318845de46d794062814166423f847e097c3b140c7975e031c5f480c08da73cac79f46cb9e063c62003c0071dd91a1676c8eec8ce33b64779445388a619c2339ce3b1c9d19be71d8e548ccb10ec712461b9c22389220dc41b1bfd10866df8dd886070c0c6e943bd9b7e374a1cec39d0d963c121cec0070ce63bba003c39d077a10840038ea0873b0e7476d43bd8c360ef43e28e668c37186c3e18e508c37186c3d98e3c8c3710ec3cf8e26887710ec3428e128877106c3378e008837102421d8dea88130c0c20d8dd486f70b54009846106f50c0e20483031b8100a6007800d05a6015428a80288bcb10044f1459d8f1207c4369459b90d61b6a282c9eb0c35140e57586d888072d8c36b4285971a2cf204dc2850135011620180448a03141428140438a0a010a257c59d0a01116e2ce84ae827f167409f43ad8b360eb2080c59b020102262cd808886030c043e6436f8602354c1b786651ac91026180840908b635522dbc5e50b6d198633085b68f9317943e448258cc21f2240fcfc11f9920767df8fcc90373e947d948199f4a3ec240bcf7308ad20567a58f6290233d347b0480f9e963d823facf211e711fbe77c8f0e8fd73bec78847e588823b921cdce5b07351f8672e839a8fbf38cc72347dd9c62391a3edce331c911f667038e1c8faf382470f400b801637da3eac00b1be91f366a9840886031f341808d2c8f9b34a46a04353a0420d4a228d01f06a510ae81090248833407c8124329865237721dcc3291bb5002e194800b1bc10cbe1dc8dc286531f3420c845108560cbc1948d8a8f9b0ee46e347cb877237121a9d02306a516d680a85b48b6f40142db47c9a00616da37cd0010df11f1e7ff86f88bcb3f6c2f246619fb217922e8cfd50cc111667e9845888af3e0422b44559efe11521fecf7d0ba20ff47c445d18ba23e52365ceeb0ce70e7476b44419d4e110221ecea50879108e75184228ce33a7c210439d800e19c43398e9d073a3ab2339c6731d7519c63388ec8873739b41cd440b9cd6102a1dfce69077d114e73283bc800f1f1422980071cc61b2c7394007800e3a023e2ce4d0f8738e43d9ce230f3f383c342cdfd0cdf379c21dcdd108370c0c6de44099ac60dba181c665060610ec20d8d831ac21022181c3031b5d19966a8845b9a5234f2182ccc10609101665f830486a7116c1a98405205d0d4e1a9903688b7116c3328405205919961a990348bcb17947f7866f1fc917962f28ff88cc319847f6866f1fc519862f28ff688b311647f5866f1fc111662f28ff488af115c1fe8f8c88af17447cc445588aa0ff47c544558ba23e5a220c44108aa0e7475a44558ce63b0a220c6711da110f621e8441073a3aca220c6731d8110f63388ece8847108c21e839d1d6110f63398ebe884719c476644218842108c1ce8eae884719cc75e44218ce23b2a1cdc39b08421b2c73d4421800e3a22205c45908161b2c73c440b800e3a1a1dfc457077e1b2c73b43bf800e3a121dec455077a1b2c73a43bd800e3a0a1dcc3b908820cbc6c3842287730c0c6d9436f86de10f4210840b1b090dbe1818db0860b0efc332836f077a0c141dc86848bef17dc01c8bae880310045dc462b92fa25e4315846c8cb3233c46a8563078119260b386928c532ecc3bd86588c3b2ec43bf86608b670da4324407b85aa024403d4575891e18a2088c2e102da04cc0884511975e19dc30e44e5800216ca249c2d50ae9082e100820a873f0e7c5d8434f89ca0bdc249834f0a21017e033805f01b51a765d7869d187e11aa3cdc24917fe09323cccbb50fc231043ef415585ce123c09681d7023205523cbc53f184a14ea3c8c541181214ea2e0c5c101b11436508850c8eef1ddc5d9447b88f62ef23c7c7dd17691e2e3ed8bb48f0f1f845da47738ee62eca3bac77517651d0e3a18bb08f0b0004445477194922ef23b7ca5117791db65258bbc85f30be45b74763948e2ef22d2ca4f17790bee17d85a48187030c5d7469b8d362eba34cc699175d1d8634e8bae8ceb0b8c33a429b80020a6a3adc2f513e11d5e4828bb68e9b240c5db474b85c204423a0c2d500f5031e0638bae817f02fc5d740c181822eba062c0c5175d0c361868bb68e7f0b4c01441cf839e2eca185c30b176d12162428bbc8907120c5de448189022ef239ec2e702a91cee17b85108397072c5d941ad835a2ec20d3c1a7176101be001806e835306a45d841ab83562ec235fc2e10d7d0cde19b8bb8862b0c545db431386262eda187c30f176d1ce639f8bb08e6f1ce45d847358e822ec238ac8fb176d1c4639d8bb08e0f23f45db463b85f62e6a2fdc901176d0cfe19f8bb8866b) (q (ReplayFast.packedGroup 6 0x28ee4658868932b233c4ca4a2f91961e12516c27f0ffd071e0e38bb4945722c44b84a2985020e02297cbaf0bea14ba4edc9f504872d4458e41c78f5e19b203ac0d500ea034a0c2c1850486071a4e7cb510b2e2c72147c3d906c622d2060c75710fe0a3c16840bf817e01e406044c38b2a25820fcc4c309c507c66f18de503e207e4167449f855a127a45fc0e301ca2f22412c0e9059d205e5d886cf157a1c422e1c54d0b850aee15d8bb8815b02c405684b28daf1b5c434438d939e276c5e5432f871a373c5d98bb11b76077c1978dd71bd9101620288be8cc3101433043ed87da205a22cc40508b10ff61f683fc8f970e343e54453917a114a211c8bd084510f645e843c8fcb22f43f243b9871a0ee2194c38d065d0c161c68328800f0c141c688bd000d19961c683050cc90e76182838d117a0e7478c4303860a0e34181441b871a0c1420d4409871a0c1420442fd871a0c1417e443b871a0c1421d8e2a8fb3002c3ec47d780161f5a40dc405104916de20285b68f9310143e445d1880a1742377c6ef10352066377881888ab0fb422a445787da3dd422b4a278dde3e82512c6ef1f45287e33b867b059928764ed863a8f6f19dc33d8378847f05b40b882ca830305ec0be82ca818b1edc3dc8bb310c22ef4376823f059a1c5c0c0868c818703145ee80c294372edc016830e86272edc1a48033062528665708bbc85bf0b7c17282ca942f196c4b84a1182c21a4a507cb530dda1ffa502c3d9072d280e4288710940309d412649f1860a0e34204860f08361bfc6e749ef868a0d1c5e449ed9dd22ee47858f0d06963bc47698edc93d73c1c784834b13d33b4c34249dd8b6a1f1c15e89dc93cf1fe462c87f68f531ea45da49d995762aba3eac8431769002e1c687d513ce37344a289d90015279e1dc800a928b077c6dc46ef9f3610a47ce438d9afe3604377838d17691bbe08e8bb0880b1bbc5dc4305928a0c142fb8404928b2ec44f38305128a2ebc2fc840493cf2edc202803d06090fb67bc8f7707da278e1f48bae93bb409c1a949d9865e0ca2463c257118e1c3c5d849d782ca2682145cbb70bda1a7c14586f4939b059c4e4c4e90981270e3188570937f1bfc6dd404b8096009439f44f789ee13ac55441ed976a202437981ed0ff926e60b98175154d26be5a98a07163926b644688af0f09269e6af80e71ab925964b285a4934b0f641e648c991922eca46dcbb311fa1bb446d835a87cb2ec43bf870f07c9141e16686130dd6141a055c0b501560e424d0c0550055266e5c089fb163900ae015873e933330f43b04049804a012439f499789d61302435cbb5100e21aa4cacac30b3d15ee5d88acd0d9e15ea4c9cbb7158a1bd24c8c2a512e9262e37a828b0e0d26262fc85f50e7e261e0b28bb093032ec4387895492f72164428824b02b22ec210fc5af043e1e3a4bac2b7053525ae147827b12e10fa64ee83e9176d259e07483a7059d06e60de81b90d3125961448762828701140a1496184ae059c12548f991f21d5a1a8c351059d25762b0854292ab2ec43bd86c9073e30ec3a149518ef60b42447c88f0f09253e7dc8fc6929b378c0f48de486032ed4404864f0601252e5da884b100a1e621b7c55305f50c065da878b188a1e3a17ec30105fa0dba4a4c3d9116a2ee24a3c0390bea02fa47bc25711ee2ed24a2c40500720c124a1cedd1de11e566f187951bc9077e6f181df1bc925065d882cf0f6600c40d3462b8c561d6c5e548f397661b8c2d2822d0ee911fe5de847f182e120a444c5f3111222a2112cbb51762097447986c9044a1cd249fcbb10d921e5439a493d9f523ee249dcb0115fe2a9a47ec8fd1765235646a8738918f097412b88c69257106422848fb97661a3437688fa9253383470a492797661b843ba82251001248e5d986e10ffe08943ba492183e60b4248bc279049524465098910922b2b0c5534913976a1b244258652922322443c2490f84de09f4245490d84ba095c5d88ac3073d241e17782e905952416137824a92072ed440388f28f13378c3c48de4917b3a641588e9a87db3ddc1f68f788917122c45e41f592ee07d44b64901913a28ca47fc25b04aa2f2247ec6ed15c21a3447dc1990ee923a640288e891f330ec3a6486f900e21ba47bc6cf1761190612b8bb104ba19045da48f5810a194405f48f3976a097412b86530d922ec2476c6bf059923ae13c80d291d3202c5e548e79e8e3d72472c27902e6091a471c05710690ae615c829a8e6f2ec446a87368b4309d42d048e181f62f2246fc3d90785068e38881a30e69237655b8ac11795236e32e87f687cb0f9446acc4506e52326570868c918f2ec42f98ac30efe0dca462cfbb1f91230e1fc83c091830e8416748bf904a17442da87c708320af422848bd89122f2245dc2570c45082e10088871886082a45cc80905a122de17782e90d1d22d61e38c1d07851c26384870d05991cde39b873904ba05a412748a9976e17cc56188a78dea31842fd48a58c8e1262451c1690e712286404865b0ff921c65d78bb70be21bd443881bd187a18d244fc6430931226e1238bfd0499222e2f986f5111307041b945e78bce101a443c6e1100e1ffa442c23104321ffa441cbb10d92201c3cc4881976e2aec44e887f8e0e06e43ab487d89961a8243dcbb70bea2b3438344e389c6130243ccbaf13a6) (ReplayFast.packedGroup 6 0xe6e42c839a800f2164003439d90b20e725edcbbd16a6289a029c0530e7d2f662a3854b03b1031e5d78031018d2f5e02b898897ab17d45d84bd3975e274c2fa869a97a301644754a2d93fe2c52494ce430d821ba449445e1849617845164927924e310c4914bcf9bc61e746f24acb83462b2c39a4bcd977a1d8c639877089232f0c25f43519f863f14535849085ff3bf477f82ff06a12f1e3a18c3b0e692f16222811d823a2ed25e1c77d0f0211e25e0c00505a11d6e355875a897f11b445e865b097d2efe4bc875a9777178c2648bab814e11325d4c2630b5d1ce63bd873895b7197c3fd433f970a292a047c08f15a90cee5dc833f17ca0cea3dacab515b62ac23d8c7b10f6a0b325d3cefd0c623bfa5d2cbb909e6016419a4ba38dd61afa5d0c7a7135d142e5de84f30a151ab65d786ad0be21a62057c3f900aa1cfc05780d4973f2d1c40587fa90b339841318e5e860b21641828b9d1bad0c161828df0973b378c6f28dcf18063732248cfc309223f1227ac4f517712e6e5da8b250b5d2e6633d871c972f2ed43d78b270ca2047442285ae972b163446fc35f11bd2e460dd82d0971f0aac2214b8d879a0f841e98bc896e72ec442188168a172ef42b0850a934323442f3416b82d626825b7cbb900b20fe419a41d983ba07645e44b6d8c8a12625b5cbcb10162cb43c74b698d1e2bd43a54b679b7610845d88ded1bde077c6e683bc96cb095c2f0c5e104952d8e1ef8bb696bb0fe448380929687087c16844c5898a138a595cb530f4e21bc45c87fe962f2ecc1ad862689a724cc2694a27977a1bb45708762944b0dfc1c048bd88da0b44458897687b70f6c5e447df83fa2c5a3edc7df0fb638d471b8e2d18163882441caf50a9a1e420fec76103fa1a6a40cc20114011bbe4418bb488af115c377442388ae20621dfc3bf08450ee61dc8df090b30c146f946ef944a1bba220ca251f5d0ff61fe8f551ed910f621e88bd08823b9a42ac43d1dc513ee21e8ee087fb0ff451344559ee211520cdc5f7033513d627a8bbd15c213ec5d944f589ea2ee2131c855176a21641318bae90ab2ec442a8bb495d730245754a798c6e2caa4bac01512e9264609e8a788daf051436b422584ae0892479c8f31779082e3d4820a86bb0ba41ae899095f3274c5a14895828a2252361c6c3176923de48e8af884bb095c12e88f70e692ce612b825d11ee1c42506c413132125ee422897a930f211442c8851130e092a488c8cd122121de39188768db3164436c45cb940e28342e5469f8d3e2eda1bdc00d06f52b9e2aa8b388caf051c573402b80a600aa150c4250541124625584908c7f1e9431f86570931229e4538bb6861f0c3c5db43b785620eda043c085010d10863e584208927191432e849296b319741ad4af18f4a2bc25a6c27f04ea279a5a5c8d911ae0b325a4cac313152d1644e8abb0e0d133e26a84cf17912d0e3288b41913a2cd44a94b3f913a2eda59ecb51177919b65da865110a219b259dcf6f08a92cde2148a070a712cbe02b873e96570b341ad86e70f462c524bac7c312e92ca6268848908992c6e5db8ac30bea1c1a580c91d1601105620a899105952c662fa85f706192c5e4c582d0962b1b1c35f4a57977a295c458876c912b049c48d88b311292c4e4f783149623164429e4b0f966618ea585c8b111fa0b42579cb5b15e62ef2580c37915f12bf629c874115e91b0e36188070f0d2bee223844d023a136c388495d8402257257ccb27149f1e9c5274af795ce0b3257ac41d083e0b2a53bcbb514ee16ba579cb6116aa1e442084af18c8e2922577c0530c012bae45b81eb87f20f320f3cbb300b213ec25981eb03ce2f22573c13d02461e8c283487b913a21ea571c0d717c6036256ec6370c710fb61f68818958b233c5db402b82b600aa1aac355158a2f2256bc4090836183c0ef8dcc95ab035c5f280da95a73d64568ca271ed60ff2567c0590bad25463bf8950959708b41684ac99e9e0e9c7a840eb9abe03ac6ae4ac59dfa2b1477f4ac78c262ef244ac637112a1e121aaceff1dfa0d545dc435986aa0d645e44ac586b22ee2560cbc909ce0774259461591a21852532cbb302e6299255bc6830d02184a54ec72914162a9254ac9c1136d2a4607386a9175d2a363fe8c4b0ff504be5de848f025e11fa545c7a50cba227a540c6790c861e945244a7f82c2059416540c381862eba53dcae106b62a9253cc463114929de62c863c85e30bc45dc40d181a20b3a53ace210dd238a471f4a03976217d45014a7380ea1eca3dfc37911ae1e12287c65d0f7e143a537c92d12620b32524c9310cba1262150c36505420b5c4ba470d805a0c32206c0e301ca103423346c19c8a1b047108e288da31c342f484068b0b2ebc4e385f50ec112867e18fc50942181215dc2bb0b09090e24e8242823b04743688bb0892312442548bbd059e29a45244a67944a3eb2532c4ef0701211e4238acb0c75298e6088394826b04d423f4a5f8d061a041664a5b8556174a52ac65f12d929463dd8a4f96aa2c722e9c39917d20e4a2dfcbb30ba62ee45d9805109de0ce403585be809f013c2e04331908a194434d4085810a0cc2526c7af164e2c72525c7bb16a62c72524c00305a1291e5db82ad01b92916459878494870c741684a41964a2c7251fc65f113d28f65d981cf17c607422e9c0590ba5)))) (q (q (ReplayFast.packedGroup 6 0x2ec43bf85ef06e52e365da8a79059a2ecc3d186c71752188a3c8cdcd0f222eca191c651166a0c8a516c71f0dce28b24f5c68f0a6d257e32e8b6c8f230c0c3c8495b8cfe31ca490c3e913820f123a5c139023a1d2a488c5b70df22e5a3e7c9230cd2259449087f68f23183c4df89f08d433ba45dc8edf1de227aa291c52308d62eda34ec5f118d1148e34e8c1d090f11ac63084868797309c1e5402f86be00bc29184b9176a2ef450384bb11ee2ee45c08c72808f24744598910804b0094023452389d22ee2262cbbd18ee0b321e8cc5b1779087e33e85eb0d3508564b288b8805f0d7c5dc84bb042a00bc4ad895f09720fe40f584bd120a12dc25886a109da13143d4821f12be2d6c5de421f897612e41e08bbd17661bb45da84b7096212f427a821f166a27745c683d104c61f3c2f043d1976a246459e8bbd17661bb432889d3180620244038c651865087e25d84b90782246432c8bbd17661bb45da89d3096e12c425e84f5043e098c1258b4d07a22be44ee8522843f2ed41e08919167a2ef45d986ed0ca2274c3798a77043e04746328791171a30ca291c3d70a4530ce34d86990cfa26ac30984bf144e06540dd88b306b61dca59ec6791515257e2748bb892b712dc25c8c30899b1cfc23843d18cba2ef45ad895f12b6289c54b86130cfa26da192c321064a117c171807504fe2c2a18aca6905a109b6129826d049500be59e8207096212ec25e831508e200bc5dc431587a22cf418a84ef17710c565d9831509d22ee218ac31517710f4625d8b3d040e12c425e83d108e200bc5dc43d1842a2cf45da8651096e12c425d84bd097213d42668bb8865b04744704315977a12dc25884bb097a12e4017868f05360ae419683c116b619e433e8c3281e72edc1e88bc9062a03cc1e6490584a62412619c613144d30562a285570a8113365db86a1098a27242768bb3177a1bb4017868f05360ae418f8315099a2d6c1318bcd0496277413783d0805f2edc017873f064a0c423f6c7f10fda1d8a5cbc5b5057a24aa3c8c545089e03f43c84b3d897212dc61847c78f8e0af229fc545089e03f429f4a9b89da27ba4e7c5450ab214fa4cbc5450a922f22121c555166a111210ac4b1096e08545cb89cf132e247433b867b17062ed43d78243177a13a45dc49cf8aaa2c8c2224997842a2ed448e89cf108a1ebc5c1883d164e12dc25884bb097a12e44cb88611765273e59387af139d265e62689971679273e5c184b7096212ec25e84b915361c8c39587291766273c6254b3d967a2c7256bcc33182927c66198d2715ad1b2e6198d2713e1101661d840486c70d8c36547f586c61fd22ecc3630bb1001e6938c33000d19966938c330cc90c0e69383028837349c619841a85fb349c17e460f9866183a21dcc331a4e10ea3eccc330fb1002e619800b1c0e387a2dacc3b0b690af661d82bc99030d8c78e4c7f9866381263ecc331c0531ee1b18f1e98e3305c5db8c710629305e4e985f90d35133618a83e9176e133460b8310953f2a8c54f883c98c719444228c6303421a6a631cbb7108a1c04631869c98ef184c375876298cb2ef42f885eb05a2184c4b24c0386662f1210acc6518062ed43288bb9176a1e8442284b7096212ec25e84b90d4227245d98bbd0e4621845ad821511422c2c5138a971416287c41e4047808e1cfa603c541180e14e2639c3f9078131c61f48c1698df0fe41e04c0398060d7a636cbbd0dc608c41f84c6b977a1b8c52c83f098d31abc34c4b1387a22c4a601c4b9180531965dc84bd097212dc25d84b113922ef450486a1176622cc62d48b9900e22e2014c02f0051318e60e8c6187d20c3262fc1170e95316e5ad8a26978b1e3c3cc855517893166017805298a704742d74c51970e19fc41e48e188922384082c445020a1122266cbb707ba13324eec5450a8203f4226439d98660d8c6938ee907391f2661d87c913b931362148a071897265c5de4c499c82383430d4c47940e1bf2337c66f077d311660c830a80cf2aec4fd8aa680bb0174033860281a3023403480d0987f17cc1684129976e233c31c41138252044c3a54c3d976e13641854c3ba01e2d8480843639e260d8c78a47d7986638143eb46c19c5e1b02235c487187211aa61bc3f901251a265db8689037a319c3a64c358e4e057c5d947c5822e1f12619cdf90f5237ea618c54d06be14e22e1c58d06be170a5facbf50a6d30be03382ce985b0f746064c2786420c52611ca671f751c361f3870c80cb2b0c0324c218e461bf22f1c2ad0bc5307e339845298370ab460d4c1d8bee00f45d84c1b8a9a113260bc03d0d35305669386ff176207c40758ad6982709d444d4c118f6604640d44c0f87f20f12606c3f9079110266938d4f134e10224b7c97118de25ba3c2c2cd14de1e12605c9c707d20f2a5f7cd2717dd301627d8ef49807153420b85c3180e1502517c92d145d2ffe1ec83c697ef233446982cc97eb30a429e4bf38f561eb41664bef9a9e0bf25f6cbbd0dda2b844b24aad955a31a45554beb95c227cc555482184c6208412441118f8604425f2c7290d7d0fc62e48c650b490f6e1f883d307890f461e883da97c70b3c1558512818f2ebc07080c697c319f438e4bdf8a6a14ac1244b438de62d0a42cc117088901f61c8807d07310efe42c83be88a72164229440b90b2102a3f0c8590fc1) (q (ReplayFast.packedGroup 6 0x43425884b70346155425c84bd005e2ebc5da8b35089a03ec5d9870f177a12ec27a827f0216047c0858555176a2cd422680fb0f52119208fc11f021615545da8b35089a03ec1008464823f11945ad88a107b5043612384c3049e125c3d48263023e1bb436e87990242202422d84af044a001453484ad021a277427e80af08e1089608e8bb30e1e14744a88ac303360cf20d1c1a309de2ee20d1cbbd005e2ebc25b84b1097a12e427a8bb30e1e0ecc27186ed044a2a0c4f9846f176a0c040d1824f12c2098c481851d029a2ef45ad846d116218fc4b784490fd211d20d1c3b306022ed41128a8317662ef4271870f034613d41d188fb064a0b4223ac11d0f3111be5de822515062ecc27183b30e1e068c27a827f074623ec5da830105a20c965d98bbd0dda1dd43c0877d0a0e11bc4f0847508f2214c31d42259766146c27183b3034600bc5d784b1097613d44ca8bb7013a0c0429f827f097a093c481825504b62ecc5de86ed0e1e12dc25c84f516b608943b18abd17720c9454d8545177514fe5d98bbd0e1e0e8c196451b897a12e41008275048d138e0178baf09762e521edcbb3177a1bb41d188fb12920b4428d844d16b618fa1d9cbb30e1e068c0ff8bbd005e2ebc25b84b1097612f425c84f50f52091c13f810b07661bb4464877500b61df43c083db150627cc5da87a50c26058c5dc84e304922084137869304b61c4408e853f11c222fc17a83f501b2197c5a68b57168e11d431d85ba87b72ecc38784f5097a12e43d4824704fe2ef4376877507660e8c0d18bb50f461e945a58ab10e661cc453b864f0b510ece0178baf09762e520d1c02f175e12dc2588a970766068c5ba8b7d07b62ed42fb8555166a2cb4121844d023a19ac2778bb88cd7252c5d9861d897a2ef437680fb09ea0fc45dc84a714c213b45e5824f05ea23fa2fbc5f7097a00bc5d784b907b60ecc1808a97150e2a8427a82248bef13bc5dc451d97662544168873703261dca112cbbd17661bb45da8b5b12ca254412789610e6e1dcc112819305a10f6e28e827f07662a5c5508bbd09ea0e8c13a832d976617dc5de41a387662a5c5438aa1005e2ebc25b84b1097a2ed430e824f0986098c12d825503462cd46208c0310120cb42778bb8834700bc5d784bd0c3a093c12a825b04c6130c1d98a97150e2a845de84b10976068c180832d09de2ee2196cbbd096e12c425d84b909ea2ecc3768b5b07e225945dc8acb09da0f6c196461d897212f40178baf176a0ecc54b8aa1177a12dc25884bb09ea09fc085851d17660e8c30e8555166a113407d8465040217da30ecbbd04fe13d455083b30a3a0e8c54b83010b5117de2d5865b0b5111965da824908ca03f447f83db177116a65de8b5b17662c2c51345238f461e9416643b38a4626a425e87a90972091c13f8aa1177a13d41d985068a4700bc5d784bb1729141e5ad83a311f612fa0d1c263176a1b3c59c877f034617dc327833d1082240219ecbb707ba0c320ffc33d03fe2ef45038bb5164e2d4458e433d8f4e2ed20ffc02f175e12ec5c08b94838f2ed459a866a805f00bc2748bb8805f00bc5d984ef177100be25884b7005e07fc5d8833d0a461c3c5de8bb50ca213d40e387a9178a1ee45ad86ed0c7e22e430e85ef023a2a0c2228a270a3622cc2d486790cfa141a0e3c4b7038e12e4618463f977a22c43a145a9897612e41e083f91771148e5d88bb50ca21dfa28ec4ef17710fa61f489d3184e24820e3c1ff005e2ec425b84b1097612e45da865110a2148c0e3851d12b62ee2291c52309d22ee2291c4b9176a00bc5d88851096e12c42d487a70a4623922d4c02f17622ecc38781ff097224745da8b2710a2194425b84b1097a13d431f85a9048e1ea4291c66d0e06148a2d4cbbd16a22ecc503827f04ea2f6c46488fb097e22cc0b789690b5216b228ecbb510a21ebc381851d088918f6457888e8a47147c22245178f7a121e37386be842b2ec42fa8ac3043507fe10a802f176212dc25884bb09ea1fc45d9870f176a19444288b2703fe13a45dc41ff977a18fc5038b51090e1534222811d0c3a145c31e8bed176e0b4417181ff01ba0f9c29147f189de2ee23dcc44d08921554629421586be085425d84b911862ee23a1ca690ee118fe5d8870f176a0e7c3648a8318da18f2243cbb10e1e2ef45da8651157a1b3c4f9881706e218f428b8bed163217dc4a88bb707ba07fc24345e997621dec36487428b3f25fc50b43198f72257a10ac02f176208544288bb4842b246401783190f522ed432884b1096e300c4058805176212dc25884bb097a12e427a8a8b07662ecc3878bb913922ef432b86ed16b62d2c2cf8a87152e17bc10a459f97621c3c4e089b713c2277c46e8b0f0b3e2f0c30985e906e512465c3886110790ece2778bb8863300bc5d8831910a22ed218cc9190fe215345ad802f17622ed4328877f0c7e2ecc3878319138212dc25884bb097214e4222811d14ee18745998b2d07662a1c1b8839f09211fc65de84e917710ece5d889b707662f0c58c87428eff1dfc5da463f89de2ee218cc02f176212dc25884bb097a12e427a8a9915462a2446c8bb909de27245d98bbd0bde1bb418c8bb909de2ecc46b88d9172d0c665da86510cae0e7c5a583190f4a18fc5e28b6d05a21fc44b24b9792322ed45458a788eff2cd43678a768bdf) (ReplayFast.packedGroup 6 0x4245d884f5063e114c5da431f8b222ef40848a07176e101429a8bb5063e158c35a4405976a04245d884f5106a1012229cbbd140e0c7c38f44058b222ef45038b5117661bb441087a712ca226c13f88db16550c7e5c088f682132ed418f8591177a219c5d98bb1106a2d6c376840508a6081c08444538b2210a46184109977a27cc21484f50211101612b8b5b05a605943098363049d0efe1ad824f06c719745a641098a9a11842e587c9021203f42b480fb0ad6140427f431f976a164443389491c962fbc5b38c7d176220d46dd8329060a31fc70d8e211c5a24a472b840b176637341de8bbd1a9e17dc25e8e53077e21543748baf0fae1f6c1cd843d16b61644461886713e63e9c50484291ffa3cec7da86d51fa22ee459e861306b60b4c33e82431dd2167c77a87eb13da31ec3fa880f1202081c45b868f1c1611c414d861b063e19cc77e84530d42320479a8f471eba108c40e84051f923eec53384551eb23d0c7988363118a27a24a4c949040e08245ae8bb8929310a4480492b96b622e42368a2a92031644618459f9f8a177451a859e90cf2ec427a8867117923862c88207116e11c41e048bd976a2ecc5de8bb90d7e2d6c513859111ba2ecc5de86ed16b6226c43b88bc90cf230c5d884f511c22ed438fcbb90b2224044958bb310422ef43768b5b10ce1c7c45e492b9136081c1048b5c92032ebc3288bb3177a1bb45dc83f916b616445458901117a226c1038209116e0f041b4847114fe01544c38c170e7d11be40e846e92232fdc08f82cc92031c7c5fb811f06b5215e4e98abf10ad23fe2368af891c32ed45d98bbd0dda2ee45ad8a27119e047c2c88baf0ca22cf41ad8a7b117a26d444d88b711ba059402a8987182e1cfa46ec8b70412081c238868f15ea0ae2447c54d180e223c22248c3918610a45dc8bb7118b16441af83d515d630c2461cbb111862edc2c883dd17721afc1fc82d9079a0dac1b48a7f0d21230e5d98bbd0dda13d45db8bb3177a2ec446184f5177a16445ad8bb5176e2ee45d88bbd0ec622cc5d78bb3167a0d6c45e889b040e082428a835f07aa07aa461c59116b620845dc83f90d6a0dac1b48a7f00522ed4347889b169a2d6445ec763177a09fc5a688fd11e6196c4b488bc915f09d4100889a90af215c587488f822e118241ac5911069219e13f8b4d0cba1ac222cc5d108b22442429c8b90ff520d61008c1290432ef45ad88b31412289a40bc6ed13cd18de31b861c835306ac5ee81a8865f0cbc63e47f19e12320231bcabb0e521cac5fb86368fd31a045a544918e4612423e7c6e91c7d083e10789528df30f541e4450796e22afc42b8a1c885716d428343539abe03c46ae42bd8b6e11642da86f908560af41a947c9889a2fc4223475989f2139c5f388bf0bad098626b854904c10f8613c825084c30f8413082fa8e5f107c57a890710691b7607180e50dba119a396c8bf01a9035e32f846701ad1ace30986fa89872ef45d9872310c21bb426146b1859a05bc58b4403976a194435886b316d62ed2108cbb102b21e643fe811d04220ed43ac872d08061cba3e2c2e705fd1ef645c86ad11d11dfe32f80d88e8729fc124420382ae080a39ec28101a51cde100859117e912a6254844c8e67045c165425384a60942381caf518611b9e33c867d17190ece3d183b28c1f112461484428bef34e46dd85f70c1e001456b46dd8232238231bc6370b751afe17789d68cdb0d6c37d466b9cae102a19ecbb7006e0cf231dcded18f90c6e18d830c8c3b2aa463a8aa48bef34e45d78dbb1762183c4f887890cc516762ce8de48bc33c1c640431b86360c2a2e7c3bd0c1d16ee5558c57155d14fe55d89f3095e315c5554107820e1cf228ec60f1c2d146e307861a818b03145524507925613f622c86f90579138e2e78b1c897b385c25e44b194ce3ff425844c397661f3c5de44bd9c4229d47148c4889772c8c58e44b99ca60efa25bc60f1c2e38a2258cfbb1f9217443e444af93e62762256cbb705b22c4a23ac81d14ce11be462840488cb107c57a82df18b1116e25484ab059d0f6e2f886f4814f029c2778bb887671bac58a432d8c261692192c27101a9080e10187c486032c9c5d040a7814e2ecc18088610f522ecc3918bbd09ea080449385ab119223ec5ad865f00b612fc200823701a50c065de80a7176a04342e142438c0e2682112c9bd119e26da0ffcb33165a2f2a003c007073a0d8c0d1c34b1da504365038b8316a22932053c0a709de2ee2053cbb3177a1bb425d802f175e029c5d88257096e12c425e84b909ea2d6c0d182250f522ed412785e104fe2d34403865f0cba04345dc89d70d1e000446d8b17117212fc02d80050c7e100422481ff01b1089625e84b9049107fe08c8466834712f425c8b6482431a141b1411f91222912086cbbd176616ac32e8b5b0dda27cc5e6832d11660d6a053c0a709de2ee2053c1a30aaa00bc5d784b70962029c08f80a717661c3c0d18bbd09ea043208fcbb516662cd459682431882113408e84bd0972091c3d4894b17662ef43768bb50e1e13d408f8b5b10ce18fc30e8a83049e258413186dd0f32202428e411f97661bb43ba8bc30a0d043613f8bb3176a2ccc59686ed0a0e2f0c3ba40a79766068c2aa81ff177a00bc5d784b7096212ec25e84b909ea2ed459a82431882113408e80a701f6))) (q (ReplayFast.packedGroup 6 0x2ed40148bb90306042c5c385990565013e070804e821700a45d98723177a0a6c50389f3141610a45dc803d03062ec427a833d0c262fdc16983311552136c085888f0b21042e5d98723177a13d41da8b5b0f422184346865f0cb6248c2c8805b07f20b4413080d301b2001408586dc867b00a408d87ad0cba264214dc029053616645c38bb903060aca198c6070bcd0cae5de8b5b08090a6e27a8029007a1bec41984f5177a00a401e86fb0e560a6c5da831b8cba2642159c35f07b222d214dc7290e5624420c1c03d00522ef427a8baf030619dc33d861312221ca441d86fa84472d74102835f16ba22d4048838b0e81060e5de8183005200f45d789d30632184c2f580f31769060e0148183106e088a136cbaf13a603cc2f58bf2844700f427a802904da16ec55a8183170e16645bf8b7717720a6c195822305660c6c5da42b384462ad45de8b5b0dd625945da8bbd0dd62d6c09e8b7f16ee2ebc4e9865101e61ef41598c64865700a41368bbd007a047c5d789d306320b342f580f317690c6e5d789d30ca203cc38085f111e211b44a98b2d0c3e0fe42e0832b01250ace32d80fa853700a4413818284db00f40c1826c84472ef436f83f104462f92136c59906be19620c1c03d00522ef427a818304da2ed20c1cbb5175e274c422865101e617ac0c18a9d06322442136cbaf13a621143288183119a1bec18c868684230acc14d40c588ce035201ecbb917622edc26c803d006e0f7418d403d818a2ee41088bbd13e62824505842900522ebc50f8bb705b22ed45d78651108a2ec426c8bbd09ea2d6c3d08a8b18061ee4343880704da31444e087e702b218fc01e432185ca0cc2188c65d1149056e0ad8157059508465db8bb904222ec401b83dd09b20c6a151c2d907ba30b46128c0e842300a427a82a3042220ec41c8aa4842313d401482a30b760c445c385931772136c1084311976a00a427a82a3154a2ee42dd84db018a2ec45db82d9175e21143288311064230d45de84f516b62a2c34388b30c7a1d8c372803d13820cf201ecbb717622ebc422865106220d0c34d8c63007a0b441718c1108bd0cc60ad8c5886230c445d742a3976a0a8c5db8bb905b20fe4198426d976e0b6413642a3975e00a44228651176e2ec45c389b3133a235c34d803d05462bc434342a385460f521dacb5b10c2205a1d5c8610f4220f219ec3df0b622482062cbb1067a0312188cc7106210cce71f866e86630d7c37c42c99e763d0a108cbb705b20f2a062cbaf005203145db867f0b221bdc18640c5977a08445db8a07085203141008591186108465da8bb304220b22186c35f07550b265db86f7177209b62c883f9012508465d780290e462edc5d88b87138203cc01e82a307a9042640982d081e70cc45d740c589ea00a45d78bb3177a1c8c43088c910422d6c5d88591018a282c5da84d90ca2211450f8baf0632184c0b1869b17720b641f440c5977a2ecc391886111fa130c41b80c480532ec401488bb021100a65d88835177a2d6c0148baf176204240ac84f50b2203cc2148bb50ca209e4123897b0f52081c1088baf177a03cc01489d3176204245da865104f216444bd818302b2091c4d58bb90412081c2c88b5c842309b432e82110c26201c37282d30f0e1a3c23882230ee20aec164829a85bf1d34633871485930ba45dc4183975e2a2c34d85eb0c2503ce2c88baf00522ec40848159177a13d45da865104f2091c4bd87a901e6060c10888070dca1e1c11183f084232d6c1088bb884db1ea45d7859104f225ec3288b5b063a2ee4108cbaf13a60fe4567869d097d060e3d48bb5177a2d6c1868183177a2d6c3f9845283070c745da89ab04220c3416487a9175e19442c88bbd16b609b407d87870f1e0ccc488811d076a2c9c599818305bd114e4b48762861b1004186865f17a22ee2186cbbd16b61ea4437826d0ff908464d587a9175e2ed43288591177a2d6c09e811b038a0c7413687fd0f0e1e3c19982c9023a0ed45938b3304220b7e28186fb17262e2a136c401175e2ef413685f1125509b65d7865113a61a6413686af159e2ee2136c92b177903ce5d78bb50ca22ef45ad89d315161a6c2f885eb1222051c36180f3097d03ee37587a30ff503ce5de8b5b0be217ac48884c50dd61e8c458896910a500a65d8810911762ebc5d88bb7177a00a45da865113e6136450384290b2204240ac82790c46091c4bd826d04b21ea410382090f720b7c07d8c5908e2277407984f917710a8e5db84f5154a1364178830c80532ed408480290b222edc5d8815904f2091c103820905be316423886b507f22ee2014c2a3175e19445de8b5b0b222edc5d8810902b213d44d484d904f2091c4bd87a904122ee4232802911ba12f460143cb86be0f541e542a3975e19445de8b5b0b222edc5d8810902b213d426c845304f2091c4bd87a9040e082416f846518b2300c238868f0d6a0a8c20082bb097b1fb44b6445397622edc27a810909b216440ac826d11ee2ebc328845304f2188c123897b04b21ea4103820905be119462c87b908e203ec4ee80f309f22ee2229cb35175e19442c88159177a270459e8279048e25ec3d48a7706661b1c405880516962abc44a8ab315721b9c23c89b6863f19e433e82cc82132ec427a8109063e2ef450388bc867b2edc37b84d90679101647985a8863f) (q (ReplayFast.packedGroup 6 0x1e8442649158e3224520e3c1c71769268655d86388b9f37345d98bb11b721bfc2e7499d81b6035432f840116aa24bc4b6499b8b262e0429c4985930a26345e54135977a158409a492b93e624aa4cacb6116aa14da4c8c8931489219e233840d10cd0cee5db8bb906760d0c04e497d95c2281c4ca4885977a2214167443b887612e24bcca5501b525d67ad8ad08fab02143ea85ae92bf1ebc5204617854a1112035c06b0c2d25565d987b3059e04b451e494f8106030a4a6c0a1059d252e04080c281bb01f406e4909964a24bc4ed488f98320cda2e6cbb7113a2edc55d85cc8adb164c2b6878f98f22a9a1c1c88f12120e0a0d9cbb50f1e06cc5a1494982b230d45d9892b95c22ab2494c2cb0a2a248e11f8b2e9223298c1c9490b9c2a38bc49444ff84ae13fa03cc07301b2023403c839280e701cc03b839292030bc4467809291f327545b148f38596015403a47cf85e20b640338bb688772fbc3e58dd70c76385c21d87cf176923c65d8870b12a923b61ec81ea91bb1eb424c48d1957a2a9a464c3f917a1231632f89728e7b024439e41a983522ec2326c2ab0f6519165d7864d0c890d5e1ab873a87c70f8c4f141f19bc637940f88bb10dfe2ecc4a681e29187197c06944d7908a2ed2145c28b05a10dbe02c827907f203520f4c1e906e509c626b836e81db18cc245804d04e203b406a48bd85da0f4a452c4cb1399224615d847a888f0bb4223488f91d2242c1c1453b8ac214ea442c63310cf0ad42424645975e274c2fa86988b0b19145e9425f8bea0dca109cbb713a617d4109889104bd084e33b88490e26287c109871084bf097c38341ab88c606aa223c867110a2ebc424867f02e61c645d789c1082e13bc2c7887d0982136c2648ac50b09027e051809f0c1d02964478447014a027c0ea489597561112447c0a901460752445c49d174522161af858d07f2269243dc39f127e12ca433c58d06be0fe41e0456b84f215aa429c339017a0cd23afc27f0ebd209e2388786902f0f7423881ea90030a0c00441c78c8e071a3fcc8430d9e1cd23fac88b176d128e25182cc8fc304743f047f392a21de22c2cbaf176e2f4c2fa85850c9a086c1b9898b172118664be86188fdb2edc4e9887b176d1f9e15d8b6e8ce71b243394697891612020f1c1e3059d18664bc846d0be61862251cbb711a21a5a08ac115024a128a3f2c68115e11f8639a878303a91f5e5de8fb70b72253a3e2c0a3015228f23dfc8f9176d1d7e09c875f07011e4e3c986aa8c3318641b947bd8ff231743fd4341893a2912062c0a10189033615d896c817702ec0668340811f037c0474541891615023d1cbbd025a123c23f433b8176033419d478787f20f023b0cbb70bea2b0c5fb8706880b38fc20246b38d0e1aca3acc155059d1b362148aa48b931dbc62785c88cdf052c366866e8e8720e441d8aa48bcf2ebc33d85e68e5b2e0c580471f8be21d82204cbaf1a76102238bc7a91135029e78584528053029c0144665976a19943748c1e8e2b2cfc38346d7977a281c36b470d97662ef437688fb03e71fdc0f987fe8df3082444d46d7977a2d4c5d986ed0b5a283c47d81f383e61b5a35ac3f90d691bde00288b885ff0bfc1718ba68dcf09fc44d46df9c2a29d236ec8610e461b0a36bc5a512ca221416846c7919e2e1c55446c3908a31421f0c68f07c11a8643087a10c0d1a767ac8454840b1f145d3407b840a01ea303c6e1100e181a346c71711d91a2662188008ce71e8445c87988cdf1e8445c87e288a31bb44b244198832114231ec6e30ee1182e4588bcc8c0f200462188868bef29d425c45e7975e274c2f580f28b97193c32d86748b7730ac29c45b585b207aa191cbb50f56211419143e184ae05641f045b185fa0ef22d4cf0b0815167e1b4836b0e8511f6238847c8b3b02443a0456b8d1e1ae2281ced30a05158e7a48f5c8a830aec31045038ce21fc47748684857b3f1c15e43198cee0c62280c59d1bc513fe53f824e89872d544cd44bd88e21ad2057c2ef015d128e00b801316d104461038013022110f609381450f7d0e6e1cd843c88d71f843f2446587361f9220cc5b50831114e63d87f4882731ec79a440b98f63cca1dcc3b918fd0c161828c7e880b396420543f19bde31f21efc7c915f5087e10f8bae87a719fc61b43cb8e1a2eda1d9cc17175d0ec60088974875f049c36b426584c60992101c41f040509862bf826086bb27e41d9433d8f4628b2192c46b175d0a6e4688be0837f0fc45de41a183421a220cdc11d0335060e209835c8217016c5d6860a81fb016c1d7403d823a0ec2014c4f5177a00a401e80fd0216060c5dc82b30b2106ae309891082172e1c4678ab70d061a0454e8910820b0d7c5ff40fd976a00a45de829b140e27cc0c181050b322e1c5dc810b0356184c1698bb104c2139c27c8be708520fe407e836b06d211c40ab811716d206fc09280d501c6039445f83cb08cd03f61fc8261116a0f4c18d85450f9203f42a0431b917e0c945e441b39216242447441ab8f5a0c6a082cbb51772042c27384f917ce2ef414d8a0713e628245058429005200f40c18bb109ea1e842c8826107f20cf418d86870c26095c55482d309b60f7c2388157022e06ac08281b30e590fa63438bf715510f7e1fc89dd0eb10f2e4cb84a30f910c6e08d831a867b234c18d8bf68217) (ReplayFast.packedGroup 6 0x8c00e854d13e1251e208895c92270bb416c8bb7170623e65038c2083f707ec3c18bb08edb2ef43b68c790ee123d65db85f516911f7e5db88cf17622edc56187de91df38b472148a986be15340c18a6884bf2b0c12f48a7919e26823efcbaf176e271c2fa82150cde1f7a3f9ca2712a91c2e38587f2838307043bc48a390b620f2203c2ed080d1a9632886a48283050409d4469885204e4234876c895f233c25746e58dca2ef2434c12b03ae0742028c05103b60752192c8450649212e5dc82b717490a7614e8bb290272ec43f6c8490fd9121e2438bb08fdb1c6462847e385a222e432d88028f7f2a0434386c28dcb1b945de8a5913e61db23cfcbb300b22ecc099829d89e60e02108c29d042119063208bbc8f330b3430a8a888f272fdc553440785e20b64203478b89f200223b5c13903a11c5602d84f50ed60e02388caa50a9e13d41c04709919e2aec3c7435d8e520d72351c4f5144919564c28f508c832b84635454f8e462b84552450993a6153a192c64b064912a656686cf1405129633782d089372b0c55040a9976e0f9c01b879e814702a405181d0892b2ecc0ed8a2a890f17d4388445b8f660a7e14f821088a314243c9440d8bd62d12203c53f176d0b0e46c84068583103424a849b117d0a9e158811d14421a8a14ac54d08b60a542bc8119059d0a5615584a8851311445de41bd837a0b4212ec8cf00cd08ce384848684633cbc10285e0841f2d845a88bf4838f1044245844a82131e9c5db81090b222ee41fc890082132edc59287ed175e083c47c89d11396071c5db820f137a272c4e888f9164a24743f68baf0586227436789fb146623bc153810903822ee41c189fb123a1b3c59282310d9e212c3cc423197960b0458e8b830b3222d4320836b06d214d45ef8a351145042644e86cf14660a9c148810904621b3c327878a84630b4453889130ca9071e45388a9052a2c9448e8baf0586227436789fb14660b142528231007227ec48e86cf0466204c11a82d1051221a412e81c70d29097612e88f5173512965e58a6d11710a5601c86cf0c8223d43c54109854e0a44162823102121952107cb25123a2edc3f682c3113a1b3c4fd8a3311021c543df8291052a08c4168864f041d0a5644e8b250d9e27ec519891d052a02145d783d90c82251a161c9fb16f62d3c58e4295854e254c3f182c3052a12922bdcbb10bea15ea48fcbb1187e235231eca6b0c79172e45c846d0b960b422dfc5bf1771237634388390c8e247c32e88dc823f282408f4aa1919e2a6254ec27f04f223f254dc0a9185d1fd601687f483a32ecc0e88be703a52a6638c8b870f1d235e46b8695153223643c748d79412235c5574a998d2a184c55645c98b922ef236fc201176a382c36f42fb84b60bea46acbb10e1e254446a486d8e0a000c436424b84fe21841254a97840e317a1b3cb6116aa0d9a544ca6f0db9249e45c8bb491f72ecc2d5865b16b61bb449388fb05a221044588a52950f2d6c3864a7b90b20b2a53bc65f13cd25261ec894894eb01fc04587408aeb15d44f44a698d1e16ea531ca6305da2ee2531c58f14822ee2530c13913cd1ffe3758ba30fa61ffa0d7c1d7023206ba29dc54d082214ea097cbbd0ac21044097425d957a09721d1cbb315c20e8a51aca7f0d25286610c82d093f3098c12b821a93ef23043fd44bb96aa12ea2ddc5bb0a7912ee48e89fb097527c620889e9859e18cc51a49e3827204dc3fb43078bf20c1c3a6499197060de448a444386be23b2067c0cf01d2110a4a7c28100b207524a4cbaf08ce253c1674757976e27a43ab4939983a2eda491cbb10232075c0d4404980920b2a2e7cbef0b9d1b2e36589f1176112463dd8490923717d442486a49117098c422824887730ee46f18305065236ec6dc8c011bc915a65de8b5f0ad1137626d84dc807f2ebc5db85f9007d186630c8bb08c6318c45db481785b2205a3fac011124510ee091888a8837106c21d466f8fea2ec2109c21317610d060a9866e828b05141a0459f984a167a261c92f0985238e0a389f88237046c4f148c3882e10a42088a1900c91f3e17687ce8dbb27dc4c8411582ce2522007c00f02290c4648f83108bab1e8436e411f9236047a086c91d021914de27a8ae886cf175429b407b86ce01ea344c6890ffd230613f88c285e70bbc471416b85e605aa283cb210a0d0c6648f83188223003c088443d927210f2436c8c11e9d11ee011801f03e102e656c886c816702cc05c847a8d6f1ecc0d444e38d6e138a2decac30e1e16f222ac4551eb23d6c3c8c6d51e4e1b4a2e7c7910b9d29561318849049910565038379177a0b4c20a4a4d85621f22479c3f911e512165de848517f21202520c41710f9171e5d88ac30bea171a4fccbb10d2a2b0c4fc479d8f3a0dca51ec3d7079e122a51ac2ab0f9128b622d8b8f059d23067a88ac911811ee604280830c661ee2379c6f3176928765dc82ed143928ae02884b2944f2ecc13c8666943b13bc5b749f98d8a280a2cac59513f1285e1fc805900e92296207859505da22924fcc2ed18dd27b61ec8081072127a661c85fa8de7192c37941e983b607a24f1c8d30d0e2e62318c2d10c620f6a4eac9d517791e3e3c78aa893bb1d7c4edcbfb039527661ec8c0c911f2ee42798059111e2e924ebc68f11c901ee040807a93ab0ad428549a591d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba447741ad970a210c3d081ad00250276154809c8467002c70d87da835f13640d7402386f208ca00ec021004600745b08b5b11090c6e16c82ed09362eda030c061059d0a4e5d88bb7175e01a42e388f505a10a165e38bb083630fe403d401380262ee20d4c7c917aa0f7a0c2cbb900271644009417986fe13d45d981cb17f61a8a0abcbb304fe04e44ee40478406241a009c83900262ebc1e98013175e19fc1fc86770cf612745a882f105da244c17782e905b22ecc5db8b830a9a016413c86fb00ce2a9c0698adf09b62afc32f8047059a0b8416580910dd620bc2b940cf8556033c1c940478cbe0bc41768b8305b22edc48a8bb1017222cc499804709a629144b882930bca0ac41af89e50dbe0a14048806d0726292c4c68985107e2b9a009c0130b1a2ee41768442822f119c04c401380262ee207bcbb7055a0d7c06e409981aa10044bc40139072004a015c28307fe1e2a009c02b1706281c04c8013140e2e0c5a88abb176e0a8c497895f1769026655382f10fd20fe407b83d88027281c5c1802b013205e4009811700560bc43f483f901ee0f6208bcaa70a9a045c52f8001116610f402c8bb109b6153415882f30e5e29ea08bc1790132004c26d805917621cbc25e82b302ae045c326852d18be06a40d88a16813300ac5c18a070e320cfc04c871900562e0c5038b5111a206144af8bb481332b8438c802b1706281c04c84db154e1fa41518375176d02665038b8300561c6419f854d1706281c00980990a5214c420f831b0f0e126c5598bb6813313d4015817900b22e0c503801306760bc448a8bb70546145452f88b3087a0ac4222827901310cee0158179078a13d402c86810d062d2c52f849b028a22cc19d82b1112a119c13c899c878b0fe407b83d886eb0bc424d83f901ee0f6219fc6fb154a2edc3f482a286370bc428a81cd922a2eda015c1791706281c0098123027a0b843e0872906362a9c26d802b021a2ed2015c4bd0a9a2ed4484802b05c2241a015c1cd05c200ac1ba41cd9762264419f81cd17d2020c57a8a4686eb0b2c57a8617023a2e8a19fcb8313221aec0e6846086370b84009831b13660a8a18dcbb7119e12f217bc65f0dd61fda0e6cbb7055a0f2a0bccb83140e2ecc2a78c21176e26cc151415d8b220aca07bc3c90a560f1203dc0590e79004e5da81cd0b2210040828bb916a224bc03d87bb0a9a281c19f8683093e0dd45c182d51212105c0ae8b830802041403d8417140e24bc19f8b21163e04345dc854d01020034009846111660514158839107260fac07b83e7176e05e400a800d0d1d05e61bd85430cbe2a24081885912e22ecc17b8a95074213bc02c817906360a0c062415d8d0e297c375843b02ba1f4c56d41cd80f60034009849f06ea281c23082d516a2073432f837b0a66147c5da810d087e1a0c497833f0aca2ee40ae8a5f028a0ac44f6443f8b220acc5dc41cd8b2210fc03d81cd17662d4424f8375125e25b415d8a1c887f0acc5dc415d8f76281c394843b0cae1ffc08e8bb104fe21842658ad51766111422580df02ba0aac54d843e893f2e0c5038081001a004c230859105aa2d4417888df125e233c5a58bb70f820f9c58e849f17690dd61ba810d17690dd603d87bb140e0b545a888a30d0624bc19f8375001a004c230854d056227b21bac1450d0e0b341ba843b17720dfc5da83f90dd61ffc3e989f6914716441598bb885bf0b7c5db46bb922a2edc1f386ba90b327844ef8479107f216c4d2464d9762045c0ab88590c9a06a22bfc57f07ae0f1a3f8c13918bd1b7e177890715ea2162255c9ad1171123e3e284ab091e13d42e44565970a2ed43dd89088013159400446c584ea023a0a3cbb309e604dc36f828100b2276a0a2c1470b2e051233ac373023a136c222464f92962eba2e0c7a1107e228a0fec64f101225fc33a4069975e17d40fe406180c201a42e04233859a1b1411946858fe23ba43424ab387ba07aa558c3ff134713c400446d7977a2b8436b4967934625b236fcbb300b213cc36f450b977a0adc285460d8c1a000c4b34aab964a16ea1cac39507260f8c158874c93330c145f787ca86032e0418040f3975e19fc0794635933218d2551c26310860932550c3f906be0f3254acad9156a2ac2544c65f01220732532cbb300b229922c4c27509d20ffc2b2858892fb2e044be4a73976e274c47a438193b60e020d1cee917721fac3f781a309f5268617882d913422eda05ec4f515c20dfc013833517660ce405e87b294e31e3c5de4a6d85621c1a535cb6f017a0ce2425cbb907f2212a52cc68f0b1e192251acbb31b9a1bfc5014893921619aa308cabb112618423b9c22d04321dca519c3e31169094e1378252860f0ac418345cf8b9e186a390cbf30e4121a64348bb286eb1a1c1ba478591661e1232ac6551e9d27d64fa895e94572ef415a848d09090f0e1ec83c28fd71fac7748ef49453241c22143b187620ae45de89f307a1289615d82b7158e0f42305cbbd16b6182c3f149d9863206aa1decbef077912f61af89d8868321143288b3506810c8619084bc944301641fc80d2887f10dc21f81a891c30fe4470460986be182236fcbb3026e28a225cce4b0dbe12e2504c919152906d60da8a729407375c31d493786be2c42413c58f104d165649b892f0b2906b643081ac93b3241c4ec49cb8042) (q (ReplayFast.packedGroup 6 0x10843ef83c080f71e3c55482c7053101ae035859080c313d40bc8853067204ac030406b9056218c5c18bb903ae1d9c035867b0f6e042c1fc850515da240445e86fb154e0a5c29b818480d701ac02d827f17062ee40eb83f900ea23041f48159159e218c42d876700f62e0c4228bb907f22d5402d8a07021a240454a835f03821bec03387110f1e13d409c84db0cce055c050854d173e0b3c1c680050556214c45c86df13da1a9203dcbbd09e61fcc42982f105da019c077406b80b609fc3b383e917720e045de8a0716a22e0c0eb801307f201ac0bb87290b2e080c03d40bd930617f203dc15f00b609fc3b38381177a075c42288c100ea0354480807b113e28a45ae89070d0e0c944e380bd135a22cc35282d10ede08643b1406b97720e045de815900ea240403d81c10e221bec09884f5120e01aa1f4cb831772075c3b3827f108a016c5d8813d0bea1c64561819306e6218c07e850515da0fa4503877903090fa6417839b07f21de403a8a1305320fa40b981c08ef32b0c38c8b8317720e6c1fc8bf700ea2a9c4dc81c08edb1e8c44241d78b22075a261cb2509850fee2ae83fb10011c7e3b6813902f10a6614c853680fb0ab42a6807c86870d0c38ec3e7010218aa0ebcbb9076e2eda0cacedd032906661708928832706640c9837281df1534301805d03ae27c2076c63301de03b21c0c13709e60e02385cbb10d9e15420e6c2ed0399102e5bb8856832b153c205401797621b3c00b403d832a064c01e432595220c92352c1950e3d1a3654087c087330ab42a683988cd3218c1c1462b855a15341c846278412081c17545ef8cbe23aa2dfc2d9177116ae57a844c8b37136c26586388a5737345d98573060614aa26bc91d16390ede1af83d50b69018603a8060858b17cc1f242358aba155c5e442218ae62ecc28e852b01d607c210ec729154d07ce1548e0d121507065dc82ed0b7d06ee5d88a730949048e5d88ac30bdd00f642286a480532ef457086ed16b61f2c0f9802902461f2c014859316fe2e1c0f98bbd0dda2ddc5498a7d07f200f45da412392ca22e45da403d977a2d6c5db8383117222c43b6828d0eae04145d740298b262e1c1598b870b2600a4519835e80531f2c0918baf176e17c43918861177a2b8437681c103e6208410e8029032a00f433b88230d1a1a643e88bb4807b2edc5d785f107962ed2014c593170e2edc5de86ed0e4621845708b5b03822ebc2f8821d0b4a0fe40148407012500a65de86ed0292053457088610e162ec439187790376164c5bf8b87176e1f2c09181f3046a2ebc2f881c105be0ac41fc814b10422ddc1628029076e1534049890111561bd44c9859b14fa1b7c16a868d007a135c3e88698843b2a4c53e86f480531e340dd872310c22ef457086ed038223f40a58b5b10420c6431584c5059a25a44b182e10b5600a40d889070fcd07060cf81c083e72ef45ad86ed15c2218439186691006197c1fc81f310e5048e1af812307f2164c5c38bfe83e7016c3134123976e234c09187cb177a2d6c3768ae1104221845c38b830e46164c5d78a1f0e3a0cc402d83f906be024c45b8c3117ea10a40f9821d0442034a3e5c7a117691f061668a6f116628ea3dfc5910f3907be34c81ef15191eee5d78a910c961a62046c08d15c51ec65d8884311e11dc632d8a8c81ef2edc2a683d501ed09a6132804504d117e634782468a0314b428d80eb0a0115562aa8aaa82af1ff454681570ff50d2e5d38bb706962ee2229c5f908a51d7e5db82cf08be18ea3a2c3f1146a36ea31dc3dd0e8915ce6e685728817102c2fccee91de1176e1fc804e8123024402c84670bb50d0e0a282ca813b2edc1a1809c8bc72edc30a849f059914ae28e89bf0a5513062c784170981121e3fe875f0f79108608e86cf0a9a178a00bcbb1159a121a00acbb9002e0054483884a839b0bc416c81cc862b17e449c42dd977a1dc416e831487e3108431d83f1173a0ef23cec279048d0e061c08bb28f170ab42a689ec8e8b00cc18746dd8be61e7236bc3f917722ecc50b85be8d972ecc02c827901411aee31d894505f91a8e4dd89b680d72ecc5dc8a1706fe29ac222833900d6009a313c0590c4d19365d9827914c918f641888370fed18d63fc8bb08af721442bd461b90c21fda30bcbb70bea271c37a46119836225441245e59c52101217ec2fd0c760fc45ce85b08ae70cec6eb83f1146a36ec2d843758fb20dd22b2c8671779102e786840a88273c3420944539e1a114a2a7c8551ded13ee27d87ea87730ee470d400b8772002a182c3051c3514c6182800a8a5b1b2c30d452b8d96385a210cbef08410f165f787ca85fb0bf4210414f829e0f12011c7b100450e5648883948a531e843df451f950e2ef2284c6d7176506de2c88aa0836b06dc0da417995c205e2269c2ed13410c064928300897b0b64559449f8a122eda222cae10d450c961928bae887f2cc4423443d883e2a5a147c92f051d0b7631e8bbc828b0b743fa4127824e05120fec65b03f910ee3088bb6879718d45d7411f919a047a08dc127023504f609e88e2801f05b400743118f4a0c421e4c8cb125a1b721e2c9510d921d121cdc93515150dd63ed83748467266472582331c360e6c3358e0b12150dd6449839a867f1c3c172cac31702233c553402d805a05c4172805286770bf43e542a99c42) (ReplayFast.packedGroup 6 0x7a40f183728433265c0e3420f8cbe26920c2cb79030907c64e88b0e83331e545e7819883832e1c3844021886210b435b401f95c20a2200cc021003e00644a48bae8227109c08941af9086052c0a98672809b0134301404b8b22012a0d2c6af079501264838048806f095c01b81ae833f0b3c37b87fa83332f040f841939da6140c338841281430284460831c830b271421f417796763ff423a40bf817e117a054cbb7006e0f9c15680a9183230f20b7c35f0979058e5ad865d11d2055a0afc65f02ad04c63d0865b1012121a095c8bf013104160bb816f1079033e17688ec80f7246447f404b8822033a01ec591007a2ef40af804b020a2ec403d810b177101ee03d803d177a057c0258105176219dc33d861300d62ee40958bb9177a2d6c107412b87f22402082c6770cf6047c57b407b807a057c0258bbd177219fc33b867b03560b84111403d8b222ee40af804b00d62ef403d87a10142274c01e8b5b11420b4444b8319108a102c08f88c911ba14a432f883d109a1fdc5bf83830dd606ac0b1819905bd03be593891d12a501ee2c88bb901de1b640358bbd0096057c08f826d0bce23240d883f90cbe01ec170812b120e024a077c04b02be274c3288bb110f2246c02d808d87f2039c2eb408b938e28ca014cbbd00523082025c5910095011e5dc83f90502011a03fc08b00fe02341cb4047808e0182025cbb9009619dc32182d502be2ef4035884506be03bc5408b5b0cba0acc51989e70d3604e42fa8bb102b210f45ae40ef977a1eb4035835f108a19dc321815f07f2196408286770f5a0b54077410597621fb40e0849b0bea0414519869a81df080c5ae8931147e2322050cb5b10dd012e050818502be2ef420b8abb00961eac5fb82188097012c0c28bb90142057c20b835f086610bc5de806b01de19645ad853f032621bc45082d9177a2d6c1ae815f15761c2c1af81591466067c1688841116204c44c58469062a1c5411381a4843320dc419878e830b09441af8bb900962ef410c81850026256c45b8c30830b0d7c050804b02be2ef4035884501de2aec0c282b316b60d7451986a510de22845fb82d10326262c45b81631862165c5c189f484a31ea43d78c308433057c0358845043102863d080a10096057c03588451772086645e8a9f03830bb445e810b030a0acc2bb86a5052502865dc80ef177a01ac5ad805b01421bac3fb83f90bdd02862a68bb901de2ef40358b5b1dd2012c05081df1fa23e9c79d815f17ee064c0e0867b0c26083a0e0c2d91da62fdc1af8bbd16b621bc450834b0dd238847b28f271f6a211415988b714662cdc1e286a50a621c142ee82d10fba22c409883d11b760cbc6e783bd060a14741548e2908d610143f78c050bb216a44078f4707da3d7459d8a6708de3ff45c1883d03821a1a107c1590e86232413c865f14c211120e0c88d024d064e1af8c6e81df012c050835f01dd02860af8bbd00d621145d8813d0b8e2b0c38c8bf703261e3c5c181c10a9a0d7c603841d083e2ee405082ef01f902861af83d30786061405041c196b622841688bb902632fdc1af8185146623d2025c7a102be2ef4035804b02561b0c4f981770f81012e0358bb90096105c176887d1025012e5dc815f138e19fc5de806b00b6126c5c3812b119e1b0c5d881770eba1a1c0ba835f0a9a184c5378001116628bc05c88c9135a26dc15883b70cbe01cc4f089df04322ee41fc82790a9a0d7c5de82010262011c43481c100c2083c029804b0ede06740cb8a2c843321344d288b9157e067e0cf83da8333066433d8a1f15ee0b841fc83211761066632888450d6a0dac1b4821902c60c540cc82cc84330b6415183f912421a6a0ebcbb705b20d2431d41c184061cf4165418585b21644186417990f60b420afcbb7177216441db413184e60942095c7ab0e521b0a085c2ed0b1a2902035c82900d503f60d882ca806b153426c82ad07aa0e6403e82d9112a117c3088035062d03a607487c881df011c3c3407187f201c448340cf86be15344ae40bd85620ab43ab407180e2034a035c83100d50286519829280d720ac03540478362011a03dc1ab08c62db2035c59100d61d9c13f817300db2ee417686d680d720bc03d8bb903ae0fe40358ee91e76353c3b3827f00b605644758acf142e02f417882d905d20bbc45b8ed307c215ac07780fd064a08146e7800b0676375c35d83b90fb6382c485846b0fde38547108e290dd2101460280a710c6216c0ef878f15762b0c55a8abf1f4e36ec32a83510b62203c28d83331dba3bc42f084131e8e3d74211878f15763e9c55f8ab509b62d6c431885b07f223040ac8fd11ffa09fc1af88a90e0615347da806d166e11bc37d871114ce13d409c8b3b0cce02842598487173e3d94167818b0cd223a41c6861f08f22efc06740fd977a13cc301879f0fe60fec23882b50b760cdc1a68bd8817b2ee40eb827f142e0fe402d88c1159e01ec0ac806b0ece02f45dc83f904020e045de80610df610a461840bd90b6218c07e8b5b063a02f207ecbbd09e629ac3f940ef8362080c48340bd87f215f442284431202024c19286a50f1e0b4455a8abf116202f44b7407b9772075c1fc8767108a016c5d885510bea2b0c0c9837301fa1414576807b027a0bc446788cd17ee0f0450f864306da230424c407b80f60bb445e835f0886))) (q (ReplayFast.packedGroup 6 0xd7c011806f03121eca011c1c100362ec40118bb9015200cc0ac8b85125e004c1fc87a1135e2c7c5908a071842233c05c805916b6020c4e385ef136e00d440284788067006c5d88bb9021600ca01ac7bd109a04e413f81d08067070400d8bb102c62ee405488cf170e15343d0802307f20d7c0c4806f006601ac54085d502b2184c052808e8067058c00d8bb10a9a0d7c037802317720fe41798035038202a44678033003605645d840338186006c5d880328187020c3418681156e00a40528467159d02965c38bb11246136c557821d09ea054c3e28a4c8107058c1af8bb907f2062400d8bb10a9a01bc3d9808f0382006c5d88bb90152233c5c380231246136c3c7872303821ca43958a6f00362ec40b18bb90152233c2a6802301061a1c309815311660ac424787c8811f095c4a0408380362ec449184d102320d7c13082f307b2153402c802316b61e840e082d51492197419085b3004e28140618391059613e445f8437024a041a037c2ab01d100ce17985911151008e5de84110f422ee45de84f300362ec40b1835f04c20fe417481b10312008c0708ace804701645de84f3139615340f38575059e2d842ab84d102aa22fc406815f15c5006e0b180230a9a2ee400d8417176e0b6c264809d00b20ab41f38895148e119c041806e80370fac5de8411014a09e45de8023176e0ab41f38bb9011e03145de84f31456006c01940c583ce1582052c163177a008c5db80cf0f5e0704497884316aa15342088bb9015202940118bb9176e00340b6824506c212f2052cbbd09e6016438c8279055a0f9c15080a509b6045c3cf811102661f82052cbbd09e6016413c80a5089a12342338acf15aa100432f80c5090e0a1c0018926822f0034230834281a305b400682a108c21c7411f40c5977a144c3dc838f074e0e4406281330a4a22444bb40c5889a123444a84670f72144c1c7839100ee2bbc2304033812200ca011c1c1019e008c062817304f206b403640cd800a22c408b405f8cbe2f42027c93f07a9008e5dc80c509de07040678417125e2ef40118273026e05cc1138589129e034402781e500be10041fa865f09160332068c08f14562ef402c81e70c660b3c5b0855b090a078415d812a80472ee401180df06dd008e0628163158607040678bb900b22d5427781730262153420b8843004609e40b98bbd00b213bc365817901a1008e35084910d061a04531802306f2247c45684e482f301741b740d18e322ef416789e9055605e2062c1c10e322b0c36380cf170a1ebc1728a1500c6297c42f876904f210a424d8bbd119e13dc0b188430a9a2ee402c836f07f2038406f81e701a2016415a8473056e03140c281e281a32e941dd80d083c7072c11f82d503c50c4e4a28a0282f32b0c5de88430c660fa45de84eb03ce0b3c5f18b61000a12d4098817886170f9c315406f866e0e3a019cbb700b22ef4279834900660c4c070806f0616145456781e509aa04cc1ff83f5064e1a5a19bc0770c010b8617081ca81a32ef43198337090204b416780d114b508c60ca8edd07023bc41f6881d069a106419785d11f92308c59d88e706e63d447a1898f04610fa62f983de819f0fa41af83eb0b1a033c5dc43eb83820f6424d8bb70b7e06dc5dc43e9977a2ee42c88411186222dc22143e38c660f7a0bbc80f11ce0fb40bb43e197621864364845105090f6e1cb84b087ab0b8416843c39eb20ff21d7c441103d0e5e533881e871b3d247af43819e8e20521b9cf471ebd0db629887dc86a714c43ed400b80161f6a1a6cffd10350cbe7fe87c68643021424c431787c616644cf83c685832b045d941cf85822eda0a9c7850599009e01381ce829f054c0a7403782b200da186c7a709850ba62c383fa85c31b745d84109957a0422113c583044d06be0d78bb4828b058421e400d801a0512066c0cd0905097e12f8bb085832b0c44441f19586210c5bb81f085473f242e88fa90b6e1f5c21541e7977a13cc3b640a196b60282010c2ab004100d61af80350f162bd20e0cbb902b903a60748a5a8313037c0418ae300ee28120c2c955031215d20b1c1e70db2058a030c28107f20164030416f8fca2d2a0b1c3d902c60bc40db8bb882c7079c15182c1177201642c8835f07b20d743d089f3056607ac0b78b87080e2edc05c84f515be07041e481850e56297c3438a6f02c6277c35141b1845e0bcc5de81b101f90b062c88bb9177a079c179801507c10a5e5de82c109e61594096847e8363109c0d8422f977a109428541e79772079c1178bb10b220c6c1af88ec845f16441598bb883cf16445de82a306be0f645dc84f317621c645b98039157a18d43d082b309860a5c1fc80590b6a23b41fd8acf11d62edc17482ef01ca032c38586c714d208bc2a3854b03cd03365b080cd09090a8e2c68bb905da110a14cc7650c350a0e2ae82831561073e0e784b3027209fc4f342978e462e1c5d88abd0c6a1d543a88aad0c3a27f44ff88d90fd21c82136cbbd0f86142c165422f8d9e08bc12282410d7a15543ea41059c421ba42f2406b908a046c0358104836b0ba417780fc81e72ebc4e080f28057161c2af802a83632ef427983f913aa142c09b81b1028e06d40ad894e84a303ac1a989f0834b2ebc2f881a4844f131c2a983eb05f5088e5d7867f0e321f7a0f4c3af0599078e16687130bda) (q (ReplayFast.packedGroup 6 0x172c37789f90bda148a006c01b177209e40118bb9001a05b440b4023849e0144123402184f22b3c56a8401118900562c8801b177209e4035801b177205c40b68bbd09e6016413c806f001e006c45d8bb1006a2edc5dc804f119e05d413181cf006e3e9c36a8f3b1a9e0cec6dc82fd060a392c7058375121619ac76984fb1c2a05c40b680210bee3b742a78453101e3884561801502e63f444de86e900b209e41fc8a17011a11c456781fd016a02dc0cc8205079a102428d8907183e0b540c9850311ce108c77481211e623d0c34e8023164e1e9c5808903051501be3cd868f056e0fe4038833480d7093c0288246806f006c45d8bb1006a2ee40b8800f177a0424454401580362ee413c806b177a104400d8bb911762ec401a8bb7158605d40b68171006e2dd45be8b81001e24645dc801b11762ec413c8a21002a11c44d4865f13d61a3c5b08aa307c225ca035c24f00a2091a027c279006e093c027824680a3081c02c827907f202bc2388071159e02d40f5404f815e238201bc17102da09e447083f908e209341e380b5159d00d62c8803480432ef420884f3145604bc010403580362ee40068279006a2ee40068207102d00d6123816d102d00b62a684610b75003e00d800f0b1e239413c8497041228a45dc400f806a006c45d8bb1005a003c01b8591003609e45dc8247040e08245144037925e2e045d08bb9140e2d442a6817502da05c41728461176e0c2c38e83e7055a045c28a8af500020ae402780511275003e00d806b001e16442ef400f86be2ee400d827900d6093c057854d001e174c152801b00d61a3c3df400f803622ec5d880730e1e00b401a86570e3629bc13c803700d6093c5dc805910ea2edc561854d00de0a941558077015e22ec5d882790d1e003c5c48246801f003c36582cb09ea0b5446b407796b6119c06680d501b60264200865f00ee22cc4b982cf0a46263c0018a4280df01645ad825b04f201bc05580d501b6026420083ff07ea197c45888b312e6148c4c783a1074a0c745e482d109ce000c4a64073803609e445d802d006a00dc0358bb917622edc56188cf0ada091c1038209145101ae1ec806a80df037c03980da80d700dc00d88bb006a00b45d88bb71586233c0ba856d0cae2ee43c7817102da118403582091451017e4bb896f0802017a035cbb71586233c2a6899b166e2bd416a808107220ac40a9899f0d3d00de01b801b00d616442ef4037803609e4035824f177200dc006805906be0ab41f3854d07321c7403e88830156040c06a80db07fe14642b4809b0add01ae5dc83e702da045c16b81b680a3236432b8af70a4629bc32e89670641013e55e8ac309b6037201bc059055a0f9c45d8bb104f213cc06882a1049e045c131879f0266044438781d5023a1e0c39a82850336136c622862c806b164400d802d177200dc037816d02e2118477480351da6006c7258d4f117636e417e8e0b1c2a15345de89470bee3b74778833b060a242c3358f27032a00b45db8037061a3e9c3d38b55125e2ee4374823309f617645d88ac3119e05d40b8893b009e1e9c5de84f30822153413c85270d1e1e8c50682a5056e02cc2e98621027212342338acf15aa100432f897300d61fea027c79b1e760e040ba8bbd128e388414184f300b209e470584110b723edc7e888bb1b72269c6a78e4b04b608a412a89030a86155c1aa85e11e5e3d0c1c68423103a013c34e8c231f9211643eb8fa907861b4c09083f9183e01442eb406f977a0a0c02c841104f2245c43a824704b6149c14b8acf133a0fd42a0406b900e1832028c52d016e34ea027c26317622b0c4368705025a231c170403780362ee413c8037177a2ee40b888a8806f091c1038209145100d600d8279177a2ee400682a101a217e2019cac311a900b60ae8bb880430244136401b80362ec4010810b1771006e010801b088e2ee2010cbb9004209e450b40239f4e2ef47db85b907b5008601186d90041008e0108023177200b45db81d709b20b6404e8037059d00b65ad801b03821f943d08b87119e047c343878f157e2ad401689df13c226ac47482790b8228840ff86ab1796197c17c8b9f146e28e4552402d8382233c5c3801b0fca047c343878f156a2afc5ad8919044a1a0c35984f515be09e40e0801b137a0fe402c87a11442035432f80e702ae20141c1875b11d1008e0108bbd0822008c14081370ac22ee4279822f025e2754442809102b60142011c021177a10443d08bb904f22ef427982e907f201641308a2101aa197c07080e301ca0a5c5b08557046a055c0ec84d1101a0d3c3ac402197620704010801b0cae05bc54c84db09362edc5dc831b03ae02741678591005a003c40b402197722ef42088021025e27542ed82ce804307045dc8059177a13cc00d841107f20ba456788eb01c2038c07280e70cbe032c0f3863303fa2d842ab8021176e0f7416c84cf067216441a389ef132e0bea010c7a1177a2ec438c8843123226f456188cf03e21b1c14c802113c20f844b882bb111e12043378139025a067a010c28712e6013c1f081cb058e278a00dc01b1762008c0108bb900b20f641af872f07f201fa010c0230a9a006c5d8835f006600844f68af505e62ee2010c021176100ce00d81591761008e00d8bb10db2008c00d8bb11772042a011c1630a9a006c5d88bb907f2) (ReplayFast.packedGroup 6 0x2ec442885f50e1e2b0c0a7825f0246196404585bd11ea1d243a787e281a70fe4208859106be153445a857f079e28f43788bc909a215d40fb835681a323d43314071802616440338bb30dce3c9c7258ed3078a01f4182835308ca07cc33584fb0bb201845aa8bb50f4e1ba4710835f00463f445db8baf0e4e315438787251a9e1964705808d1c2a307c2fb8edd032a140c797806b00e22ef44108289141e236c45c40718b3604b47d3812f08462ed43d3860716aa22841a5854d1e4e10442dc86251e76150c4368f430d3a0e5c068845d0b5a1f2432e82b100e103467698fb718463f2422c87d71f520f0c3698ee9024101c6093835a80d710a41bc82d51502143c3f88b5c80cf16441af8bb500ce01ac00981590f7d01ae5db8baf176221442fa8ac3042a09e41fc865900b2035404587bb0249019e00981750f7d0186009859106be15345db8c310b7610a45de806106be004c2c8854d0b762ef45fa8b61186210a45da8bb700ce004c0ba87be80cf2ecc3938c550dda208412383630cd9018637e802b176501765d8813d15861e4a015c59104f21efc44d80d11761008e0118bb70b2200ac12e87cf016900ae0098bb500462c944fd8a4f126624d41ad8bb302ea1efa011c02b176e01845da8baf176e00ac02e8159004501865d98061177a27cc37e40618b220d7c2a685ba80bb12a45d8402b80562ecc62a8bb706be164402e80130b220d7c0158bb517661c943938bb7175e15542c8835f15761964123888b06122b744ca82d515021e94321865d169a2d743a585ae80bb2ef44f984af09a631ba015c01302ea1efa011c7bf00272edc0158013176623e45de804b175e2edc5da802b00262ecc01188f9177a1c8c1fc80dd139616e4208854d1f4e34e41e2807d060a0d4c6a78fb70f5e21146e6835f1fa23c9c7698e210d4207cc3748b5510c217541d5846b0b2222847b287b70cb203a41a5859b1e7636ec7748625077a1fbc43682210bb204147148c050b52239c59d80511e863cbc2f08ef11dba0ccc705807e80471c8c12e87cf0b2202d2009cbb500562edc0118bb500561ebc5d78bb706be1c6439187290e562ec42cb805d040606d41fc80590502051c5de801316a2281c06a80d300c20c9432f889f0b221a1c5fb808b116626b40d285a714321dba02ecbaf176e2ed4015806b0e322ec461a872b0e52165c39187af06be2d541fc8591105620e4464807704f22b3c04586590736197c02e81a50d0e0de43fe84ab1779008e011835f00ce164432c402387f2016406e802300962ef450380470df5008e5aa8baf176e09e41fc805900ea2b3c1af859102b2022c32c802300261edc3a18bbd00e20172011cb55175e21141fc805911d6197c13c8075159e0eac02e8bbd140e04c437d800509ea008a02ec0590a9a13cc4e5841100ba041a035c72b0e52165c4fd8b2514a100ae0a88155176e0d7c2a6813300d601640ab806b050200ac02c83f9040606d41af8c350e461644567873704a606dc2ac80da82af011c37d8591166d05565d8854d176e2b0c38c835f0b2216ec32c8a7082a32ecc09bcbb70b2230c42148411005101ae099854d175e2edc1af8bb516b60fe402c813700b22ebc5db83f902662d6c1af8bb5186a1c8c2c8882b119201dc41c8279011604c432f800500d6279a09bc27911d6285c32f83b50b2205640458b370cb21bec38884f502721b2c51389e7059e20bc0028130826715341af8bbd0b2216ea098c7a101aa028419281a505a104be164838c825b3cec1c040159da62edc0ca801502ed04ae5db89d313fa27fc1668bf7081904a65d880b50f7e0bc40b4812591ea129208ccbb304ea05cc03640079b722ec47698bb7000e048423d879505fd045e21d82cc814b0bb4052411186d20dac11f87be82170fe45dc40b387e602ca072c8c900ee1462071cbb1175e2edc4e9865914aa038c0724109976e233c5618616820f27a43d9812d04f2072a06ec0f906be2edc5d88ac3175e212438c8591011603a448087b701b903e65d78bb11092088a074c1cd0781039e5db88cd093d03965db8bb1158608540dd40e38d521912070c18f00a5037e5d78bb70aa22ec412f87310b260d7c480831701bb19bc14940d18b222b0c06840db87ae03e416040d182e205b44dc84710cb1033e02d8776819b254405b40c58c261bf2061c2ed016902e67db8fa71e623d0c1c68b3b18463f2422c87d71f522b4c3c88974813719f404d40b78cea0a1205ac3f9012502ce1e783cc815f0fe404940ab870e0ddc0f540a582f605f4413409b8cf2127204ccbaf0cf21612048c6d30d3a0f0c61182a2811f1c3c427877d04bd02366e68bb3176236ec1de807e8107136426d812880ff146c4df8d39175e146c3c4852d0a020544331407d878a1d1203bc279142d01360ed8279009900261fb858b001101ce5d8885104bd01c63b2876914ee2322037cac317ee18e2035c7b30ed5017e2a482fa80a3308c7e485d110222b4c1f68fa9075e3ee415e404f86260fc201bcfd10ba100d637589e680471ecc013401b95ea1f3200acf4f159208c2007c2eb10f900362c8801b177209e4007801b001a1e6c1048bb902da28a2007c24f00a2091a006c01516b6006c5dc804f11762ec40068bb7158605cc46781750f1e2df45ba800f023e246413181cf07c2017c01088b101ce)))) (q (q (ReplayFast.packedGroup 6 0xbbc5b083cf13ce128432f80611e4e382c2ec8e150bee3cec00a407f906a0d7c0238bbd176e2aec0098593176a01fc373889b0cb209e45f58725177a1bb457089f3104219045ad852311b6182a03fcbb302b21efa035cabb0f321c94495405d9bc607ec6f2404d8cb62024546401380262ee201acbaf176221445db85f5138e008c328821f0069011e2088591186100ae0ac804c802701ac5da8047002600ac0868bbd0095011e5db8013176a01ac2f38baf108a274c0238bb10bea14445db8bb10bea04f456180e70599011e0358bb700262ed401585c300962ef42c885e7175e21144e9854d06be30c459b841d083e30845d98047036a03f45eb8510808f047c02e86b317660dfc023406b976e004c5da806b1762164401585a1175e17d442889d30ca204f4561807f014a026410f85e280ff01ac5d88bb70b2200ac2d08169158601fc1fc878f120101fe5de804a80d720d4015cbaf176e004c5da802b00d6179c18c872c80d700ac009806b16aa2ed43d38bb7176a2ec41fc8591175e17d442889d3158601fc5d9870f130201c40dd890080ff164403f809182d21efa035cbb500561e9c5d78bb70026274c32888f716aa284c2c8809117661b9c30388a100d6124c580835b0cfa090c236809b05a101ae5da8013005623dc0358591113609f41378b27123a2e845de84290a9a0d7c04988b48137225c0774093870e28f43e4409182b21efa035c7a7097500be0b384cb005e130202ec11f06b6031201acbb7176204f42fa8ac30bc500ae2e18591176a00ac5db8013006a0c44035811f15c219b42148c3080572edc0098bb5006a0c445d7885713a62ecc02e88450bce1e8438083f901262ebc5db8bb5002600ac01a805d13a61c0443c80911761024e5de811f0d662b6456f8403159d02465d9828309e601641fc8159159e09e4259825301ea1ae40c8818b03ba096410c405d976a2edc43c8bb1176605643ce403580ba00d409b405d976a00d40098bb707f202445db889b0dce0174035409197622b0c3878091177a1e3c4804091882230c203fc3f904f204440718ace80d72ef42088c3080bb09e45ad811f0dda2b845a6865d0cda282c358403580262ed45db8baf00d60c6401a8baf00d6004c18c8bb5176e179c00e403597621c64561821300b900763d08bb3105e232403b865f006a2ecc0ac827900b213cc20887f3053a00744f14035806a2ef2035cbb3002601ac5d98279113501ae1fc87bf04f20444567816901c500d65ad8035035501862a6838b15f900ae03085c3175e2edc00989d3176a19444678881005624645048b4106be15342c8846d12b2255c2dd86e480572edc44e88cf1576072433f867915ba04ac0158bb280c30184176858d07f2024a030cbb700261644030835f116a0e2429c8659061101865d98061175e2ed40098591176e0d7c45a83890a7216ec2148bbd023e00ac1ae8a1e80c32ed45d98bb7002621e45d88baf13a62274030806b175e227459a89d30ca2179c1a0846d12a60c8c231406b82b21efa019cbb7176217d447a803280c32edc5d785f103420f2a028cbb10d2a1f7a009c013176a2edc5d7858d06be0bb4028806b07f2302c030801305da0d7c2c68bb7175e0fe4605806b00a22ed442288bd0b8618bc3d785610e4631bc2ca8bbd107a21744328a07119e141c3da84e313be26da030c5a1182631bc0b48bb100c221442fa80230b8618bc20b854d00962d845de85950a1a1854036867d1356026c1668153116626b415881f5019901b65d78bb110a217d4011861500c205a4034869b010a16740c08001054a0ae416680b707be090c36887470ea60b72035c0510232004a028c013176a0144035806d175d01c65d7864b101207ba036c2ed06be16345db83f9181602d448085d511ca17543d38bb716aa2a0403686e7114a20841ad850880db2ec42fa8ac311ea0f9446a88b90ee101ae5d98173176609e403640678e1e1f7a030c57b1761014600985c2802f2edc5d885f510a2005c21d869480472ebc32185a28027004c5db859100c2019c5d9802300962ef462387270b41008e0338bb300c216441af8bb5176e2ebc3d38b5501b63c9c0098e4b1da634e41e2806700fa0c141a9846503e619ac27d85d900c22d545da87a70dd238846e68bb30b220d7c011854d1f4e3f445db86e70c0e22841a580710a12311c20885b91f6e3cec6a7865900fe2edc5da806100ce2ecc00985910dce01c444d826f175e0d7c045865907f21e9c28480230a9a10442a185570aba060c5aa88a10c0e141c586805114fe0b5453a83790bd6034c33e824305860f2c4db82d100b6277c4f0898b09b62ad42ba88e901e21dfc5464051976e2ed403080671766004c2c886e700e2226c1378baf06be022c32c8d4f0f4e1424011854d0822150c2ae8f3b188e181c5aa88a106963c9c7258ed31a720f1403e830506a611940f9866b09f617643748e211fa2222c0358e0b1c2a17dc76e819500a2307c2e780d1011901460968fb70b723e9c7938ed3176e140c797812f1e86108c40e80510cfa090c774870502420242028c5b91f4e3d9445a8b3b147a01440d4837d1e9d01fe31c859b158618947748dbb10da094460283bd101e14ac2d485f711ce3b742118ef1103a17847978f430d3a308c7e484590fae3ea41e186d30242307c705807e81b7) (q (ReplayFast.packedGroup 6 0x90c4c5805b05a20fe4050409190420d6c5de86ed07a206fc15d808b040e08245db82cb05a60154166898909c20a9c383408d84fe0b2c02a873f004a2414125829504b2065c03a857907ea1812045c3650f9901f65db89c7067a01f416980551312045a03ec461059600041d8807d14f1021639f819d0c4501f615881c880db132c20789cc802b27ec00a406780ce2ef2035c4f3056e2dba033c71f0b91018602a88c08053019c5d8402197662b3c02c827902b213cc30180ed0fe6062c0c88b8e802b2e044534013802600545c38015002600842c98b83186100860108029002a004c5da84290822107c5dc8bbd15c21b8c0df822d0d42315c2c9806106be06d43c3406190621dd2014c015002600a42c98b83186100a65dc80130b2600545da80211766104420f8029177a1e845dc83f900b20282014c1b5015d008600a80131706170c5dc801500262e0c010835f0a76164c618841f08522e1c5db80af036a00a45d9405d80b205642668c6e804300540098baf176a21145db805d176217d45618bb900c20d7c0098593002a2e0c2a6853d16c22edc5dc8bb50f422ebc416808b114219644c5802105a1018662b83f901bd00865db8baf0be200540098c57176a1e841af85931706153429e8b6118621044214882d004219ec20f8659177a2dfc5bb8b8707f20f4c5ae8059116a0bbc035854d0a7a2d844ec82f700c101ae03580850e82197c4f3884d0dd620141c18a1f05be1bd41ca88b304762ad44c2897080d72edc5d785f1108a06e435686990dea1abc55a820f01b1017600a80131706164c02e84291861017600a8013176a2e0c5d78593176e30c42a6835f082224dc5b08bb901162edc62b87a110620084450883b00520fe402e8159000a232403b82790cbe1ecc3b5863c80bb0b440d28ace80432ef45d98ae10e1900565dc8bb7176a004c00a802100ba01ac5d884171606164c5d782ed00fa05cc0bd817d176611c42a6804b177a143406189c7136a01b203ec0210026164c2d0406b8042004c2c98c1280bb2ee45db801500262e0402e8bb10042164c03e806b002a004c5c080210b2605b40da80b480fb2ecc025835f177a2b842de82f118dd01ae00980210b26168202ec0210026164c6094021802600540108bb90b262e040614021976a2edc5d7805d17622144010898100d60852010c0210026164c5db865906bd00860108baf176e004c2c9835f01162ee2010c01500262edc02e8bb115862ebc2fa8bb510a22c0c5848b0711ea01f45d7864b009a1eec34c8bb3041a00845dc407d85a200cc035866e80bb00540098b8116062c242c98bb5176e2ebc44d827f04f209bc13e8bb3110e017461a8bfd02c214242cf84110cb2013403f854d0db6155c05b808d029a17c45dc88b500fa0f3c51e8abb046a1bc4318870709a21cec158817f089d02365da8013002a2c242c98b81113609fc58182791766221c02682d100ba30d42848b0702c22ff42cf8bb70cb209f41378baf011a02941cd8bb7157602940e28092811b104436d8557177201f605a890714ea034a02ecbb5002600545848593113609fc58182791766221c5bd8bb7175e141c5828aff111607b402e85930cb20d7a02ec0cd0026164c5d78bb706be02dc00a801317022ed457f8b0716122dec2c9889b04fe2c0c13c8bb3110e2ebc445835f08221b6c2a68f3b0b72353c0f6834b1c963b4c3748d39078a38841b6846500fa0c14154866b09f6382c70a85f71dba153c053824904b2373413e826f1eca2edc2838fd1160a01741af84110db6155c2a68bb70be22ee405a8183116a0bbc1e7823509a2024406981c714ea1cca02ec2d10e0a036c5d988870a9a10442dc81ed0696392c76986e91a720f14710836d08ca01f418282a90cd613ec7058e150bee3b742a780a71b9a3d945db8baf0a0e0b4438288f5101e36ec0468c1f0326140c4738b3b08ae02647d3805d072e02e42d686ed141e2b8422e88b1135a1974529880b100a0e0c3e486b106b629745e580bd0a2e0bd426d809a81b723d4407839b1b76023460f81930a06239c59d8457014a3e9c02e8397017216b422e84770cbe1f240a2810b078e0e145dc874116b903365de850917b6007c5078a8505a20e0c2f885fb0472236a05bc08b177102965db8abb067a22644c587570bd609ec0f44091976e2aec048409b823a071a02ec55706be392c7698bb901a622d407583cf073a017411a4099976e2aec44c898b0eae1a2c0d9401f803e2ef2049cbb7113225ac3ab409190fe1bd451883830ca5005600a85c280d702445d94069977a2d6c5db889914ae0724375868c808f0cf40354015976e00545d880130b260d7c034835f176e00545d88ac3175e17d45da88511772004c2c98c31085210440458093136226d43ef80231636262c0234093976e2ee40098593175e0d7c045801517622b0c2fa8bb510a20fe43df8175043604a43dd8ace80d32ecc61886591185011e028887100d22a3c11c82bf05a100560098593113609fc1af8bf516c230c42148015175e011c5de8bb5150209e45d98ae110421bb41ad8b4d0cb60caa03fc3d704b209c200ac8351eca01fc7d380471f6a2ef47748bb91fa2392c0098593176a3b4c1e28e210dd20db423283f9113609fc13c827d04de2ecc03e86ed060a0aa433584fb06be02d42bf8bf5116a) (ReplayFast.packedGroup 6 0xd6c0098c09176e2ebc2f88003176a000432889d30822009c01f82d302ca01544c382cd0c2624141278075037200ec12c83ff07ea264c04d4025975e00040098209177a2edc4e98021119e17c42e68024802f233c5408b81002e28545808a13063e1c94198402180260084604800e80432ed45d78a81000a2edc0008029023e0d6c00987a916b6013457086ed119e008401580130f522ed40008bb7175e233c0108209004900ae2a68b5b119e24643d488b7036e010c1c384bf05a200bc4d4863f0d9a1f22014cbb5002600045d78bb7119e1ea40108209177a00962a68411040e30245db89d3116e060c03f835f0166009405588f3121e1f2200bcb2717022d5426b4005802608040098c09001e004c7258bb3078a373c027830503e619ac25c8ed31dba153c1a9846509f6114c7058c09176a1ba471080051fa2077c5d780010ca22edc4e987a9119e005c5de8fb506021b545408b5b00423e9c6a788c904f20fe402c80a10cbe25ec50b8057043e146c0d58c1f01f6140c0c98ee9101220441a8820502423cc42b18423103a0d3420c832f0ba23f24611869d1e763d0a011c8b717ae1a3a00bcbb7119e004c45b8bb302b200045da87a9175e13cc208802104f20fe402c802b0c46285c00b86030c6602ec0c58191089100863288bb713a62cd4435888100f5005e5d984f302b201dc3f94005976613bc0ac80130412081c17584cb098100060008013181100060008005175e2ed400985d5001d00160028013001f22dc05a400580022ebc5db800f176a2ecc07c835f00260564467867f138e08ac11b8201116e2a040028bb315022edc4678b870c6e13d424a807700b20fe43658853059d00162a68af300ee01641fc8025177a00f4098849b0236001445886130f66019c0d38291051a0c543a64001801e004c1008209040e00040108013040e082400b80928043024c5d88baf176e2ed438780730f0221442fa808f027a004c3d489c7119e00a4011803316360c7c32580710de608f434c82af00ca01bc3538ae516ea2f2a00bc00100262ed410087a9176e2ebc5408021177a208457086ed06b6010c0008021002e004c3d48bb504022ef45ad804d175e2a04007882106b61bb4570854d176e233c104835f116e007c3478af5054a1f3415c87c9144a010416e4043977a2d6c18e865f15020fe446480a100b60a6c3b9832c808319f4198401f87f22ef45d78bb7138e2ed416980550c26031400f89b505a22a740d280d48043003c0008017176a2ebc0098021176d00fe208854d040e0824347846111060a940484025882215341048bb7011a1a3c53f8055004a2624013c5750c66136c53687c8804310442a688cf138e08241af88b707f201fc0c180b30d1e29fc02a873f004a241401087a9040215341af8af3009a060c45b84111502233c4e3820704122e0420a80830aea23cc03c827f060e082c4e140218c1230542ae82350de2122c59484d108960c1c0c683590e75005e5da8baf00262a0400082070412003c5db8047177a22dc5db8abb138e01f43e182d300aa262421d8a7880032ed45d780130402081c104809315022edc46789c71766016413c87a906be22dc1fc897b0002004c45b81b707ae0d7c05983f9176a2ebc10082070412024c5408bb300b209e40ac8623120a15345798041142e23ac32f80170a9a2ecc1418020802f009c20e82a5042203943e487b3012e028c0a081d080032ec400b80510bea2b0c0848b1b00022b3c3dd82b10a9a08fc579824f0116270c01f4027977a15345d9862302b222dc0db83d700b209e4100820704121ea4347804905a602140298613032e063c01381d109ea13e409c82c10b4a1fec2538295101a183c290837d0acd01061af8013040215345798bb302b224143118bb504f22ebc4bd88b701660fe45db82070412024c46789c700b21ea455d830d00822b3c50b88eb177a197c4f9831d00d2039404a808902020eb4043804300221074152888304220e4c15c81030752019c4c78a230181010e00988b700b2081c1048bb5176e2ebc3478049131203fc37a87bb037901065d98159116e016413c806b0c060384347403f9766004c104823f040e1a3c02c82790402003c45b81b70092014c1eb803f0082010c022813f04ce137c132810f016213740e9809f0275024e48380b4812311743e4408b842e17144fb85fe80af34e45d783bd060603446dd400f801e004c1048c09176a2ebc0618a8100a200040c080130412081c60480c3176a2ebc1008a8100a200041658bb7138e04f45d887610562022c175805717622ed45d78851002630240618223176e233c4e3854d082e17d4103820905d613a44e484c7011a0b2c02a8025012200cc38782e307c502465d98279002630244eb873f004a093c01f80ad04d1015e410805680a32ed45db8baf027a2ec4428831f00a102361b28a0c81172ebc5da80131812005c06140579766015c277864d0d961cfc012813b028600fa00bcbb7138e2a0400b400f8026081c10482eb040230245da87a9176e2ebc0b38417099601b400781f909822ef45d984f509da1bb441080c31502233c2ea835b0116030c1758bb7157601f2045c0911506147c1e881bf0576022c0464091840220846048bbd01862a041ad8bb7138e1ea45ad804d082e081c10482eb0122184c2f5867d0536))) (q (ReplayFast.packedGroup 5 0x4e5db800700262ee416c800b09b6027400bc7a7100e0b9c0068bb30c0e2d5413f8a8d07f2035a009cbb7000e0b9c5dc800b05b2136c04e86c50ebd002e5db82d907ba2ec4364800d17661dec173870f007a0e7c1b8803904c602fc187400797722ec4003800b15860acc0068bb315c21c3c1af844305da22dc556854d166d002e5dc8bb7000500265db8043177a00241358048800f2ee4159800d17662ec40288ac300661c140278fb7177a1ba479d8bb91b9a36e41948a3500160ee438786ff119e0d7c6a789a70886000c2d888b71da6007423585b9009610442a68c311c420d9c4cd87a7051e0cfc00a8063127600ac0268a151dd23e9c202834b123e00bc02381a3180a007c69d8e4b000e106c33289430036005c00988e71e86115c6118397004a00847e3893d078600ec369405197722edc16c83d9036d013e5dc82ed07b206da024cbbd0ac210443cb89cf176e0b641ee89ef143611f409a8489086a10e4256404790c2297c42f40458f520282021c3ef09aa160402f404181020dec06580c8807f1be427f403d97621b2439c4037801a2ecc4be8bb1006e2ee2003cdb917662ec437f8e4b1b9a388433286e91c16001a01dcf27112e00ea01bc257001a2ecc5708b5b0dda15342c7804102d625842658649007a00fc4108a5904fe1ea41048037054a23f43f1863f0b5501062c7806d0c4e192201fcabb04ae27cc08a800d17662b844f986ed07922d6c124803704961ea447d403d801a2ecc12b81670c92092c105403b976e26f423684a3137a191c4a940378e4e0efa01acb5b0dda196c0268b4d0e2d00ce1628bb0805f2edc46789c7006500ae2b98dcd17662ec46dc86ff0b6212da005c3b90015004e009812f1e861152014c3f900c1008e53f8112804300840118418804f0fdc4d1400989e209dc00440259f9200da011cfd109f900867e88660803f029c407401d8a3a1b0200dc6850825005e3428f3080271784798400f84fe070c067400590c21b9a001c591076d00060008591076e2ee2000cbb9002630245da80010026000c1038209006a024a001c01318122ebc0018bb5000a175400988b7016900165d780030002004c1008319176e2ed42f3801d0026000c5d98005175e2edc0018013116e081c104824104562ed442280010ca219fc29780f307662f5c0118077034e11c457a845a800b2ed45d78bb7000222dc10388450ca20ecc02e40038026080400180131812003a001cbb5175e2a040128b5b004200040098209176e274c2f885cd119e1ea40028017023e0d6c54e800315c2010426282bb0292052c45b835f036e0e1c017801f00361a3a001c54d000a) (q (ReplayFast.packedGroup 4 0x8c483400997720f640f540039772000c5db40059772001445b8442800b0034003800900222ecc43b8a110d2605945d98005005a003a008c007115d003e6188bbd08522b8401a832a80130024457800680132ee4003800d17660acc5c080a9001200dc6238877116e110a004cbb905660c342a683d9000e095c0048bbd0306104435f803f0d221a3c53f804114ea00c40c385748017031c00c854d0ae9002629a859e800f00345d88007176600243d8870f121a2ee440c898107f2002c57083a30c5209fc02d80451545002e5dc800b177a10446188207041228a2005cbb9001a2ecc00386e1100e1e9c0058b55040222dc10585330a6a1fec00b829f00521a3a005c007001a2ecc5d8870f001224343d8824d04fe1e9c370880714021a22004c00705ce00345d98bb10e1e2edc5dc82d90016136c04e875f00122edc5dc82d9000e0b9c00584db013a1d7c0068bb30416081c104827f11e6004440b400980122b841d1801b0c5100260098bb71772001c5d8800b157a136c0068bb3177a104416c80f700861b843bd870f001e06bc004400f8d42007400783f904fa09bc2b889ef0aae15143cb401d802610445db804317720b641ee8007001a2ecc5d8870f154617a401c830f068e0d141268255046a1e5c0138996803709fc02d83f900e9) (ReplayFast.packedGroup 2 0x176a00042c8835f001a2ecc002872317720acc5c38003119e001c570854d00120bb445b89130d9a14e2003cbb9177a060c2088007114a15341308003000a0acc0068bb30baa0f6412b8009116e16ec2a180150aba155c00c80c7001627c426888bf0c9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000804000008000004000000000080020086000000810000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000804000008000004000000000080020086000000810000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000804000008000004000000000080020086000000810000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 52, 59, 85, 86, 91, 101, 115, 158, 183, 206, 215, 235] 0x80000804000008000004000000000080020086000000810000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
