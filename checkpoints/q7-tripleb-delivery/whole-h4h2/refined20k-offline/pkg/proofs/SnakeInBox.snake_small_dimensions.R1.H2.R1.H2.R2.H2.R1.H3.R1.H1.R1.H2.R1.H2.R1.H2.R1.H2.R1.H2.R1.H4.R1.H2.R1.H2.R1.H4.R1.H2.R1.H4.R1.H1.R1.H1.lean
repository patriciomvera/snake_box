import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da39452865)) (.fork (leaf 0x18628c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb255d2b8)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12a824)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd259d338)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x106605262)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc357f23c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b452825) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17a2744d895) (leaf 0x146685286))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe05b924c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2fc588af) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x11161b434)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1722644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd9dac248)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45582d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d638c5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xca58d240)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1005f93f0)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe5dc4250)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x11762726c)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x102145) (leaf 0xb6565234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1c22844f89d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12b826)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x109e0c264)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc6d8623e)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12f8ae)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x114621440)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2744680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbf57723a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x87)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x103163) (leaf 0xf75e725a)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdcdb2362)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xce595242)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1035ff260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc838e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x11ae2e26e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4561234)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e4748b9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xeddd4254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd45a1246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1328b4)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239454869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc4d82302)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12781e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x11361f26a)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2744888d) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbd5732e4)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844e821) (leaf 0x14a864))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf55e3258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdbdb035e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f45682d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x10de14266)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a625c49883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb615429843) (leaf 0x121812)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4d897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe6dc638a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x102a03) (leaf 0x118e2a26c)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1d239c638a7)) (.fork (leaf 0x19626c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb8569236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1c22844f891) (leaf 0x149862))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf15db256)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd7da8248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b4558a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x10ae0e264)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc8589310)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xff5f725e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe45c124e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x115623444)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23a473869)) (.fork (leaf 0x19e27c4888f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf95eb25a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdf5b724c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc558a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x110619430)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x122894)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1318b2)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe9dcc252)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc758e3)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x138840)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca31452865)) (.fork (leaf 0x15224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb355f2bc)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xecdd2254)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x123816)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x107607262)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4780f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc3d802fe)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2402803004003004)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfbdf025c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f63cc71873)) (.fork (leaf 0x17a2744d88d) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe0dba24c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c436)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2744688b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbc5712e0)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227448821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2944682d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x10d613266)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a625449883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4781f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe65c5388)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1be35c678c7)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x117e2826c)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822844f899) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf05d9256)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x124818)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x151872))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10a60d264)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc758730c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf625e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe35bf37c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x114e22442)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e2444788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10114b) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5602c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf85e925a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12681c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3345688d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10fe18268)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcf597242)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x103e00260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1298a2)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3ac738e3)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x2022043c871) (leaf 0x11be3026e)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1922a444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb5563234)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xee5d53a8)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc5588b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3b47586b)) (.fork (leaf 0x12223c46889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11f88e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfcdf23e2)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e29c4782f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11d80a)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdc5b1360)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x10e615266)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcd593242)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xee15c1b817)) (.fork (leaf 0x1722c454889) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe75c738c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1da3ac668cb)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1378be)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb956b236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e899) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf25dd256)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd8daa248)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133836)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a228448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x120890)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xffdf825e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x128820)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1368bc)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11e88c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x72064)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12e8ac)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422744d88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc5582f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a432)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd159b244)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45582b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x105e04262)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xeadce252)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xb155b2b4)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11de34270)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea39462865)) (.fork (leaf 0x13224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb2d5e2ba)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12a8a4)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd2d9e33a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x106e06262)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc357f2fc)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d452825) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfb5ef3dc)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2744d895) (leaf 0x146685508))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe05b9370)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c268)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a2744688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbbd702de)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1c22844e891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf3de0258)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12581a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x20238440861)) (.fork (leaf 0x1da2c45682d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10ce12422)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63ac658ab)) (.fork (leaf 0x12e25449883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcad8e240)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x130830)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4b81f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da394668c5)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x11762744c)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 29 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb6d66234)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12b8a6)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10416f) (leaf 0x109e0c416)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc758723e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xfe5f525e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x114e2226a)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44680d) (leaf 0x13c848))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x4f01e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea19431825) (leaf 0xf7de825a)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1762744d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1348b8)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xced96242)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xda19416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1035ff3fc)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x129822)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11b62f26e)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb4d62234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e899) (leaf 0x148860))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xee5d5254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd4da2246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc558a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x108e0a264)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x10d18f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11f80e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfcdf225c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x148689288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12789e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x113e2026a)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744888d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbdd742e6)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdc5b124a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x10de14426)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x121892)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1025fd3f8)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe75c7250)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1a233c668cb)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x104a07) (leaf 0x13783e)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1962ac45883) (leaf 0x125643274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e899) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf1ddc256)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd85a9248)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b45582d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x10ae0e41a)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x120810)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xff5f73ec)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c1380)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x13683c)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x11e80c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x6d05a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12e82c)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63dc798e3)) (.fork (leaf 0x10f19b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdf5b736c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2c4578ab) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x110e1a268)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd0d9a244)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x105603262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xea5cd252)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xb0d5a2b2)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1388c0)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x139842))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11a804)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xed5d3254)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x123896)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62b45588b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x132834)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc4581300)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x10e1a5) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f63cc69873)) (.fork (leaf 0x13a26c4681d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe0dba372)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2bc5582f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1358ba)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbcd722e2)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf4de2258)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb024a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2b45282d) (leaf 0x153876))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10d613424)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13625c49883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xcbd9031e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x101dfc260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe6dc6250)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c678c7)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x11862926c)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15626c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844f891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf0dda256)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3ac738af)) (.fork (leaf 0x110197) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x124898)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10c16f) (leaf 0x10a60d418)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xfedf63ea)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe3dc037e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x11562326a)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xc0d7a2f2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf8dea25a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17627c4d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdedb624c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x110619268)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744c895) (leaf 0x140850))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x122814)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x103e003fe)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee3cc738e3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x11c63126e)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11e23445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844f89d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xeedd63aa)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10960b414)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc658523e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12f82e)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x11462126a)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d88a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x7)) (.fork (leaf 0x15629c51883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x12d8aa)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x154878))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10e615428)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xcdd94242)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1422741081d)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x102dfe3fa)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe7dc8250)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x1de3ac678cb)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x11a62d26e)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1422744c821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12c828)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd95ab248)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152874))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc9d8c240)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x13a2340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xffdf83ee)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1288a0)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x116e2626c)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a473869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x73066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63dc79873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdfdb836e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c4578a7) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11161b268)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2744a815) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd1d9c244)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x105e04406)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeb5cf252)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xb1d5c2b6)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11e635270)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2224392445191f2252a227c93f0fd623f440e444d92321fac43a4419883224ea224c1870435111649f87eb065d110e2ad8936887f05ec0d7443d8af621da21cc779043505460a88936886f06dc0ef821e886b0b8449d44338e9a1d3c4a544218dae24fa20fc9350b5a27642d54345868626341a2441b8e7e27ac39e44198f82105e13082e8882b24fc1fc832e882723f4317441187c60f9c207c8850af6227c378886e879b09441e6440d926a19ac2c28935085e22142d6440b91fe18ba204c23d0a6e14c2203c0e7080510160dc89870365100e16582c7043910060a5893687ff24e43a6874f0c22186446d88d71296191c1fec64507ed0fee3a089e70e890fe63f887f304350fde3a8874b043d0fd61ee8181024a06ba1f8c6ff112a1cf21f7c1f50fe6086a13fc7a107dd09f613e827f04310fbe3d1821e87d7155c3f9853084f702fc060821c84f309ec13c8218861324ec112830887af37446f042f985f2304a1eac2f918210f2e17c8c0e876b0be460643ab85f2302a12ec25d16550ea612e8b28873f0974593439b84ba2c921ccc25d16450a7614e8b1c872f0a7458d4395853a2c621c9c29d162d0e4614e8b14856b0ad457f438f856a2bf21c5c2b515f50df615a8af886f70ad457b436580162bba167c2cf153d0d761678a9c86af0b3c54d4355859e2a62079c0f314fd0aa61548a6e86770aa453642ad855a2982134c2ad14bd097e528825f04d2290a19cc25f147d0cde4968544866324c4224432f927e23ec18fc6d510390c76499808906230c5c058430d8eee24ec18582e086130bcc1714301926e176c4dd85d884eb09d410c42ff8bbe14ec2d942fd816a24ca17dcc250dae309a17ccc0700023022178cb010a822c0a175c63b0c7a18fc320821f0ece1da44a542dd828e24da014c933016200a405b42d78fea1fdc10d42d394ee29e4168c47f12710ad6579823d15e90a765888b13051f157449f4283960225d45814263965a2cbc08ac115024224d42be893684bb2c7c1208b2084af2b7c56e896f1569002e0058ad91595002e16882d3059e2a841428a93056a2a0c1548a75053a09741318283051e095c0058ddf1bba2812005c00b1425095e12b8a20851f0a3c5154283850628e2131c2631491097612e8a58853b0a7453342d395462aca168c2cf050a03cc5628ac7156a2a8c5578a9f152229fc53b896714f1097e12f8a2d046e28ba12fc25f14610b3e54a823f152d0a1607982b5150103ce16782d1050a09a412f8a5314aa29345208a43147a28c40798a2e85a30ab453142cf855229c215ac2b5055a0a7453242b5855229ca156ca5b00062972154ca69047229aa14ec25d050a295a12ec26304ba291a131c28304c628da141c28f050628a2147c28f053a37746ed8a02853b002c508428f84ae287a142c25d04d2291212ec26304ba28d2131c28304c6289a141c283050a376c6ec8a00850b002c507428384ae2872134c25d04be28ca12ec26304ba2892131c26304d237646eb89fe84d3002c506426384ae286a12fc25d1446097c1318dd51ba627ea131c00b1411097e12b8a1684bb097412f8dd71baa27f212fc00b1415097650c8257925e2852005c92b140d002600489af0015095600489ad0015094600489ab0015093600489a90015090e00489a30015001e004898b00150016002895b000d09060028959000d08fe0028957000d000e0028955000d00060008953000508f60008951000508e6000894f000508de000894d0005087e498892d128d0876497892b1289086e496893112850866495892f1281084e491800a8423247c005420f8faa002a102c6eb000d0806374800683ff1b9400341fd8dc2001a0fdc6df000d07e636e800683ef1b6400341f58d5a000a0f9c6ab000507c6354800283df1a9c00141ed8ae2001a0f4c56f000d078e2b6800683c315ac00341df8ad2001a0edc567000d073e2b28006839b158c00341cb8ac2001a0e4c55f000d071e2978002838b14b400141bf8a56000a0dbc4a3000d06a62508006833b127c0034199893a001a0cbc49b000d062624c8006830f11ac001415388d2000a0a2c4670005050e22f8006827f1174003413d88b6001a095c459000d047622a8006823311440034101889e001a07fc44d000d03f620c800281f7105c00140f9882a000a07bc413000503d6208800281e7103c00140f1800e103400240dd800e102c00240db800e102400240d9800e101400240d7800e100c00240d58006100400040af80060ffc00040ad80060ff400040a980060fec00040a780060fe400040a580060fdc00040998736002204bc31f0011025610f800481270874002409184360012047c201000102360ff8000810707f4000407b83f6000203ac1f7001101ce080800480e303fc002406781fa0012032c0fb0009018e07b800480c303d4002405f81ba000202ec0d90001016e06b800080b302640024057812e0012028c0950009012e04980048083019c000403780ca000201ac061000900c602f8004805b0174002402b80b60012014c0590009009e02b8004804b00ac000402380520002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1d0a03dc08d127a01ec04782a7080e0cfa06fc23d023603bc06f4507927e1b2c283431392760bcc2b642e785ce0c4c49944e782ee07641f1812503751396415882d09ce139217fc2ff12690fae11e83ea857b0b0c4b482bc8c47135c4df84dc868b0d1449e45d58baa24da30ac6151271184e30989388c33186449c45d78bae24da2ecc5d9126d16d62da89348c4300043574617901224f2308c81f127d183e413893e8c0f208449f4603903a24fa300c825127d0fb612a83ec85d30ba449d45fd85ce24ea254c23f0951080e0008202892b022c498849488c3000c23045f9867e24f22fac23d01bd0e7611c8068805f08dc017414d829a24da1a3c34712790cf619e893c86870d0c49e4341868224f2126c24d073905260a48936827704ec49a4135826a24d2098c131126904de09b8934827304e449a4531847a14c22f9c80d127916c62d889348b5716ac49a45b38b6624d22d6c5ad126911b6407893c87e70954490438b8c2224e2059c0b3126502c60588932808708e4236400980120fca010c021004e010a1abc935127a03a40e481bf066d0ab61c5835715ce095c5748acb159e2ae455182ac86af0d5c2f9835715460ab455d8aa506aa14b4169833b04d2157c19c8a3b12be28f22f9cab515722a8c1564033998a00cc6634133826624d22f7c8fd09ed17ae49b80ed02aa05422f4c93303ce013405845e796c6179c5b24325864a086205bc0b7126517763d787b31295176e44b85d390e627b4435455f8abe293a231c4631b4917462318da286af0d5c56a42d385a629ea296c52d1511173649c847b0b8b24e431f86148b87360444c8d828b7b2ec43218bb28b7317c40ba821f0b5f001410e45a397da07945f5459b977e2ec44c48bb28b3331dc3a98c7885c30b8449d4587914e24fa02ac055126515f613082f3054d15ce13782e68a2b0fdc28a821e8ae30f7c0dd414f829e24da2b7c8db11ae252a2b6c26105cd15ae173899105c115a61c4810906d9159e37c84270e4515962c08587043507960f289328ac7060c0c082188ac324dc2ad84de883b16542cb821a86cb08dc20e42b58b22162c10d429d8de221fc3954285927218644e88614850724e446f85390c21017e02f808f043109762a9863d0c6102ee49982fd12d202ea12dc2c9058a2522079cc7704b631e2005c2830ac2097414e82a9161e0ad40058aa301e62aac1b282571579002e1b28257050a2b0456b800b15e115861318b3885072d345a5856116760a0c59e456185522c2c1cb83a9071f098c59b42a9871e15841ab8ad705520a14561456195da0d5c5698aca86af0aa455f8aa3055b097c55342a984be03cc556425f86ae15842b182a9055a157c12f456385a629f22b0c52d1515157e4998a4b00aa2932003cbf9000e2fea2aecc33000a30d22a6cc410dea310a2a5c93319fe0c6c67e45499aee221c6bc446388c636842238d9e88c7118c49e435d9b8209546e142cf9b9200246e5428581e62ac4167852d050a2a3a079c35d0a920b4c07945498a5a2a3217dc2fb127d151649c88df0a7e1842299c55b0d1218d2297c93702b20124200452d950a022c543452b95ba2b7c292851f043d052e6388c85190e31dc63c8c6b132e318a021c4311256010a0a3c55b0d12104a031c937028e018c0a54519847e087228bc8df11a5145635d872a8a2718fc31e83f68a23080410f450f927214fc49c88df0cee185a286c87313de21b2285c6171271142629f86168a0f210441345059aaa0d2c6ab45038de2140643f887089ff24e4470861289fb24e40e681c90c2513ee27c8647086513e6324864d07ed0206040821c89ef232c4f888d284eb09c413a44f590da277443a44f391f61fac46540918572024415f44f18fc61f9410d44ef8b5e24d2223c8ed12710de637d86fd043501562238055126d0cae196832b04310dc61b88379129113b63b2876b043d13ae1db8321076113a6403893c89cf1484291894a89cb20c4416882b105e087c28d851d1295138e6aa88331aad13863d887b5043d137e2e8893689a307740828404899b149c294894a899717ec300894a89930fdc10f86b10e51131e2ad893e80671eb43d4821e8047008c0198935127624fc1f1845b912a116a25bc8351076252a25ac1b70c6e06240cb84d2895f10e446544ad8fde1fb410d44ab8dee1c8a253c3f70e49128e5b48b7c8047008c25182e4817302e4499445191e211420dbc1b70352134a252c34d1291128e499830b1275128649f88fd07f2127e41089e7104911ae2358934893b24d40e5846b0c69126e6c5824d1b1912664c281b08927075c21f42cd998a0b3466344919aaa355c4208843043d123647888f908650b9649d82e513360b82045c08b1265122e64d8cac890f15ec44f86f108c9090e68582431a1912066d58480816b24cc0ee80b4890b24ec13982e084a309446da448184a236ca23ac823127d0836106847488ff23f42a9881c88f318f431b44758d8224f20edc9350b5e076c2d6446988d224d2235c1e303be16aa0e5c1cb126911a60f481e10b55119e3e082e385c624ea22ac90308a90a96151898d0549119643889f910dd118e6cf83bd1b41117e39189eb0e4109466d782511b6111762ad881c839707240e585aa88b72214378844c88b30fe4465445791fa11562ad862e88731dec21c44538e9e)) (q (ReplayFast.packedGroup 6 0x1ec64da87288f5f0c2c49947078c7a1c1a14ec6bf05391eb6298821a8f57078428547a99266077405847a78c82252a3d2ccbd19a51e8618789328e8f077408f81ae887f076421f46c987ee087c36487468f3b0bdc171478b8d7a1c9a3c4c56510d91e0e247862e8eff273c277477d8d8a34943b58d371a9a35823bbc6d5112a1d1a16dc2db04391dae342868104a21a1c1c7848107511da60e084d08ecf18fc10f476583b224ca3aec22d0452158a2bcc93b0bfa264c17145758aea15e410d475797222e923a4c74913ca1d5a3adc42d0ea91d5e21d889f0e851d56442874b8e4a278439347498876227c3a0474587ee087c35e829c8e7f14ec1c5473b8c7e1224319470d88561c94386813f137a136a39cc47100851cde49d82f70bf91cd627481e108d91cce0d7897b03691cc62168725028613ba397c54f0c7a18d2396c1ed039e18d2390c87f0d7e1c8c095872a8e1724f443f87d90e151c6e217888b0e451c5e23e867309a915de33585768e2324cc0ec80b08e1b04fc09584d683530e2c0d4850a8e1724f419286fe8b0f161c1c4873c8e1305fc0be86dc8e0f154c31a444782f6111a2bbc5770cc904ee49a813512e604ea093c209058e0a9a092c125024e09d21b2c42506c91c162c685890435043e0878218893f127c49f4703884e0d92380c58f113e21aa23cc55308f11bfe49e846d0be61af429e821e8dfb14f430946fb8fba1f7c10d46ed8d6e18820b2c63713ae18ca0afc15f02ca100a192c82f1062087a191c32306491bae07381388dd305fc0be82188dcf05540ac840281df03bc2fa4131826225e409946e582aa056410e46e386160bb2370c585110a143236fc329076e0ec2223c1d7038204140dd43bd888e0ef449e46dd845e08c410c46cf8fce1fa410d46918fce1b3c31041f583ea07c4301467d859a334a33bcd2f1a9519d66978d44876b347c67983b48cdb332c66e4661994232ea32dcca11969194e63e8c928c9b314c633454d98a631b21d5c3ab0a9919265db8bca8c8f2edc5e8464587322e82314cb8d1741189e5c68ba687230e445be45b996822d6a131c26316a9168e5a08b548abf15746ad867d1a8515762a5867d1a8d152e2a5855d0cee34822a5c54b1a6115762ae83b50cda33d22aec55d0cc2337a2aec5490cb633322a4c3930ca632da1c9c3930c9a328a1c9c33b0c92325219dc2fb0b4631fa17dc0070aba31a2003c2fb06760e4c0038c1c85f70bec62a433b8a8e0cec3238be28a8f150c3228bcc8a87126c3148bb889370e643138ba287330e642af8b8e87330e442a48b7e87230dec1cc8b6a86f7098c1c88b5684c70dec1318b4280d308e4036817900d1125e2f6816f0b71095633a82550f722234474892087d3247424b43d79236151a022c3e90089097e12f869085a7097c56782d30a862b921bdc25f06f60f5c56844638936118a345c49b0d151a16342868a8db7354c6b346d99aa2359a36bcd531ac91b166a88d648d87349c69e46c19a4e34ea35ccce907a91ace6618cd68d5f330466b46ad99863352355ccc119a91aa664d8cae8d4f31cc64446a598ea3222351cc7519151a861cf8c5e85f32f5c17c469f97b20be234ecbaf17851a6e5d68bc28d332ebc5e24697970a2e62005c00b16ed1a4e0058b748d232b3c1bd425f8d22097c5544691954a2aea167cdb9059d0ea66db82ce872f36e46de438f9b6e36f2154c2a916bd0ce61548b5c80170aa40058b60855b0ce45a242a98d220e3c1d48397055a0aa4586469186722d22347c339168d0b3e6dd82ce84a336b412844639b3a118a345cd9b08c517466cc85d08d0f365c2e8449b9aea126a342cd73093514b66b8852c8d0335bc29644079ada101a33fcd6b080d19f6696854b8cee34721eaccfb07a90f2e67c83ca848733dc121854b1a09090e1218d128cef19b433b8cf10a96340233bc2431a1d19b666d86619992196e6598653993e1936648864998f6168e632855d85f631421cfcc23073d0e6e610839a872b307c1ca454d98360e4a17dc0070a9a157460c82fb185115762ae8c368a9b153462242f997d20be21becbe706f90d565f2835487572f8419d40078c8e0eac0038bdf0b462fba003c00717f9191e5e48645976a18a65cf86279716157e5bd854996ce0e665a9839184c62cfa1bdcae305a5098e2a1826307320e445828ae106f5098e1318b308a872b341ebcaa5156d09a651e826886bb28ec13442cf87ae0b3c1ae8dc6859f0b3c6e743d787ae150c1ae8dc48a870b3c6e6449b893636242a48d7e8937126c6c9452d8a5a361c2a48d7c8a5b126c6c84407880e36142a48d7a880f126c6c743d587aa152c68443d58486345a1e5c3cb0a96341a1e5c2431a290ed61da854b1a050ed61218d10873f0e7c1da82fb18610ed62ae8c3e873f1534626439b87360e7c17d8c2e873f157461e439b8a9a312a1cac39507360bec616439b8aba30ea1cac54d18910e4e1c9839505f630aa1cac55d18710e4e2a68c4685f30be41c985a317ed0e4e0038c0486fb0f541be85a317e90df60038c0286ab0f2c1aa85a317e50d560038c0086770ed419d85a317e10cee0038bfe86730ce41cf82ad16120e5219cc26316690b4e169839b07260df458342d384c62cca134c3550a5a0b4c19d82690672157a19fc54312710c6e18d8932811b0fdc10f872903ee) (q (ReplayFast.packedGroup 6 0x33841214945819224ca4a1c93300a602d240cc5e31031250656f8add019224ca448c8910d0124c6248893e8cdb31dc4cb8c78876b19b41da492f89c63524496cd2b1a650f861f0893a8fdf16543f7886a92571bc4443887487e31b541f849298c66274c3184739891e1ce2493c93303b202da18fc895063d249615a886a92472e742de8ba51775223e49a842f111d102e247840a86df0dcc1b7459b9782166c5ce8ba4924309941e284ea923f0c94300402f805e0862252cd551aae1414252491d9762192c5d94541926a070409a40e981d2150449a491b810a0e7247ac34f127e087442088f4923322ec69b491591fe2352489c4210579243e15389650541181e49f860f13aa181a485c089057d2426334890788fa1352480c8e111a923e647e88d485ab000c16a821c91ef23841c54147811602240a348f58006087a479c6d30c4123c602488a682e7237c46a414d926e05344b0814e82e305c40b9825a91df221443b484590fe2112476c8a5065d23960f2863481cb24e407280e30716237c49e4449926a03a409b433f85fa012c05840e981d20cfc49e40fd81fa07cc22448e38b323202137c93b05ee09bc2bc417591fa232a0b7cb6316ca05bc0ba821c91bb04cc0338134812b025410e445991fa116220bc93b082e26542b648d9841a21bc310481786ba205a3bec35d10b2170c6438c9919021df2156c2f116a224dc49a8b3d02ba0ab45ac8b6c8ed70d743b5455d90b2170c13487cb05e2157235cc8590d710ed62e18859076919fe1ae867e8a970bc42e1885904d21f2c2a58d4a84872164121468f85e21a3a1d5c7cb0755001e17887cb04d2001c63643958f960e522a1c2f104d2150c5e8439b8f960e6a350c7cb0d410ce6178833891830bc415642a985e20aa21c9c2690f960bc41c98cb485f70bc43e5826905f5191617882690c89126e17882690935152613487cb05e2152219dc26905e21f2c19d8c9284c709a417882628a8f0bc4134854687230bc4134839086f70bc4134837a84af0bc4134825687330bc41348399174d1a5e00586968d0b0d74342446386ba118a345c35d0d1514b61ae852c8d030d7434046c38b861b0a360c5c30d810f2e42c83ca87ab216467583d4917b170c69148bb8b8634923dfc4b10966086a1f9c7bf07e5193e25884b305ad00c6099803102710d6e1ad888708c9192e327864b043d22ce49f855b112e07d2458c307086922be49c88ad8c7e0a123f2c6d10fc922ae3b987750435229e0a4897f02a1089e13084030549088e11182270431228647f88ca8adb24ec17b856c913b23f42ad86348e03245c380456b8ad624ea407cc9d059a203a44cc3250fb6127a449c93b07c60c22448cd611ac6138c6a08d48911f19cc2d6488d84d20bc41bd84a30722179c5a8441792760bdc20b488996c605742fd893491030d746a788130db61a2c340885784a21a1c240885690fb24fc44a86030da221e64378873883a21aa437c6ef0de6086a3c4c8850f1121a61f383df09ed21863788870906720cc49f485f860e098415c485590fe21d2349c31b05c9002e178869310be2d3c42e88550015217e19c800a90bb057459d45c39a321fe468d42f19602170c5808b0310ba0bc449c485d81d224d22e1c93d067e2c0a1aec5c3127d09a6134843106b9216667787c119d9215e6df82ce90ab0ab4154484f83ba1f3a425c5e71679062649c863f0b8a062431946eb82aa1baa424c749024e0872423c8fd0fd62352363c6b10d8e18820fdc1fb0c011e0e49b877f0ab61e0c15a479d8f3a24ea422c93d043e1bfc35e82010e5520f647f87c6907726f426b46fd85a211f41524047906a26f437e40238046011c01748378e521cac218888702651cd649e873510fe1c8440e46fd927218f437e4835927218f429e850a887b221421e482f90ce2184465482d8daa20a220fc935111614fc20f4827910e1c92412c66f0cf210ca0fec72503fa1c8a088c1111269208e33d86730366041449a41df8716077c30a473f927219cc39f41fb83f6180a1d9c3bf07660ec2410c43b126e0774499481f85ba017436e478b87ee1e2c10f45df926e177c2a783008f670fdc3d9477d992e32ac65e877c903b0fdc10f86bd0e55206e47e87068f631ec4395425984b2087217fc9350bbe14ec17f89b50b690dbe1b789489033177c10f48179a9e1b6c3b588139ac634fc6a443ed844e088c3eb416996c605a45b243cd8bce2d442d143b987720f321ddc3bb07d9203e65282d39972333a12fc9390c26273c30a425784be095c169480d98ae31aa2fbcb630bee2d92405c86710c223323a4c06f05960a920aecb6302ba2d9216cccc505b2331a2ecc935043a1b9401d813a8aa31d443a441e9926e154430081e90bb11f16499808901611dfe3e289368b631dfc2d84809871e0ea23dcc9370ac2156c3dc480796c617c45b247e997122e420f1c9370a9e18d40f185d88eb71d443ad44e1998a138466347e7910a21b239ac93d0fc21afc43f87348fcb1ad431047e3845a08a410c47d782ee05e410c47d583a206ca3e9c74113ca1d0a3e8c53704351f3e0e081050365121e44284868f9b2d8c2f68b648f9730541068c168f8f23444fc88ce8f8b156c44b85610f7304642ec47b5861624ca3bec6b30cfa1ae467286c107961df23d3c63b0f4d1ece10f85150d76) (ReplayFast.packedGroup 6 0x23f43e348bb886204ca446c10109a520e641c883f1295220649f8a1b0435216607481389013284c49f47d5994e32e23e5c1bd0fa91df61288481101119d649f8d3f1a9219d23b5ccb912ca333c48c89471a9a34cc6b08d490d163574128852d10121a1e343848086770cec49d45c396f227ea2afca050ed50dee5bc8aa306f515765028880880f269c502877c86bb2de4551888c85e32de455189a711761572134c9a716f22a8c45d835d05e2170c42c87cb04d2157c203454b934e2de455188bb0a95194e4d38652800f2de455188bb000d150e5518b790a851aa64d386a88917269c2454393934e2a8c5bc88bb072519165518b790c89126e5518b79093515264d38b79154622ec2a442639546098a2a3caa316f2151a1c8caa316f20e4212bcaa304ad128e5bc84a287332de455183988d2f2de434b400b96f2002c5c28b9a84a328141284481940a1202511c9a7192d28865bc8b82943f2de45c04a1d934e326250dc4ad0ab2180a50cc3f70fa513ee49f89030fb210ce36a860e87fb13ec1fe8432942f0c3c21a47678c7a1d9a50ac0e30be9284e48186c283a704043a140c581d20e2a03ec1d3018a01f2075c0eb0be90cee185848485f72de44d38aa305f6194c336833a90af2814345885694231fac49f4a0f84ca26ba2edc7eb0bb5283631486478c8e0d52504c935007e2822505c7eb0bdd282649a80e3070204ca503c87f0fc221b218ac315001119b63368c62940b24fc6d389051b51166e5d5859a82c3245c3f588d282bf057c0b0825a940713644d984dc8f4324ec3d082e48f5707b43d547d18b26042c49b442388461f4221bc38b086e1852077c0e301dd276e06780b283f31eec4ed41f783ee07e43dd878c94030c2c49942679232353208bc58f0bb5043e08b810e810f19241d54069810e099c03449ff8cb60ed24fec4410e8525b6160896d058527ee55185e7126a05bc4a0837a840b076439941f983f2081430349f58f82265649d82e9132a17f24f7c0e7026d27b61bc87d293c32a8c4f041f783ee07fc30349eb917a31ba4f4c887068d279e49d82f70bf91bde37b86f90435279649e887f08d9278612b8aca93b7109439449d9912e1f64438491d8b2a14c23afc47513d218023accc85029631dc63c875f18ae1d6448e89d586aa2eec5e749998572266415d49d1901e251a414c55b105126362e2898c939f038c2fc435591760d521d5c8bb07550df645d837c8d3f22ec34f42f991760be217dc8bb05f50cee45d833a939b24fc47e86c2805f1f8c01748178fd6225443a476b9a7e24fc1cf8d4d102e1b6c699876b1a56138c6b04967927211f44b349c983ae06ba4e2c933138702244934925913e2492028c2c300a20ae24e0c42f126926fe470876f119d26ee29b8448937324cc02987a88fd32efc2cd85bd0fd126d64998053017523960d9849911c910b61fb8515085a1d2a2ebc9370876175a325c64b127117fe5b185ff16c91d7e63b875f18f10c0649b81e50aaa0c0233acd5d1abe138c695867484b335546ab8843134903ce63b8c7901e609622d9c5b5136a16ca074c0e91271175621d85e30ba926de002821e80e301c41a344ed98ee13b463c49b18ab214c24d7c277119526b61de83b711a526ae044830b057126a6291842b09a5148628d8521092122ee5ee867b17b50aa645d82a913062d62154c2a916e1260e5b18b6516a2260c5a749a7991e09dc64649a59aaa229c6ab49a392720d1c1a0897301d224d4339838a9343225449f499d9272237c1c5436589660d9230bc93911c211f40748669071517ce104833c88e724f430b89e30be5056e0ad81571291010e239804291cf252c32088e70c29266e18d8434932f21d44ed886a932724cc185802892cf24e4470867312cd169e2d385a907150c9e2b183270be9264659e85b9126a2db45b7815d169e168a24cc4990365263e49d830f0fc60b924c6c1df043d262e4828602931323f438387670c691c6e49b82b509bd1b0e49f855b112e180a13bc27712751a7635b871a82cf3574296416182c2059c20146998d3a1a645d88bb3175226245ce44e9927a237c27446c19272237c0d4419d89ae067426a40118022005413a8217060e0ae21eac3d50d850e561ea86c086ab0d541ca433986722dc245dc2a916e51b0e45d86c2873f22ec69c42438486332c671439b87361f2c1cf8c6092ff0e6c62e48bd8736316a121c24311790f2e67383ca8cf719ec49c495981b225624b0c4f112c125f644b87eb0879226644c893e83d307a449f49698f7625a218fc31f127d23d6139893a8dd71bac49a47e58dde1f92023c0471271208e3348822822319a433d8673022206ca223c3df088d1a463bc8690914f0d4447a4483914e24da237c46f0906010a4bdc5370afe14c2444c88916c916e634785b880fb24cc03e80b692ef07940ec862e92eb22140fe49718d7e21fc391496f863617f24b4c47d12d125ae215872892d31afc475878c92cf14dc1c5496599ca0f2a4acc9591279258610d82b50aaa255a4afc885085e1c8a4adc76f11c220f24a9c76f12a52566192853d0c2d255e29c853090d31fac434495583f6087a2ebc5e30bad254e16b88e112290c9e193832904310bb618782ec92a324cc05b896101711ae635c86c0929f138c49f437b86f60e44251815d169d25366678947917a)))) (q (q (ReplayFast.packedGroup 6 0x24fc4818145062604fc49f89030c561b3209fc25d127211f409f88e10c291b363cd860286270c6c49f89030e0e1cec189808b0f361ea44dc860300aa15645024313927e240c383813f0c65051649c847d127e240c0a2825d027e238430a413f863611f449f89030f7618ec09f842b04fe1d9c36686bb0c1e1e3447487c90e1504fe23e83df0f76134c189813f020214944a186d2862724fc48187670d9a1aec18986f10c1e0804394470b8f8612da369c6f10fa519e649c847d127e1eec39c84d5084a19e42ac89fa8d8703e410d4247848e092405846798dee1ad410d44a38946189a337c025127e24dc3f5855b13f513f61ef84fc8c93259452e461f9aba1876340867f0ef9174648c8d331a9a35246b08d5d09ff1a041ad44fd82f6081225dc93f12061b4c3f686c285a70b4c1e541378272257409b42ad855a287a25cc991143d125613983df14ad043649a81c1021a2822240c5bd17750bee49b8b5102ba0bea237c93b04c211b617982e887e72434441867907e50fa63e884e4819f2b7c0678adc87931f8442a435b88c619fc12885d1072e12041674111822224f20fbc105126d04461a38973068103be0ee81ba81a7040c0774025927e1fac49c893f1276009450d866f04e624cc18589e681a3034406940518ece187c30e81fa804b24fc3f58025127224fc470891711f1009649f87eb06b624e449d893f126a2684499830b004a0f7c337402588da2384028817b0112233c38883c904c20092028c93911c211b4499830b08fa1eec49f866f04e61bc40c1818106760e8c1d383ad0ad6014449f88fd11c224cc0f281dd126e115c44e81f707d1014624a80d7000610ac39087510e6a209c4d185f901d2039c1c58051022211ba24ac30b127224fc33782730bfa11f447e88e1092a27341468912892b24dc41185c5131a1c2c4158507134511be041821888db24cc23e893f0e6608140f281dd126e156c47088fd113a07dc4bb83e9828a18fc3b384950f720fa407d84bb09710ff649c83fd104a18521adc93f0fd624ec4d0893309fa24e44708a1b061611f449f866f146a23f413986f107460eb4488890d14ae17f4236877f0c7e11bc2e284ff12d219ec0748823080a19241ad85030bf11dfe49c847d127e23f40f688e10f760fdc28a829d110e21ec4d185f90a0e03a410f84ff08561e9c29184da89fb24cc49c847d0f7624fc49a84fd040a1ccc0f281dd0cde24dc13986f10ab6295c4708a3511fa07dc4c4870d10a21dfa012c30b135610d404180250fad286e1f383df11c223324b4c93f03ba24dc2ad86c312ee1084045828d058113f61ef866e83db24e447084fd0c0207840f684fe88db24f443f846c91cf0c1c3ae8484905724fc47e8a1a8cdf23844a54649926e1f9415a45dd8b32292228cc93908fa149c29488e712711396472867b0c2911b623e87bb127a1afc475896908da20ac2728a0309b619bc21585dd0e1503ce12080f2892329ac49943ab8c920eaa1a7cd551aae12441a8834f0a31276643f89d882fb040c0be4a8b86160ba2544c34f068d2a1e18585fc950b0e7c6a64a83940215aa198c055066129ce0de81ba94af295c49d444389a2110a324ca5b0c91170e55a8b3d14e6128c00285c2823b047426a499988422662540c843114d288e59e8935126e2d440ae8a6891c7238c5114a7f98d629ba53ec0c7129129ee16b8a79856a174a53bcbd306f929d65b68a1e94e72ad459e893509460dec3e6852a94e307640dc4497892e2d92537cc81144529b647088cc94d7079c18e4a698b46128a049c093043914563dd851494cf21c44ef8874947f1bc451f4a65948a355a531c28f02a129862518b9294bf1b940a84a5d87aa251c2af4a5b894618a2040c2610806020252cc30b1265295e185856a94ab154c421849e94a717442404a5184c20ba2527c629010d29366408a23194907a63dc81e8949701641604a4999622ea43f48bd306fa22f45d28bbb0d4a31bc5e78c8506aa287462b86a918d6101a161ccb91299020616182bf042a020204acbcf06a9014616180510129034e0698948842f02242f44203842e080a4aac7d910a9151e2a383aa83d307a44aa4a47810a02c2522c34f06a20872521c7d90a0514561fb8514948310ac3924a3f8fb228fc44a89df10a928fe44a8502906735544198d568bab175449b4a3d994e32e41668cce92af15644ab4a3b8fd6245c51cc58511dd1c2e385893c946f1d4413f417d82fa03ba27cc4f907f91c2e475870a946b23844234a338fd6245c47d89009463193432946b58d6a23ca517c33b126528b647088cc8c872ec43218bb2945724cc1b1836112760c2c1724a29927e23f44404a2783b206ba477c6f111dd1dae49a842f110a076a062c34706860ef406245e38a7e0e2a214c9350bc610a427744d9969e1dac49b411d823a13624fdc9fb127d284e36a8a128087123c021476b84c61daa0b3c6c51232059a512c7bb0d7e1c8a3bec4630ba21df242bc87f0de221da3b5c4a310960dea2f8cc6318b2052c6358a1d11c632a43b544e1847e1b920b3cd4d1a6635846a4816710ad0b566628cc705b20b5427045ed8bda17c410f4a1b927e0c94307849f0d96154c10f476b997a288c6698ca50ed528161fb89ec93f7240c18f45158e9610ac28a430984c20c224d3c275086922c613b88b09297) (ReplayFast.packedGroup 6 0x24fc3ec813f03da231c43f86f1145621d207ac1ed127604fc14083df01ea094c125843481eb1bc449c893b03da04fc140893f07be07ec49a82d50eda1dc448186d5110203ec07a80f90e7a24cc4b7884f09a21ef42e142d583f607b409f854d118e16645e38939126a057459e89e10b7229d45c38b91124602546278c5718c631ac5378cb1173a23041548b9717521fa453b897f02961fb465e867d00161a641cd8c710d461aa43598cd912ca0f54378893b127e0f7c3ba8773056a2d4451188f9152a28f44a38a2b1ad20b544aa892c85ab33642cc8bc71272248c04a8c5718c631ac53788f9152a28f44a3839f1a7e353436d85bd170e24fc49a815d173a2cf46a488130d02118c1c78a530cfe357433a8d551aae0d44421884105aa0ed41c987cf0c910e4e55a852b07262b2a2a6c1ed065224ca1e4c6f10791101e04385bd127107b649d81ed0fc2101c1b083e70a99101e0f681fb080e194a2a6c6f110a9101e3b98775056a24e43f082771b2a24fc47e851710ce35a42038a571265101e3b78bc7126a278451188f91272057459e88c116a22d6453a8b871722248c04a8c5919b22e741548b9717521fa453b897f0296002c34c839b18e21a8c35485dd1276092c45841ed83f6194c6ca893f11fa1fac27b8911121a219c43188511ad224e449f88fd127621a43f58d3f1a5624f45e3893502ba2cf446087730eea0ad45a88b5914ea2e741548b9717521fa453b8b871722248c04a897f00161a641cd876f196209dc4f88cd9020a166435286af189e315c0a58c710d5211f43dd89e103da288c52388f901ae173431f854d0cf6184c20380e9038a35546ab834f115620fc01880f507fa209a357ca571265194e3298938827f28ac09f465392b6238440580248c8b24e432285bd010d19260ee89328bbb32c462785dd1056239c35745dd989e20ac54a87ed147a32f433e86488b8719ec483456b8cf611f41c5455f98c62e7462785dc83f724dc49f88a903f61a242c78343927e1fac39642e1926e24fc2ad87b9049318bc3298634848f1a7c39942038452080a0fdc1fb126e24fc4548a49150e28bc0fdca93149224ec49f88fd04ee365449b855b126a24e40fd8a49127609dc1f18a5905c107ee6b489a114ba1fac52c860103f610d42b586f50abe21c44ec822d0492221c49e85c303ca1ccc19f8769048e017c3f1808b00b618c43268342952f060c3994a9598c616645184a2f87ba0d8c517472d927e23f449b855b08ae22743dc865383321cb2326c63f1501170e49b855b0f7226222afcbc7127216f45ce8b3d11820aa45c38b9517522efc53b8c4f117a24ec3b78a5900161a6c1cd8cb119b209dc5a78b59126e318c2cc86a718de2b2c64282570d52168c3cf8b911246025462b8c6b14de1fb465e86b30cfa25941ea855f128e28f4329864d11f21cdc2e14a9394921dcc3ba82b5126d13c635f87bb10fe21c4391842509e10b861b182e0952300143b34a8f92761b7419d4a8d83ca1cca543c7750ee623244638a7894d70254532cb911245297647e8868949f1da410c4a49945604fa523c6f10a2928ee13a891a946f163c48b87010cd2193c2a145018dee1402396c60103f61cb410f48f9973a23e2510c24107ed0e5e1cb82ce84f30f1413c83b08b0f01542c34a1f81162542077c56301dd18de1fb86368a9f1a242a7490b84e6242a50ec44106c9284e21086d51355242e185890a9413246c36e4a05999e0f2a276c97f18dd03ce07984ec8c6f10ec3a1454f8a9e18f431b49c7865a0cac13c891a8ac3158449b49a387ee1b2421d87d28f5b1c143d6499195be133456e498b8f36262c210862f01160b02485c3c512152636045845692ef189c24045618e0a086c22086890ac125ce2ad81fa886724fc47d8432871f0e3c1d446378c6e271c397496992460252484c7bb084a2422176c22105d903be0e0810501dd257612b85a292b331bc4abcc850fbd0b8e17982e28ae3158c2b8490583ca06e247cc939170e16f452748e9989e20aa473c7ed1979236665f8cd291070c2c41cc08912a120ae2a6859914dd0d6e6ae835a808712c40214497892e2d8a242cb630bda2d92193c93b060e121200ac01500260c9a34fc93b130e239a1cdc69f07350be617c839a8d431a7c350482585f21a821cbc251072d0e3e128838e8d53287435447ed943a32aa3efca1d19510ce619c8a2085530aa4510437d97aa0df23cfcb6f143d1e6e482893e8eff09cc54146cd8d9a24ea3beca8712751da6523893286130c2449d475f912a28ea385c0db12b1125605780d511b108ce37a82328653125449d417d865205f2369c7df12ad0cde0748336827f24e4012893f146604fa247c48f0d121152366c26b05ee15e233cc8391aad19be3e9877700aa0c6c0584647927e15644fd462b94ca35522a1c6890cc9124e49d8273150d0d56509893e86272eec323407d80fa24ca0a2c54306a904fe012813f12b624e209fc935027e19bc3b48932827f24fc01281450cde04fc49a810512760f7c249414591f61fac4df8938827f00940a2893f0fd604fa0a2c95b127104fe49d83df126a19bc082893f004a268449c847d126607740d788230cf204fc1898489028a18f42a9861903c21d7a0a2c1450de20fdc3bb4313920609740a286f10daa1ddc51b879e828b0f7c473413f9272)) (q (ReplayFast.packedGroup 6 0x151c0a28d3f0be116960b2808b016e26c41fb84770a3e186426980e90b4a22ea4d8c9b1073128ce499830b11fa104c31a808b0a2602c402a88950e850c8e10c8323142928be38984d293631ca407484bf0c3118262ac89b10c1218d242cc6630fb623f428b89388a630f8c49d44098a62102442c43a1877a0e844694a2d84e626ba515c937020e079c02685ea886724fc44a8432943b1fac44a886a814b02a405288738fd6225443944e989d224f250cc8fb1195285e03386309403251c1668cce8e0714ec1fb45838b061c0a4fbc7e10a2d27ce49a87d10b1e04ec373893693df148433c472b88e2280a233c4670e55275e21086d512d92606500899486bf0d7c0a641e183c21802466c40304120a822a6c3bf0a9904de49a80e702aa04da011c023043122a64558a2c89b310e4279437b93c213621aec35d06f624d23b2c0550eca02c241bc8d109d5192633d866903610ce619c8b630552230459e8b3b13022d9216dc2db12790e4648b8648828b0e440a243998f6220da1c8c3910731177605385dc8fcb0e4445447318e6224d23eec3dd151d18de06c86368a0302bc280400d801a28ea3b6c0d50fc90d96052836488ff11fc49f41698fba05a22c6c58d14391ad63b686b4802b1dbc519400f801e00523b8c8d313e62332033c1e500cd0fae3b983ea87e7236c1f940438ee2010a173c7c105cd0b6616c8cc4895f02a406a88fb095d005e00d80170245007600f801d0245085e10b8932907320e449949cf9266079c4734857912a215a4ddc9370092054401a80bc93670f1c1e0815a92f3100c4b64977910a15ec232496f8fc223ca473c9330112264a098c1311269136626c88e692d7227c47747e5926a159444287e48d87071c361495985ea0bbc0ad4953863626522f9c71307ee1c3c0ce42db948a17cc10e42d9998e0b6416d492d92760f8c3ce490d91be234a42dc93911be011a1f8c3f11271205649b81dd0a5d03de3cb80f68fcb14dc447478f92760f8c3c7479392660c3c029833e8f1f08ac47b4737913e286237cc2f700da0a7a2e2c3f70de229043a2446793661c9a1f8c4770b890d9637c841d06c903de49f87eb13f609dc49d8d6907c624fc3f58809126e047c14780f705ee1cdc3ce831b0af20d8c1f887e481ef24fc3bc827713e61dec42d890d125a20542a9828f127635a41f187eb101224dc08f89531266077449c882301ee0d8c16e80550fa6106c3a783f70a261d343e4878f0f2611dc2e284a90a3615ba07bc4251336119c3bb873d07ee03dc0ce495392760f8c11588f7126524b649f87eb112a183a486c93f0fd6191c21c485b9ad21be442d8a289213053c01582dc8abf157c0a4c9790291241e16582a2879b0f3425c47e78b0a1f9a311c62309ba135c16887c1053d23de50b893a91e721fc27a48e7969e24dc49a8b3b0bce29a2468c3db127522a61cc809487971b141e5488185a20a7a43ac8f7127121a602a873c89d314fc27447ad927a0ddc3b0c9cf12791b3e10d86cf0a721eb227fcd3f1a6a352433a8d6309fd19fe0d487ab043d0bae33f876105d5016633d81c109a9012e02c804b057d174649b81050ba10f36347893716a22d641e6485597222eac3f44841803a005c03f8403057d02e6499807f149602e22f1c9390ce6178a240c6f505c904e6443888502710e664f0868f16b229d45c98399090224e241fc933061e26e2413c93306161b7404289508d5f09dc357480b8ea225aa3f2c93300aa077416e47cf832e05923dec2610ef919e633c8d54826f04dc49a46ed989e2a520b7c28f029d05a636886ec82472d8c5b2816f126a179c49b81690245019e04580b080c30184033814c8f73100c48743bb926a100c37389ee86ff0dfc1dd47a187a20f644a4478784d626ba3b1c6f1110e0ddc40b46139272237c309475983b21f5c39946db927608ac3d046af92760c2c4ca467f8f4e1d8c17546538f7610bc269464985ae28e230dc89510ed13be21784ee80e301c42fc45dd87f226c22b8c1dd0ae1157e0f2855e840709c410145d989161aaa2e8c15b029d172e3d3861a872715644bd436d91c20e4a0b1c11f07c60db2091c1630439046e091811a8b870194039814c8abf0a3c2e582dc879b0f3442e8a748a9b0f0c4a4431587860c521e6c5b914ea0f343cf450187f223ca1e5ccb1147a19f44a383cb0ba1046e08d821888eb1f8448a43fd970e2e444bb893887d71fc43f2439391a227dc46642d597760df2140c60f13ae11d20fdc8bd12b103d637880f482c324cc0ee8768827f197c331886a81eb05844d080f5145607ec09f4253896624220fdc7750ee610740fd424b922e254a0fcc42b09ad05864d080f51272238449f814191fa058207aca2b028204fc07a81f883f72324463886a83f3232446385d28033006400b801b0bb1050649d893f14ba24e40fd813f0eea27c449f88fd1b2a03d43f588d31222243451581410da614020a0c93b049634ac6b4893f0fd62f1c49c85bd173a2cf446082a9170e2e545d48bbf14ee24d40ae89e10b7229d45c88923012a25fc5d2800b0d360e6c3b789f104ee336469f810518c631bc351847d0282295c4994141989e157c37888610f76315c3ac8d551aae221c354883f0bba0ff43c388f903f21ca451188ab086205044dd83ea8497092c45841ed990a1aa207ac0f5127a) (q (ReplayFast.packedGroup 6 0x142216ec7bb0df505260a482dc8f231bd4479477187c6213a138c30b04e210d2352c937169e179c1fe44ab90aa29da076c937020a03b20e8c87f0d6e12aa09ac7c10af100ae0e88a72804f009c015813486f70dec3144315871a0c521acc6f5110e0d6427a46a38d461a943368c6e82df05bc49945a393c2168a3a7c20d0bf105be0b789e08143028405d47318c7a144c3a7416f8ee212e4398816f144624ec0d68181030624e413984350de21b7451b4771861624ea3b2c6f113451b2637886c88ea70fdc3a7ca4110391cf600f801b0f7112f64058751085612f2398cbc705b202521fecb5914e905be49c8b8707fa05ec0b7472d84e6284a394c9170e231fac08b430d87c60c32385c9330616270a37dc42f12e91bae5d48bbe89df2214277465198c6166453f430386060b144b6463984c225e231ac8971051186e49e87d9064a087c35e89e48c231e6c1e288d281db03b40aa8370826303a409845d18cd21742100c20108cd07360e6893488eb245c23a46078cd202da2fac21f0ece122431c45f1926a10bc2d54381922e281a040c307010100f649a8381007a24d2241c58f112e21aa1c3c93708062424024838702be120a01ec6eb0dce100c01e813a8bdf1fc436884948ba311dc50145b1911614fc44745ad926601244ed45a58e62087a2bec3bd076e1dc2103c20b0af9080e10382028ad30984093454787f228620e6c42f0b5903ae212897081c3038407541c9839207322a0c21b10de163229ac845127914c649e83b7148a139c1a280e7043913a621089cc89cf24f41048a8889bf0edc42444cd80de241a263c21d0dca00ec2a044bd93c61c920e6c1cd0a15107e4b9893e87bb24dc3738370833318d40cc862e879b1ef449d43c1926a10bc20f4383927e240c36a861086e324dc0a7896302a10cb62b183b0865716142bd8115139224da140c281127d0b660bd8939170e29920a2c7e1028909f649a857b103216c2126c03300060b6210bc93b061611ba0f8c93911c211f430a41bb85ee089a0d4c1e50d1206ca0cfc79b098e18ba0bec00d127624cc25884b30cbe196449f817d126e22941fc81470e5a1d942ad84de82fb0c2c499416f973a16f4506414591be1dc203bc06b00ee0e72072c88b09d1037e4f18728801b003449f401392760b941858932801b194400683dd002605ec49d80e50dea08c411280df04fa051425884b30cbe198c37d8856828b24f41e284ea82530e0c1c3894881fb06dc26440df896212cc49c823d065a037c0be87bf01d224f435b86fb11be06a4385838b07ee12fc261872881cb00341ee833b126502de49c8477115d004e00689330026060c0c087dc802712cc25884ad00261964481800d1266077449c873b0e0e24ec25984b1016e039411583f70dea03f42ac862f0116225433740fd8026240c00683dd022624e436a832106ee06ec331821b135a10e40b984950bf204a4404836302de0c7a072c32106ee0f7425685690c8e0de41fb86930eed02de25884b30cbe198c49e86fb10ad025e49d822b064d004e00683dd0cbe198c3f5893306761bd400983b7127a21fc30d4013801a24cc009893b07ba0cec1178113046215c40de856306160774132898105de0bd43f588fd0ca2196432f8663012e08c4177826505920a2c1438a09138e0ec41e1837110ae1d8204bc0b705a203f42a683830786225449d830b04ca0f740898145065a03941d880970be905163ee8085057e0efc4c58959051e156c0a640fd87620afc042832a816f24ec499833b04620c2c132898105de0bd450489c7054208f41d887bf07860efc2a686d1092a25641c188b3029e225404bc28f1315004e3f588fd001a0f74331893b04e612cc4c08933067608bc11889390ac62404455823d05362822006c7eb126614c405b81d71276044c00681bb09ce05e436e830b05c900360cf81bd038614c405b893912761944331830b011226e410b88390e22015404b80b7011224ec185871100aa26e410b81d711ce067c0de81c30a62216449e83770cc6044c00084af0da2098417289810dea0bbc47e80fd051e0c8c009800d00d60a2c15f83c7078225644a48383029e227c3038743148a051204bc7bf047a09d44c084350dea2824168828b012e275c3b88a1911b6235c3ca87910f320fec39e874f1146133427c83ff095207c204bc23d0616085c13a8a091072025c04481d711fa0a2c15f89d7078e0f0407e8949051e155c1c185d083e314d41fb41458ea6093207ec8950c0502de42c893d127614c432886590cbe198c08988fd02ea234c4d78187126607743c781450382067c49c84b31036182407e821b000207c44c0830b086a08c41e687c112660a3c1918085112a24cc18580b1016e01543a183f708ee147c5178876879b104c31a808b0a2602c402a88950e85051649c865f0cb214c4331817511fa234c4d785ef1266216449e81dd0966051449d82f70ef9051655a81131596095c34782a90f1e224c6278187193a2e741bb8d2b19b224ec6ca8651103616f430480fd043610e40f881ef13020c2c3e08b87172a2ea45df8a330ab62d441e68b9112460df445e85a5059a32c42cc8c6318de32143ef8cbd19a6259448c82570d1e0aa400585bd0d36313c5ca8ba9177e1a84353848b0d561ae4405815d0c7e144c26489310f6212f436b8b3d15be) (ReplayFast.packedGroup 6 0x8f606c864a846f206429d85b683c70f9c49d41c58df208620d3c77b0e71052e34c814a83371bc4380414b89560be2083c89f0a05040e12b868e817f2e742de86ea80df02fc03780aa81df02b42bf85370bb9016649d893302060c3412a810301de24dc46880590ede24ec499830b0eea1dcc13b822f0462041c2a0823d0d5e086414d828d04d9041e54b83f50db903be12a893300b2040c468810712760c2c13b830d132a08bc118893901de158c12988ab047a0a6c5044107952e1d1c0c087dc8207016411b8b3d11820aa40058acb04ae12e45cb86990ede24ec499830b04aa23244638cd9196227c43ba877304ee35a408188c70ee61dd449f86f110e5040e5e384fd03360f7c1948b9d18c61ccc19d85fd189e2ea41d3816f05b21bd43e08599104a1fa462b893906fa24943538c6b117a24dc5118a6f029613443fd88f90fda1aa433d86ed197a07c41f886b30cfa18f4289873512ca0a744d283d51a5634fc1e5404992660c2c29780490206041c527419b92760f7c123404b926601fc02580b280b324cc12a88c9118e24ec4f887750ee60f7c19d81dd0dea24dc0cd8925022608bc118893906e6158c1a9847d034e071445580fb00b1069e49981dd126e07640f2834283371dd44998773127609dc1ef830b0bfa0ca419d88c31192231c4f8893303ba24dc37a87050336069c3e081d903ca227c1ac81e3127219a433285cd07ee1efc30b8555060210241cc86bb0bd90d4e2b581b0865b22544aa40598f76109402c42f1927211f443a423792ce095446488c7127627c43ba8773115608dc17882550b5223242d088c711560dbc1bc850c85e30f3c37a82f103821e24089822f065a0d4c49b42f18dea24ec3c486f507be08dc112822f0ac61eec49982f101f61efc3998747127217340f285df08fa0e1a178c7bb05e10f3e49d83df067624ca1c3c5a708590de633d8237022624cc1b9c93b07be0cec0d8822f0ac50dbe333893884ab24d44b3877506f21dcc49a85651156232446389f112720954194893284ab109c44288ef04aa1d2c44d84f904be1e043c2856686a70de444f843c8683126c203432d8ae224ca178c9390ce611f438b842307150aae2d989348513155c476428381fe223213cca450865083e49b81e5051e157a0f5c23907f21b5410d84390d6a125437c406b80d624ca004c1eb07860f4c00441e992760f3c17a85fc83a70a3c50a417f9282033c2d7852a81bf1f042fe406b80d6245c378865f1439029e363876680d7234413284b10966124449d833b07f20c2c4c086f50f8201ac11e85590dba24e44bd893501be24f419083b706ee22540538293050e0cbc13640a78bf203a448e406b9276234419d8231045e1bd418584b304ca1efc03583c501120a24374883703d20afa035c7bf00d6234419d893b09221bd413289810f8205a445c82f080d705fc3df80a7127a0edc13288fd055612cc4e588d1092224ec19d84b107f21b6c4c08279051e154c08782a105a21b443e086f5050607bc358806b110e0ddc49a842f08a6134c392820f0ea20fdc07e81970a360594346865711aa15bc49c406b85a224f41db83210dea17e41a3889501d2074c168806b12721864326860e83a71b743d689351272186421785130ece074c2694283927a0edc19086d10dea188445c82b10bf203a41c540df93960a0c05b885b097e0fdc06f875285e31adc40589cb008e02dc17884bf09910bc635b880b139622bc0238744821f24f43e086f50616099410685ef052612a445c826d021e0ac644383771382117a136c08504da246a087c93d112a1bd44058231045e1b74087893d0642016c1f883450a0e087a087c10f126a0fc41fb87b084f312c425983f911fa1b440af426d874e0afa0bfc93d076e0c8446887bf0da205fc49d826513020bbc17a833b045e0c2c25884b307f223f416482cb050e0a2c13683a70562246c4a8811b025201840af426d9276234419d893d076e099411888d1064208bc196415f912a180a094c93d13420d4c094860f068e032c52240618ab60a3c0a6806103d6057a030c28f0ab601841c3417f9276234419d84b109660fe447e89370ab622940bf87bf0da2180a0f4c43904d905fe49b855b04620fe446880d5047a1b7449c86cf127a0c841db81e902fe09e2155c8d103a909ee2a582f11abd075649d830b0ad9030e49b893d04ca1cf448782c9058a030c1d8805b00ba17e41a0837304f60e1c0ea81eb06dd09ee3688500818724f415583c305622544061827b06de01c2280c35113420a020f4c937114a156c34481990b1207a2248c77f12750c8e292851f0f65029e49c88e1014e061c48b8846814f1d7c24883eb014e0c8c006893489230fac10d83f912720e4c0be8934864724dc4528560821f043c19143cd85ee0f321cec93300a61242144c93b04e624cc468898106760a2c14482310e12271c1d8426d82d224f203cc06b00f209b40bc839c8953035421c850088f711ec31f87a3095120ee217819c907323444904829851e27ea404c91f127d1fee499807f009625423dec93702b604240a64343927e225c1a1478b89d20ae2393c7bb1015175e3fd87ff0e4d170e445878a8b0f24dc0a88587029d01862e180610681136e41d84da8bab17544e985d687cb0e3c1f283968f731bd4174464b81e2192a284c9390ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x26c05d40b380b2282a025c04b122e24fc32a82f880cb14ac322406386c6207a025c04b0b9e01543788065127e1954031409992b2015a031c917021624f43b187eb112a24ec0f2893306161da41308a1d028223f41de843506c61b74107814900c614bc07188290c02180c16d84210171019649a875f127d012e1ab8935122e24f449d826112660c2c02a81e50ed2173c378893f0216056c02a81e50b9e0d5c49a89170de224fc085893d0ec62254025815501ce0544032847f0689012e378805503ca173c49d833704c224cc18589e706ae24d449f891708f6165407c810b0fd6225449e83b70cd2012c08080b30662112c1eb88fd00a202640af8209058e0a8416881e082b72874190833b0fba07a44ca836303020bbc00484010766056a0afc2bb1265026631683190c05012e085806b076e24cc185826103ca19a4501815f05a221cc47e887d051e083c0a880990dce055c0ac82a10dfa083410482ef05ea0a6c10e854d009511ee2ca80f90b9e24ec13089330616279c1ab893f00d61fac44a8001083a11c40af81010662112c1eb866911fa078215dc21d057616b2085c10b021228721abc75f127d0cde49f847b00b224fa0f0c0510c320d5c0f0833688ff0c843fc86550ba5016648b8059146902ce499807f128a02ca203c3cb080d0aee045807f057618c2171c93b04c20b8a239c77506d911a65c38a5a839b073449a4449844a0bcc37141cd8a7e0732214c8950fdd0ec654886e483f304040fc43858a7a11ca07fc0ff09b90d1e3ed890c8613112430c42ed81161ea215dc28f14bd0ade37a889510d500964d0899700490ace37785028563221c1bb84f485572d3c49b810304c6126a0f9c4f700b223520f5c26b05e60bb20edc5211262148c33c41c5854e243c15082d10f8219a426a4197926a0ddc09b41699282048a0afc6690e5504a617782f512b225241c28400823702fc5c48854821f24d4442842881ab181c49c40d18576267c160409792760f6c04b40c3926607744da40af87be11ba054c93506ee04dc26f4077800224fa030c4d3032e24a201bc51f08ee134a000c93b126623440008231067500060f98541127605a408785ef0dde1b443f8862111fa24f41f583b704d624cc19088d100020ac403580370236045408486f9126a10bc33582ab03b60c044f4403791a224cc19d800111a2150449982b100d607cc49d8169127a09ac01b888706ee24d4217866b015e07542344037800223442a08933056207cc49d8169021e17bc36887f111fa24f41db83210bf20d1c44a815f0c1e117418481c5127a0d341a5800111a224cc158806b07d60edc13583210fe20c2c01b80c300b6038c1d8893507860adc159842f12a20a9c31182f501a100de499830b127a0d3447e83eb0dde1fc436880010152035410c81eb010a01dc4a88037053e0a8417782f5059604a403041c591a215040b4893d064207cc1f5800112660ac41db87f10da223f444a860f0612117449d810f0bde09ac23f80c3038911fe468893d064224cc1db85f9068e03a4158806b04d610343b0807712660c2c035826b074e016c4208939104e2a0428f85d0855724d421786230dde11a444387190bf220ec07484c9027a0aaa234c42f0dde11fc3e0830b0bf902be05480af08d2072c250447f9076129a03bc93306160864504808500ee0b444a88a810a3e280a087c93311a2000419d8231021e0ac62b18746821f225418487f111fa1b44301828f08fe183c49e88d103de0c2c2b987c105621bbc40588b9076e0c842a988d101520c2c2b9833b11fa1fc4143810e8aa717e41a380e90a0e19fa184c669127107ce49d88d11266089419d416992660c240b481f3117224ec2a088d1061615cc3e0869d126a011c2a9887f0ea5154e49c83f10cf619a4268454b83322262184c8d10611150649b88a50fe21b4422ec8fd08b914de1bc8a5b1282125a286c8a513f9140e35b8690898f32c451e44bf8ef222821e9c1ed07120f4a25cc3730d4a2cf21e0c3c1127512ae4ae8a5a82072d3c081440792ae101c1c4c66d18d50c761bc8086805324cc0448028809f24cc027831c824b049421a416384560e240b144a982f620e224dca6110960dd20e6c9351116073224ac62b018e1292248c6f50fcd11ee48b8a0a86e70dcc53a879f1306168a237c1dd035d05260a4893688bf24e42de89d4887b0f8c22d442d91fa232a213c43914310856183801b042a18e2212c6f505d10f06183822108dd0c461308848844f19cc1e0412780a60c4202bc261044e049c02b821c88472004402845e84af095c53a879f13062572081c10316b21e7c3528b3d12b9052e34b814a881318fc3984407990e1f7a1facc870fd90f4e64386a8879f32143f643cb92fe31c21e2c8bd0d4502565de809486730ce45ca439986722e5a005c33900150aa61548b94870f0aa45cb437d8552002a1aec35d0c4d0de61ae862886eb0d745c9437393c216e21b7c9e10d1d095e12b85b8846f036c11b4049809224da1b2c105098d0d662c289f286870d0c49b4319878a1cb2144c7f30511002618c800885630dd4158435384561e42138c27112750c362ea89368603295449f40e581ca24f217cc7d910ad067e1e2819e85b3035c31b429b815212a2136c48908f509560548364815b02b43b641698dde05a2123c6f30b19) (ReplayFast.packedGroup 6 0x224a059c0b3127d04c63d782e88253313c631859903f504760e080188167245c05940bb85ee02ec18840ff98ae1942054c9350212006405440bb877a050205bc0bb127d02962c2888501fd01960328a30801f19a46aa8d57014a0d44001842b1016100c00740a5926218fc49a834f1262056423b819d08620c22051c5f70bfe04fa04eccb10cfa011465e408d99620b34355407b912e107a022c3cf07120fd201ec93301120c2c2f4402b861617f2012cc6309da0712010c021073a00aa010c917127e1fac3708935020a24fc0108a3f127900863788917127e22543f78817004a028c33487eb0056001449981e7011224ec1858261013a0ef40528993007a1e6c01084b10f7e21f44a886d10e86183c38787130ea2073c01b808c804300ac48b893f0fd622543f780050cd2028c40b8933011224ec185826103ce264c01e879b126a120c012809d077a029451f87630122108436889d70c7221e41dd85eb145611c4218802109aa01143e08235083201ec11940918e86183c30181cf0be500f6499803d108202443878713043a09041fb803712a1029638a820f0e861b443df409d922e24fc44a893b04c20014499830b102e1fac01580890cd2184401e82bf0e1e1c4c4e78951080600dc51040258de224fc3f58917005624ec44a87ef014a0274455893312160a4401240a38de224fc0518a3f1279028e48b893f102e221c49a8137016e24ec17b82610e92028c1de856906c9028e13082f70e92221c09b8669126a07041b28019058e06ec37e80a302620e2a05bc02b127e027449d84471269026e545893a807b0fec3a1831b133100ae01e802b127e245c49983170fd623f4507893b092210f421a402b926600f449d8307127e014c01581470f5100ae01e893b122e24fc3f588fd141e19a441f808b04ba02dc49f88fd0fd600ac258806b0cb2197c0a082b70c121bda015c93f122e1fac49a803d127620fc04581dd060e014c19f8943020a026c0ee830700a6058408289170fd623f450783df062a1a7c2bc898f00561b7c1df81288137050404d8655112a174a04dc8fd122e02cc3f589ad141e19a433281650c5e026c305828f14060dc429283b0816f24f446f814902e601ac1ef81eb016e186c43f86f1026a09bc38641178a4a136a03fc601011601fc318853100060142011c7e3004502662c78542807b245c49f87eb112a00f43788996807b24fc48b87eb11fa02644d78149127a05041de803d022e0ab45a88599189e33646958d950166318c6b482cd196232742de8b9d167a23041be869b070e02fc35086a709161aac35c893502ba2b2c4ae8a61174a0b544f58957197a334c4b289190aba34cc4a3880f14de31ac62b8313170e296a01ec93b126a041448b80b304160bcc153803d03422a0a04cc917127e001449d83df0de2287432a89331036245c378881711ea01ac3348895061607542fe80990be61f043a186cb0da2087c4398471023907e662c8c6b11c507be5d9823d176107162cc8956829323f41a3413f936e048a033c31900ce097208cc4c7128d03f664e82cd13fd03be49f889509f502e65c38a6a80b324d459d85f709550016002893f0172001402c893e817323840a0409f91c21dbc3c6409d8fd6245c21480a51151001604f80b902fa027c49d82610172260417987c112660c2c20b8005127e015415188fd0096206c25984b107f219a449a842f01de1efc43780fd0232202c14181ef08b2233c32e809c817324fc04f84b309620fe444a86f1027d027e49f804b0cd2015448b875f0cca24d42e4893b013e0f8c499830b03ba1ea4151808b08260b9414783630291027e0028917127624fc3af87eb112a28fc495893d013d02d618381c4813f19a402589170cca04842e4893500aa24cc151830b03ba02d419f814105da02e40b284130c160a3c04f83b102a1071611582e4833f2504067853081fb19a421783930436132407e8037143e0592002c93f00d6001205dc249093e0cc40018530800b24ec1ef893f000a24ec19b804b00aa24cc1858a3f01760bb423c40bb8616099443f844901aa27d42e24005800a24f204cc63f0f9e1742007c20d03890016002804b066e047c49d89330616099402a81dd02c202ec176819f03ba1e6c04c862f081a0a3c00787dc833f13ac0c087dc801f03a40074005927e1fac19b804b127e015449d893306160bb40b281dd067e02ec378889504ca19a45338887110a24d408280b9033e24fc44a86f114ce221449a810503ba001436586e50e02298c227419f8ece07e43e085fc81330edc3cd83c3077e067c317828f02a205540ac809886af128c22f433780aa24ec151c93306160a8a198c26510820b2c4c542bb89e61bc43bd82ba8633240c38342f9922e0512107c71f041d0aee48b87eb095e21ca15bc895027d0a8e49981e70f890a8649f86d5112a183c0e7831e853f24fc3f5864709b10a6e2de82d4841f1c74179820b11021352104c93f0a8e10540e3843883d3165426c41e18f820a7a058c933061e02c43f1415f8de20e020adc20d0416119a080c7b70e9a1c92058c041016103fe44a84ad10ed03e611282b68183315c20340a194c2128a04fc10101fd027630685b48137028404f809d01360d64151404b8caa012a05cc933026e030405c404b9276012c49f89170de20f8c50e40b98376)) (q (ReplayFast.packedGroup 6 0x7bc15f433799720862038c93b061e01c2007c93303ba003a198c2a902810a5e56f8add0a56149c14b41638db2204c0b14325927608ac18a43198b7e12d218ac30f05c90c4e315826e82e732c4652809d02e50c462bd86710bc20312066c0cd12910bb65a78937126a2cf42d182ec861334ac69f896504ce0f5436c8127071e045c34088131a660b344a642ed94b6212c17641f983f232920b9ccb902e501f6499830b060a1c2c315807d09290c1649981d911cd0b3e6998151059e049c1c78891022d0bb655a8a5b0f9a0de429b80dd0a550b5606780fe833b057c0ce42cf82921b642718d4084a31b6412842c79276098401542bf8a560de2127c11d1aba093a15bc15f0c3d0ab649f83f9127e2294069404d8cf201343db84d6854724fc3f58354818f245c27940298112129418289270052031c31542978a5212da149ccd9032d0a46123889f122e0e442588576851724fc2ad88a5091e10520a3c6ad129a1ae40a341ff85ce07fc3d8426f859a07a211bcc571ad234ac26c8cb1011a027466c82cd19721ae44b28236847b0dbc25c422391fe26fa0f5cd6912aa0a2a09bc2b50bb5024e49981dd0f25006611e8093127e1fac00c81f303c6213c4994019844624fc37888950fd608f413781eb11fa145c49e876311a60ef44d781c1020a24ec49682f7132e006409b8310851734ac0f3427b910a21b446585810469088e49d823d03d624fc13d87eb11fa145c49e876311a60ef40f989af0382041417b8223012609ec49f87eb112a1bd411e89970ee224ca111c019026e2122086c10d0445079e65882cd03cd0a2647f843911950a0e199831084f7024c11e81e3109e24ca0f9c8e111fa07ca137c1e30f3a098449d41c584ce0712134cc63189e27ac0528232847b08f449d425d8aca23ba128c11d049f14b408b83e4848b24d433980c484870f8c1f38996847b24d449f843d03aa24ca11bc94d03b734cc0a888130d02045c0ed41c58db205940938d551aae0e3c1a881c5022d08d63bd87790dee1e22119cc57011a02740cb41e78d56079a0b9ca05072a05ca0b1c12702c5088608b83968433099c6b086810d5a253435c8d3302be35241ad40ff84f603fa10ac0b313a9059e0b38372841f35a4340412b8de21d6a03fc12b00fd07ee442827c83d724cc49d83df04d60bdc3be41e78d72079a0e2c24d0389068616686ad11b20e540d0419d824e06720b1c163072d07a635688d9032d076e0ed839682cf21741fe41658db2059a0a3cd3302be051c409812702c9079e3d281a083b7118c0e7cd3f0db107164a686811a66204a0ddcc630b321a9a0d0c6c512ca049c133819d872e35840b141978d7225940b9c6c504ce059e0938d6102cb0e3c0b1c681022d0586667824282bf0e7c36b4151873e353a0a4c9190dad051e48c8d4e82870df434d400b80161a6a0a0c37d0d3104fe0058698824f3654342411d9b2a1a2a08bcd950d0d042e3e083e70bf903fe134833911822d642d1879f1722166c53b89eb12ae32f46698965123235345d289d518ae31ac5378ca51972333c4a38d331a92358c2968a5300161a6435083c509161aac35c86d908c603fc1288dbe81ff0b3c1d483e71275004e009893c810b0dc404240f193be07a2070c0f1046d01c6038893a805700ac49d40b5816a24ea06ac57b12d5007e00f821481a7117449f40b381660d72064c289127d02ce1b983748127024c49e893f0166245c3af86f1126a042c08e40b3801202cc48b893f09e61dec3f584af002a024c49e857d01a624d437888730216065c06440d38ebe24fa064c93b05ee0c4449e40c589de24d205dc89510c1019e4818066816f0eac47440b381660f7c49d40b3927624cc17b84928153093c12282e88127237c049800902be11d42ca85970871029662780fe80271d4427c801308ee0a12049c93b0012024c1ed82f88127024c004893b05ee245c49f814904d6001436a8953112a106a049c0090d9a0be2042c151134221a203fc1430b5501e648b88d1068d01c6110846c809b27bc28e81da804310ac08b40099276098401083e3001224cc18583690869004e49e8325070a0fda004c93b0012098401083e3086a0c2c499400980120084499826107c600ac3e086f5044a12f406a885b0e890026010893b07c6004c00486630042003449a84b1127e1bd425980a4801324fc010893b07c600241e689328013245c49d8261127a002401084a90cd20f8c08f8933139e1c2c151802b0616015402687c105ca1bd411787d711fa01c41b6847309ee094c1f7407180e224d42c1842f09b6135406482d108e228241fc80e1135a233410e4071845e1f5c1858261127a0ddc0698219141201e4168829305160a5c0628071012625b2004c93f0ebe002449d400f810a049a004c0210166002449f893d023e065c49a81c100320bdc13080a90175002649f813f19b202cc1668cb1004224f449a837702c6327459e88c106e60e1c05f85bd173a24cc18583e305ca08bc1188b8717222e9416a8129197a334c4b2826100560bbc17a87c10b32318c1be869b189e1a84353848b0d5634ac35c81dd023e1bc469f889511fa19a4006815d122e02643f5836316a201244d685a3001e296c1898c570ca2203c4a381671b2a158c00483b30f7a0a3c30180b70c0201fc21085310596034209fc02104c2) (q (ReplayFast.packedGroup 6 0x25e49f8937112e0b8203bc097015e20e403b4097804202bc49c8097127a219c05341898aca0d22057c02100ee23141f080af004201dc1f08205126502be49a893f06560d2204bc07700420f84102893280ef24e403b863d015e008445f88c5116a0f8404b8113036219ec0e487ab093d025e49a86730a76142a03bc077004221940574077812e062449a842f127219cc0578933004222fc1f0893b00ee1d1c1858273126e042c030845307ee1c944268211126e19cc45f88c5116a107c10f8819061a10ec230859d0aea1d0429184710426172a04bc097015d06260108933015e22d41f08113036219ec1f883f7117e231449d8747061609cc49b810b113e107c10f842b10a61c92057c02107c2062449a893f118a02bc0f281af022a0d22057c02107c224ec49c8189126a24cc1f98911085e1bc4442827300561f0439282eb127e227449b80af02422254232424b926a24f407286b703a10626499802107c2062439981e503ba1f441a14189927200841f089330e66079445f81dd126e1cbc48883f3118a22d432481890de224fc1a1807b113a214410f82eb08561c943e082c6813f11f413f809e80f701ec49f4201927a1bfc10f86bd0401092649e887f148214d210ac2f503860dfa022c3570bce190c59e8214804324ec0108939008a24fc334806b0131008649c893f008a24dc00280090daa0084000806b034e07fe49f889504aa28a20dac009127e23ec0da40219272011449b8009004223fc0dac6f1001219a449f800500d61b5409788950fd60242021c2530086092a022c2d7036a24d449c8045081e0734254893c836b011427e8932808b0b5c1ef8939127e011440d81e5151a06bc0da811505fd01161ef8933008a1bd419d4045927200841ef82d7008a24fc47e835907ee092449a88a50ab60e0c36a89a305b2087c13581fe849324fc2ad86d5151a102c378850d0559011616b83df04e60e0416b893f066e24e447e83df0ab60664022832106ee22941398a8d0f6a0fdc1a684eb0fd609221c0c93512660c2c1ad897d127d0dee3e082c6849324fc24f82491316000c1658530866f24fc47e82d70ab62294022800112720cdc1ef893d11be07343ed8a8d0332202446a84570876054c38d42ff8cf60bfa1acc4890c7e24a2032c87f06b21d4a022c0210b32318c5e38c4f173a0dbc49c85bd028620943538337047a0e1c05f8a7713d607b45a782d707be35a420786f1113e24d459e896f151a168c56581fb12d2315c0528045127e0d0c2ad88fd0fd6034422281f319623364032433785ae0f7c19b874712650d3649f88fd0ab61f6c2a5849f08561bc42eb4337881e24d408280af12650cb649f87eb05410c8e1ba896519620b3419b42d7926e0f7c16b874712650bf632483f085af1bc449b83df126611bc0908a1d127d0b4e334817d01310aae49b836f16a2059c5c38b90850f1eec55a837b05da2b7c56e853b0645099665882cd05a5089e5c889330e8e08f210cc6f10659027e35d809e83f72ad411e82ab14c22b7c56e89410a3e125a010c0211275074e49a842f0df607ea030c4770c7e01820ccc63f033214cc546402180420f6c05a41d1926a159405341cd844e24d2010c021126a221449f812f8de2205a096c935085e19cc0e681d10ac90086010893a81a32d9440385bb049103162e3898d1371008601083df018a081449940c5825a00841ef812f127a0edc0628265127e1fac44b830712722a342ad88fd083e180c300862f0842022c42f80d1059626241d281991036000c453853102220ac41438424825f04b443f87e10de213d2096c12d1275019669582cd0d561ae469f87a512ca099c36c8c9d156a31ac5378ca513a232e427f8219076a355432d850706020192061c42f0ce600dc061412d804224dc08280af12650316062893a821f04b4097874f12bd031601083df05fa24dc062893f0bb6164c21f8932818b0bf449b83df04d624e447f80c500420bf41ef8a8d03a60d0a062c9350ce610bc2bd888501c2031408786f1026a25dc37d85bf0b8217d211cc6fb0a55074e01083df05fa24dc54688ff12720e0449e859313ba164449981d3127e12ec20f889d0f061d9a0e9c7f905ae08e420581d3131d0bf61ef826b12720e1417e8021020a02bc49942fd926a19cc21788850ed624cc0ee830f0de2014c17e8135006e0d321c2c021024202bc499438192760e043788a068703008449c88df0fc224543bc877b056a24dc09080af1265029e2d88934804324e40538021126e1c4449f40a7801224dc388893e80430e041ce89390b2e165421c893b04d623fc499830f07be195432f883f128604d437881a70116008420e82d70c66029c49f4381927e1fac4d085d286fb19845004375859a23621b6c2cd0d590d963dd86bf10fe1c84288846681d71bdc07540ff967a03fa1aec43102650d3637d85a48693221405d431d90860a5c18e433d86920cf21a5ca45069a0d2c53e42bf8ef6232a0a3cd2b028d00b6016813a85231a24148405996762ad402c82be86b71bd421a43598f8200aa1a3c2cd0d5a0c22149c42f0ea9095e0f1829283df0bcc52841e9926a10f449d40f18b2e03c2079c93b04c223da066cd3f127e34ac49e825901e629340f440cb9aaa355c282862b069a032c066404d8856013204ac25717222ad45d289d5012a) (ReplayFast.packedGroup 6 0x764014409f935219e203dc09f043d011e2288060808b01143f5893e808b24ec01080a700f6078c1f1889f0ba6162c2c88289004224ec03d83e3014e078c022889f0ba6162c2c8859918c62f1c627836f08222cf41b98387028220943538d6907b20f440238d2b19b2045449f80a900fa23f45c388cb10aa22ac53b8c9d091604a469f81e681532f1c05f8a7701720732022c93b00f60f8c01081e3014e02a402240ad8bb6162c2c88426815323fc46587790ef6227c53c4045815224ec03d83e31ad20f641e8802103c6029c0238d2b19b204545e38c4f156a0dbc0568b4f047a0e1c0a08825159601f449f8d3f087a2cf45c385a3172201140f181f2808b215464e8a77003e0f1424581e701820d5c0b48044815b0e74054c93b00f60f8c0568bc7189e2e741b785bd02862094010893b00f60f8c0f180a7008e2b2c054893b060e0f8c0f1893f018a176a054cb4f047a0e1c05f8a77078a24fc21e85db03e62cf42c58591193a168c24581fb12d2315c1e580a8815b24d422d893e81532e1c05b8ca5046d01ee053835500f5025e44e86350c7612da03dc0a712760084054807b012e24cc513830b06d6049204bc93501aa244421786f1110a0404188857b048a17942b7867307e61144467827712660c2c085806103a501ee0548cb1014e01ec44f86f10b32318c0238d2b19b22f1c6278ab5022624cc56582050e8e2e743248b4f0b7a2a345c3822712d202940568d33127e206c47e855b0332046464e82cd083e025c69f852b090a15ec07f41198de207cc4298514815b2e1c65889d102320bc43768287010d02a6053807b0b32318c023893b022a2f1c0108c4f06de35a42438935167a0dcc1c38141104a1a9c4998acb040a0c2c05f8733151a29dc0ee89eb169e07b42d181fb12d2029449f88fd0ab6115c0cc808b139a1084054407b80f60c94499407b80f6029c243893480f701ec102893280f702b40538193014e24ec54680ad11fe1cbc49f84bb00f611542ad85f5011620fc3c14193926a10bc47f8359110a01ec13e40ad814e02b4090c93b04c204843c789328243121c49a40fb8b820c62056c93b04c2029c056830709d21ccc0c98195057102b65e38c4f156a0dbc056823d070e05044128b4f12760c1c0538047022a00845ce80bf151a29dc1e2893f113a156c47e8457103618fc04584e90686225c03d857b01a214ac4998acb167a19143f28c5707960f4c41580a91ad2219c516878e816f23a4043848705d902b6082846f126502a662b83cb1a7e24fc6958cd9127608cc12c826105960b02053c93b0042029c05481e307c61bc40de893b01520f8c05686f10042078c0538b51126e011c6958cd9020a02dc0eb81b90cf624fc47d8a19025e1b5444a8a1d063e1de43bd82090d8603ec04840b782ba2f1c627836f02ce0e1c0a088250b32318c35386f11ad200845ce80bf0b7a23fc1118a7704f6327459e848b0252168c1b68a610d7225a40528ca506ea259405b86ed024106f649a88ff04f504861be81da816f168c0ae8bc708d2021a056c93b01520f8c01081e3014e02b449b839d126e057449d80a907c635a41ec83d10042078c0538bc7189e0dbc5a88167070e050441280471a56336408a8b9d017e16f41118a77193a0f14245893301260c3c5c389431722032c4b48c57018224fc69f843d03422cf465285a3016d02b649a80ad046a23fc46540a9926e02a449a888512661d1c2378121017624fa054c10508de24ca053c93b014e0f8c0de8bc7189e0dbc49b8b5102ce0e1c0a088250152166463186a71276029c1f18d690042078c65880471a5633640ae8b871722215453b89eb03da24fc21e8b3d0b460d5c62b80a5011a027435c89651a7e099c0b18d3303e627420dec93508b624fa054c9370426075c49d80a707c635a41ec83d10042078c5e38c4f06de2d440b38387028220940238d2b19b2045449f843d126a2cf4082815d0b4606e45c38a61094606f442a83570536315c1e283cb07a634fc05480a7127e078c0f940a9993a098406081e7094a0c0c17780a8842724ec05383e304e6029c0238d2b004224dc0ae8bc7189e0dbc5a88167070e050441280bf14ee0f142de8b9d12760f8c6b481e3196233645c38b9112d2315c1e583d3011a1ae41298c9d059a03043d2893f12ca10f459e85a314b6021c1094273926a116c49f41cd8b32313c63189eb03da24ec1f18d6903c632c466c8c57014a023404e86b912ca24fc52e89d11a6605440e6425394ba24fa109c82b13a234cc0a881cd9a7e058a053c937014e1d1c49940a7814e24d449b893308de04841a4893e814f24dc082846f1265011e010804703c6145c47e893e808f011c3e082c71265011e0538213039a044c46f887f0c92011a109c1cd11be041c43f87d10c92011e1f880470b89029e49b88df10fe1bc425e80a70c9220d417e881c842311c44ce4115822a24f449d83e307ce086449f4115927a084408a89328423084c49d825307ce0f8c1084253842624f4499837b039a2a3443f86f10812227449f4213927a24ec10983e707c6086449f4213926e24f4053846f1265029e0908105014d084649e86f112dd06c649e89f711fa24fa0d7c8df107a1de44b04115840a289c08a80a681d71c3410040af9a5224f449f8d3f09c6095a03bc0eb1155008603b89170041)))) (q (q (ReplayFast.packedGroup 6 0x6140c8802113760dc41ee815712b20d2c1dc4011801e001c00681a3126606ac49f843d126a03b40bb81790fc60c3c1e8893704c2022417482ef0022062c4d98370802300440118080801f24ec00380b500b624cc187800707b20f4464e836f126e2d440b383870282313c5e38825023629dc1e2848b127216f45ce800d130e078c05a8d6902ba3364007804b028a34ac49f843d167a168c530896918ae03040498943019634fc0d08ca51056021c5c38a5a80b724d422d893e809702d4003800d130e078c66c893702ba32741b78b5102ce0e1c0a08c4f178e209408d8a77078a122c49c85bd173a35a465882cd0d5634fc49f88fd087a27dc59e8d2b0b461ae4530896918ae0304085896504ce058c69989d11056021c5c38a5a801f06c449c4007801e02d400389171272163c33485430c9e066a007c00f0d3e0032007c007016a24e449b804b0011001e003869f0019001e49d800d000e05e40bb87e3060e0b92003c00f000e24fc3f58354801f24e400380b500b624ec6588bc7189e2e741b789390b7a050c4128007015e02d46b48c9d001a24cc1bd86f119b20c545c382a9017e29dc1e2848b1596003c11e8b9112d2315c06080b7021632944e88cb9068e0b346588c9d178e313c5ce836f127216f40a18825170e0aa405f8a77078a122c3558d69129e237c42d80a91a82156c47e89d90fa2037c23b863f09c9016e49a842f0ce615ec122893306f61bc40e980fb12ed003e11686f106f60c1c0ee8053107e003c3c988230162022c02f805b00ba24fc44b855b0fd6031447e86310c02119431f8a81110e0d1202ec87f11be216c1f88752800f24ec006800702f205dc3f183151265001e003837b1265001e02e8067127224ec47f8937126a2214339842f1266014c187807f059a2f1c49b8ab506de2d440b38387023629dc6278c9d127202d449d805d028220941e2848b12662e1c5c889690182315c49a8885085e0c3c24087250df6077466c85bd173a19cc59d8d690a56001a03fc1cb08d6285c24e406780ce24ec130813480cf24ec49b80b5126632745e38c4f06de2d440b383870282209408d8a77078a122c65882cd0d5624e46b48cd9170e2e444b480c10216019c06c80db10b624c46958d3f032d019e5e38937156a0dbc5a88167070e046c53b8c4f193a24e405a805d0de22e1c5c889690182315c66c8935110a10bc39286fb03ba0b340a08825078a122c2de8b9d0ce62cec6b4852b000f2b2c3c980c30146087c003807f0a7e033202ec00d00ba24ec0bb81790fc60984183843480bb24dc49c81191266014c49d830f00ba019c49f405d926624ec1bd8acb126e03ac4998cd903ba32745e38c4f06de2d440b383870282209408d8a77078a122c49c85bd173a34ac0ae8105015e02d46b4800d061e20fc3c98481170e010408a8b9114b625a40438c57018223a4652898f00ba0dc469f81590625046608c837b1265046664e8c4f01d634ac05a8d691272046406c80db126224dc5e3836f16a2059c1c38141104a046c53b83c5091632c416686ab1a7e2e1c5c889690182042c66c8196823324ec4998d3f178e24dc1b78b5102ce0e1c08d8a7712722e1c5c88969189e315c1e580b50de202bc10a8317193a050441283c5091632c416686ab0b7a2e740758d2b02ba04146b48acb1286024c08a8a5b010e23a40b9862b01960e3440a4115956a168c1318239167903ae49d893911be24dc13080eb0dea216c49981dd10460fc403240eb860e098421a40df90fe1712057c939127a1f840758939127a237c3f083f3001a24ec06f80af028a244408a86f5045a08a43eb883d11fe216c13b8359026a092417587991251045649d830705c903ae49a824b0ce611c42a240af815e037c49d8939127a237c05a87e110fe34a41f98bc71ad232740068c4f06de32c41668261060e04d421a8481045a08a41a987d712222e745c385bd05520cc4375882514ee0f1424586ab159603ac33984c509822cf439181fd0e4a025417580c10c26042c3fe8d5704ae35044ec855b11fa0fa2075c93d10b624e446f887f07e21712057c0df127624e449e88df0fc221fc0578933062a1bd411682290eb220f447f885b04ee0d6409a80ea815f037c49d8939127a237c05a87e110fe2f1c6b48c9d001a313c1b78cb1059a045437a822d04520d4c3eb8b9d170e216c2de82a906621bac4128a77078a122c355893306f61c3410084770bc62cf41b98b9112d2030408580ae822b24ec18382e481bf24ec1838261126e24e449e88df10fe037c240885b1266077441183f10ea502d605a893a821732c416687a4816b0f8c05a40ff8322063c3c540fd87c602d205cc0b9026d011665880fc804324fc44a8280801b011449c8669001a245c0108009126e0264327819a80430084022800d122e0aec49f404b926e19a448b804b11fe245c15f84bf083a26842e9404b8c9e1fdc3fa81a70436107412a804b0cc900360228917008a24e400682d3001a24d41488044801b24dc0858045001a011448b8021008a24e449b8009127e03fc002809111f61fac15f4091927e1b5447d86690de21fac44a82550412024443b410b926a01143af893e81ff24ec499830f0456035649d83e305c901160228938817310b40a98456815325941ea8a8502ca078c0ce40a792760c1c4d340299266) (q (ReplayFast.packedGroup 6 0xd6007893911be20f413b86f1126624dc0ee88230085003e4998261001a00d4007802d927e1fac0c88a131399003e1668cb1193a001c2cc8c63178e313c1b7802d167a0dcc1c38141104a1a9c24586ab1272046c53b81290f4a00dc0078d6919b20c2465c8ca5014a25a45c38b90801f0b346588c9d000e16646318bc7189e2ad41b7802d167a0dcc1c38141104a1a9c24586ab023629dc09487a5006e34ac1ca893d127216f45ce8035126633644b28b87172225a40528acb13a234cc0a88813039e24fc08e87eb0ab623f41c781170a5a34fc24f86751a92011400786ed1aaa021c1a8830102fe0de201bc03512660984185835b06f600b459e8935196224e446f887f0fc2102466c8037129e011c1bd887f0812237c49a811306ee010c33d89bd0c2603a41ae8422808f35a408387d1008e156c47e88e50cf6010a023c2cd1962001c64e8bc706e60dbc1c3811b14ee04a43d2859918c6313c0a088250d4e122c35589391a8202a44e880a512d22e1c5c84037859a001c64e8bc7167a0dcc1b78387023629dc09487a5127233644b2859918c6313c0a088250d4e122c3558d29072a011c6948cd906f621fc20488df126a2f1c0898b8700862e4433d89690352029444e883313a2350469982671a9200da023cd69059e27440528969170e2e4201ac2cd19623274003859918c62f1c627836f005a2cf41b9838702822094353848b126a24dc5a8815d0b4629845c3859b094629dc22f8129014a1e946528cb9008e012c4998035001a05e40bb830b0dba0352025cd6919b20d1a01ac047000e32745e3836f005a2cf41b9838716a2168c49a893702ba29842cd8a77025216646318c4f02822094353848b170e128c22f80a5194a24e45ce85bd14b6021c3768034808f24dc49981dd1272208c130830b06b6237c021c85b07e2019201bcd63001d00d66588cb9059a327432d81610f4a1aac13283d5006a34ac6998151102633640228d3f0cea094201acd6919b20d1a016c00d005a05dc0bc8933061600d424386dd01a900d6499802d126e0984185835b01120dec00689390ce610bc442872511060c142f480370fae0fdc1208639010609c2016c261005a00d4499830b06f60d6c2178453127219cc44283f30622074c0808046806b0b346588007193a2f1c1b7802d16760dcc1c3811b14ee04a43d2859918c6313c5ce89390b7a050c41286a709161aac21788850de224cc1bd86fb0e4a144c01a8673025a14fc2388618806b336401a82cd1962001c64e8bc7156a0dbc59d8373070e046c53b81290f4a10bc44286f10e4a24f466c89650b32318c6278b9d127216f40a188250d4e122c3558d2b072a1d4437d8b51170e2e444b480a513a234cc0a88813127e2b2c02c80870dda011433b800f069e34fc00b82d4806b35a45c38acb012a02946528cb9061100b601689390ce610bc44283f30af61bc4070893306f61c941fb847700c2134c28d848c805b0b346588c9d000e16646318bc7189e2e741b789390b7a050c41286a7091619cc217893716a204140b38387023629dc09487a5005a35a444286f119b22594499837b03ba1c940d98b870ea2144c2878b91127e25a43f5812f01760294488859f194a0ffc65c84771262051a016c937020a24e4339842f110a1bc4499830b06f6077406a872503660da4289850f021e0ef428583f10e05003e0af824e800f24ec003800f126a0f8c22d893e800f003c003893911c224d4339847d0ca624ec0168933061e250c07985250dea0b7421b402d926e0482007c007005a24e4021800e805b24e4007800d127606b40d2802d02ee05e402787e3014d00b600489370b1e1a241a1400f801e24e4003895b001a24ec3ae8987064d003e006869f127e001c49d8a5d000e24e4470800d127e23f43f588cf0eea003c3b982b509d2225c13b893b060e24cc1928315058e1bc4232822d051a0a5414c84f1110e0b0402087e300be1d82007c00f001a001c49c893f02f205dc0bd893b0fc623844a58a5d1161003e49d800d001e1d744c38326801f24ec007893907e6001c470895b178e313c1b7893716a2059c1c38141104a046c53b83c50b7a2e746b4815d08fa1eec66c802d07ce244449f8d3f12960044695893303ba1bc44118b8703e217345c8863b05d625a41498c57167a0f2c1e985a314b6021c4748233013e24c2008c9f911c211f435f887f002214e4369881110c620c41b2863f0c2500b60038939127e1fac0f940118f761dd403b400f81fa24ea003c00d000e06b4003800d130e078c05a8011001e008449f4011801a003c008893f12761fac130830701fd00465e38c4f06de004411e8387028220945a78007001a261c0f180b512720fcc0078d69193a046c53b83c5091624fc44b85db0fd6156c47e857b02ea33644fb88d3167a34ac2d18d3f01a207d45308137017225a40c381530d2a1a0c060863103ce0144302804c8023001c006898703c6003c05a8011127e00863f580ac80230034008800f127e1fac49d8261060e03fa008c007001a261c0f1800f016a24fc44b855b0bb61fac47e85c7119607d405c400f800e00340d6893b12660c3c006800f02ee05e43f18007130e06ac49f843d126a24e400881e309e609dc1748145127a0f641e887eb03461e5c0104023806a00b2010c30f126e014c04480bd031a) (ReplayFast.packedGroup 6 0xfa200ec00f001a0072014c0451aaa355c18e86ec803b06040c187dd1265004e006800f075a32c4003859918c62f1c6278ab506de2e1c19888250d4e24e40bd82a9017e29dc4f581ed0b7a2e7449f80131ad204bc10c87eb110e221469581f3126a2cf40b78c9d18ae02940468129013a32941ca8265126633644e88d3302a2073c27f80450dda021c69f83231aae067c1bc8aca8027003c006818103061f74499401191be010a007c011001e078c003893b07c61bc449f86d509e622543f58a1d0ef21dec19786c30f2a106a008c011001e24e449f81e30fd607ca008c00f03c62f1c003859918c6313c1b78c9d00221bc40098b8705520cc441286a709160074243896f113e2cf449e837310aa29dc094893f127633641e883d900fa34fc0f5401d859a32c464e80070b32318c5e38c4f06de2e1c19888250d4e122c35582a9002235a400781e3126e2d440b38855172229dc09487a5127e116c10c8935167a34ac0ae85a3072a0d5c0528ca504ca33644e88d331a7e2a140b14013800e00443788939001e078c5e3859918c6313c1b78b9d0b7a050c41286a70026121c4b78b3d1a560dcc1c3811b14ee07344b48b871721004e008800f0026001c5e3836f126e2d440b38387023629dc2cc8c63189e24e42de8b9d028620943538011001e078c0ae893f08b6086459e8d2b0b4629844b481cc802724d422d893e8023003c1f1893a801f004449c895b001d004649c800f11c211f43dd86f1003a003449c800f127600444998013127e23844a582770059007649a86730ca61bec0958436802724e400789331596001c2cc8c63178e313c1b780110026121c59e8373070e050441286a71ad2227c37883f3196223845ce811b0b7a29dc4f581ed127e0fac3f5894b03e633643ba8911056a041c438887b170e2e444b48c57014a023404e801d170e2cf449c8ab505da0de40ee8adf15ba208c28c401d810e1bb46538cb90611004e0898939001e0044470847d127e1fac2ad88fd03e61394429863f0c7a291a008c00f0022256c49c40119272003c470847d0f76004449a842f0ce61cfc12f81b707ee1bc41494011927e24dc0ae8105000e16646318bc7189e0dbc5a88167070e050441286a7001a00445c3885514ee27ac0f68b9102ee261449c800f11c211f43dd893b07e61bc466c80131ad224cc3e584991046070c0ef8615003a24f46958acb007a04543eb82751a7e0d5c138808304d226ac1e38028803b086414e891109f1004e006893b002205e40bb86dd12660c2c17240119272003c4708013127e0fac3f5894b0eea00740098939127e003c3f581f31222238466c894b000e1bc41f98d690b32318c5e38c4f156a0dbc49b8b5102ce0e1c0a088250d4e046c53b89eb03da16f45ce8cb108fa004449981dd10462e1c0ef86150b9a2e442898641148e25a4149887b1596315c052808d167a264404e82fb0faa0c2200ec1891269004e49f89371272003c470847d0fd607cc429893303ba208c0ef85cd148d003e49d80130546003a009c00f127e23ec69f8c9d000e16646318bc7189e2ad41b7801316760dcc1c38141104a1a9c2458935085e24e449b8b510b462e1c42a8a7702520db40208d6907e61bc444287eb065a00d466c8101025e10cc00e893d1a561ae44888acb1aaa19e414b80b306a2222422f824d068202943768ca50cc20dd450281c4808324dc08f801316762d442d1893303ba003c49f86d511f634fc49a842f12720fcc37888850fd622541968101065e0a3c02080470ef203dc3bd825d003a159448886790bf60912023c3f311f624d427987c7105e244446b84cb048901060a6808506c61a4a00ec007193a2f1c55a836f00262cec1b98387001e24e449980351a562e1c42a8a7702522e442cc8c63189e050441286a7091633641378ca5014a0d5c22f801d02fe2b2c0594035926a19cc159853f04220742009c0130546003a009cbc7001a00d449b8985126604140078041001a24e40038937104624fc3f588fb063e004c147832d19b235a464e836f170e0aa45a8816710aa29dc0948b9102ba16646318c4f06622094353848b031e189402380d708ee18640258ca5014a0d5c2d18b3d0b3e0d22025cd2b127a34fc49f826f061626ec1a74013912a23ec3f583f30566237c0a28a4300961f1c48881c70ef6004c36189ec8097225447d87eb11be012c3e38277009a20c40e4882c809b21fc37883f70b8a0b9c3bb404b88ee1bc41f9814510fe1b041428911100a13e42334047912a1bc41fb866e808305e40bb86dd0616035201ac00f054600d201bc7eb11fe1b5431a86f10aa2227c3b2821f0f86025c34184b6806b24e4003800f19b200d4695893d193a16646318bc7189e2e7455a836f0b7a050c41286a7091623fc499893716a205740b38b87070e046c5c88a7712d204a4052836d194a0dd41ca89650096003c47f832d127224cc49b81dd1046041400386f1006a003c47f800d127e1fac36a889508660c7c1478041008e0fdc3bb87430cde1a4c02a8036809735a449f87eb0daa34fc150826f038a355433085010dda05fc0438a5b04c62b2a023c93d06ee24dc11f847707e218fc13c8619077a03a416d834502aa0d7a020c93702b223c201bc04106d6018a01ac00f1272237c41e877b000e1bc447f8035035e0d64220885b0e6d))) (q (ReplayFast.packedGroup 6 0xce449e862b05ee026c564810310aa29dc094810b12ca34fc00e402f927a039c1a28073027100b6086813080570f7c1f181e3000629e43b98a1a805324d401d82f703820ac42e98593004600c401380ab01c601b40174025969e040c1fe8ac900de048a00ac1d51265004e3eb8a70801332c416682c28003002400083e3127500060008009127608941714011867204fa006c0a108bd002649c8011001a245c49f800901e21fac47d893b0002005417982f9127a26b43c3820b054e03e415782e8801b000419489328013004449d8009126e24cc185893f0fd6163c000891701f20032008c011002624fc3f5893b1266240c000802507ce28644d78071112a1bc42268795127e000438a8776804b000449d82f3058e24ca009c93306520002008c00112760bcc66c85bd178e24fc55a836f19620b341e0889512660ca416386f1042e0f9c3f588fd089a27dc0f98a1d0486001c443893d1a56327449a8b3d040e082c3e8837305920b141c38141159600445ce811b14ee08ec00285d9170e1ae43ab89d5004a042c4b2800f129a32e4014808705da0de406783ba802324f418581d9138a0fb418281b900ae01d4073833d0f41003e69f8a850db2003c1cb8117002224bc009401d84ce052400e402998c607e200ec00f00220882009cd63041d00466b0820e801f35a4093400d83de24ea003c1e3074100161cd81ba80071dd45364001801e000449f88fb06590006008893f001e000c0008247019210e40634001800a00040bd800c800b24fc00981e90de2000c49c8937000e003c000893f003a23ec0098079122e075c002893d06ee24dc08488950fd61114219836106ce1f4c2be828f09ce0fdc270814e803b245c15d4013927e225449b8007001e000c0098939000a1bd449f86d50cd2106c3e987c907ee11dc1ff8917088a09540df84d88027000c49c8937000a001c007893f0daa2254349841a802300040bd800c800324e4001800100221bc451b4011802224dc00389390002000c48b81b4800324ec3788001113e001c49c800d0006003c0088013000223fc1ac854f13461a4c118822f0ac5004e1ed893a800324dc008800f1272000c49f86d500d600040d3800503fd0046001800f0022091c1454011801e000c00884b30cc60a7a008c003122e003c0018007127224dc00281a70121003e49c80030012003c49a8291126d003e0018939001224dc37889170cd202640be8a368007000c00888ff0659000e0018935002600340078939000624d433983f1110a1bc40c08183116a24fc40b87dd1265004e1fb86f1001a003c4c38885085e1c941bd89328007001c007800d0022004c00e83b712720fdc01580290de20eb401680030e4e24fc10687eb112a1ddc08887d3063609e402a8821067d00b63dd807a805724ec0078007001a24e40bd801d0de200441f9802b0aa2227c36487c9006e24fa015c007001a003c4c3818303020044009801d04d600ac6b4859918c62f1c627836f170e0cc441286a7127205ec15480bf14ee27ac0f68c9d02520db40148d2b19b21ae41fb86f10b7a2e7449b8b51055605744b480a5194a0dd44b2893303ba24fc44a87770fa62b2c18d82e700aa0cfc08a89a514b6021c376837d1a66054440982b71a7e3522015c3f70de21b744cd8777127d00760068939001e05ec008802b0c7e24cc0f8867b003900ae00980290022035c01980dd0a5600ac6b480070b32318c5e38c4f156a0dbc006800f170e0cc441286a7127205ec15480bf14ee27ac0f68c9d02520db40088d2b0de216f45ce88ff06b224dc5a882ab02ba25a40528ca506ea0e544998acb003a098c33d8a5b07e2021c45b88b50dda19845028cd906fa34cc0a881cf09fe0ed449f8549112a265c59e402b801a003c49c80110de2044c1bb832102f6122431f823f0302060c4c383af11fe24ec39d83590c621b740f28937051e266c508893f08661b5429881590b0d00a6014800d001e24e4008802b002500a6009800f12720edc43f86f1126a10bc339853f127600a42f8826b07ee17142e1813d02b6119c31188030986178a00ec8ff003900ae0bd88ff005a00ac1ac81f6805b21fc37883f708ce1ffc077402b91fe00a439d867b03ca1012009c93d002224e4378887f002623ac5128a4707e2133c136402988ee22b2009c00d001e24e41d183af002624d40068939001e261c0bd8011127a0ebc46f88ff0de224cc02180650cf600761ac8034802724f43f088df10fe1bc433980e50a8a142410682d103c21022008c00d001e261c49c83af002622d41f986f1122200f4009801d127624fc44a800f116a231445f800d075a0ebc1d383a3127205ec4c38933067600ac3e08011005a00a449e830b052a0a3442080f50222244c15e89cd0c1e020c49b8a4503ba0122014c007001a003c1d183ad003a24cc00983af130e00ac3e0893902f622fc45a893f002200b40b780a5167a34ac66c891107e635a4658859918c62f1c6278ab506de2e1c19888250d4e0aa405f8a7713d607b42de8b9d193a0b3409486ab021625941ea8d3f04ce073c56589d11a66204c6a4861d056e00a433a403d926a10bc339888502020fc4499802b0f82114c39287a707ee14ec285402d8de2121c087803480231bc4008802d0cf6110a01ac4d1126d00b644a86f110fe00442048a43137a) (q (ReplayFast.packedGroup 4 0xf7c49f87eb07c6078c00c8937001a000c1f58136801b24ec00a83e3003224dc49f88970fd6078c495801108b624d40e085db0b2600341ec83d1002600ec018813b0666006a009c93f002a078c49d83e3003224dc3f585db08b624d439488970022003400b808f125607042c9801f0072004c499401f85ee2374141813280370cd40b8890e802f24ec17b809b1265004649d801507c6078c00c8937127e225c1e4893c801b24ec130893b002a0f7c49f87eb003224dc44b83e303c60084006802b060e0f8c22d89350382078c2ed85930fd6225c17b801f084a2554226893d110e080c3a4802f00520872006c019126e24fc49d801507be0f8c0f185db0b221fac44b800d00060fac53d400d803224dc49d801507be24fc3f583e303c6008466c82191a5624f444b892b0b32318c22d8b3d118224d40e085db0b261ca45e38cb1169e327417b82cd00d200b462780110036005c01d8027004600945c38399029621543538a770bb204a435c810b12ca003c0048a4d101a00344ae8ac9061602240ec80bc802324ec00a83df07c624fc22d8935003224dc0f185db0b26070410c812f112e1fac495802f004224f417b8069005a1d2464e8729178e100c5c3801105be275c06940119a56336465882cd0b32318c6278b4f0022209435385d90d72) (ReplayFast.packedGroup 3 0x1272000400c8937169e24ec00a81e307be0f8c1e883d9127e225c3f58003173a16f40f988fd001626bc28b800705ee24f466c845b00421ca42ed8935167a2f1c2c981c1118215a4266812307fa0e6405f8005060e13a43dc82e9089a0ac4116822900520874073802f027205ac0b6825b054a0b04036808b00be241422b400594ee0bdc266893d0ad20b3449a81c1196234ac64e87eb18c600142cc892b0bb21ae4006803b02762e1c0b88757040e27546278129101a042c52689650012003a006c9351a5624f464e862b043a237401f81290216259469f801c800724ec130893b002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400a00000840000600000000000004000a000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400a00000840000600000000000004000a000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400a00000840000600000000000004000a000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 87, 102, 157, 158, 178, 183, 205, 207, 218, 235, 243] 0x808000400a00000840000600000000000004000a000000810000004000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j14.mp hpred)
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
