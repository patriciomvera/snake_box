import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1021842e851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x13a2340e80d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846e8a1)) (.fork (leaf 0x106a0b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc658523e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x14227c4e89b)) (.fork (leaf 0x15229c52889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a22c448889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe0dba372)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce31c53867)) (.fork (leaf 0x19623445883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd55a3246)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0xea1cc29833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5)) (.fork (leaf 0x1422644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b633c6584b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c841) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcdd94242)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de39c678c7)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1458da))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe65c5388)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac2582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142854))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdc5b124a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11d88a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2102202402803004)) (.fork (leaf 0x1762744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf45e1258)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbe15c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021f43a83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc9d8c240)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee39c5b8a7)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x148689510))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe3dc024e)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae35469853)) (.fork (leaf 0x1d21e434867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844e821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd8daa248)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb9d6c236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5d03a)) (.fork (leaf 0x1b22e44c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf05d9256)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4e891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c71867)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd1d9c244)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be3746d89b)) (.fork (leaf 0x108a0f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x101147) (leaf 0xb1d5c2b6)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1298a2)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdedb624c)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc2d7e23c)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14620c11803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf85e925a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19231c62889)) (.fork (leaf 0xea1b434865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x420740c815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43a839) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc7d8830e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da394568a5)) (.fork (leaf 0x1622a452889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a625c49883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe2dbe24e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1151d1)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea1942a845)) (.fork (leaf 0x1422744c821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x124818)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb7d68236)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x4e01c)) (.fork (leaf 0x1722644a889) (leaf 0x148860))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xee1bc34867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xda19416825)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x122814)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x13e2644b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe75c738c)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3746a855)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d452825) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdd5b324a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x12d82a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1d432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f81f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239462865)) (.fork (leaf 0x1021fc3783f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcbd9031e)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0x107145) (leaf 0x17a2ec5a8b3)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x128820)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb215c2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12589a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xea1cc32855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x72064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf25dd256)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ce19c23827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f899) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1922a444809) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x123816)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x138840))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11a804)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xeadce252)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdfdb836e)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc4581300)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfadee25c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10218428821) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x202384688a1)) (.fork (leaf 0x1021e43a869) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758723e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be35c698c7)) (.fork (leaf 0x1da1b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13625c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12789e)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba15426845)) (.fork (leaf 0x1822844e899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15623c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f636c6989b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x7)) (.fork (leaf 0x1b22644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0xde19c2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be36c678cb)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a815) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xdcdb224a)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21dc39857) (leaf 0x13b846))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xbfd782ee)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf55e3258)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232462889)) (.fork (leaf 0xea19422825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee15c1b817)) (.fork (leaf 0x14227c4d897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xcad8e240)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x17e2ec578ab)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe45c124e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c629451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2744688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd9dac248)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x13a844))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6a054)) (.fork (leaf 0x13e2744d893) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf15db256)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce1bc33847) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c71867)) (.fork (leaf 0x15226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd259d338)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021c43786d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb2d5e2ba)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x109159) (leaf 0xe9dcc252)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0x9611421803) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1161ed)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdf5b736c)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xc357f2fc)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12222408809)) (.fork (leaf 0x17627c4d81b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf95eb25a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b232463889)) (.fork (leaf 0xea1a432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da394718a5)) (.fork (leaf 0x102a03) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x120810)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1da1b42682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17e2dc578a7)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe35bf24e)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xee19c2b847)) (.fork (leaf 0x1c22844e891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1962ac45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd7da8248)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8d6a236)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x5a034)) (.fork (leaf 0x1722844c889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12b826)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1a433827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c63867)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd0d9a244)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b23544c859)) (.fork (leaf 0x10416f) (leaf 0x1378be))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb0d5a2b2)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2644b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe7dc838e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12681c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x11e80c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf75e725a)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da39452865)) (.fork (leaf 0x2022043f841) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x121892)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8c5)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744c895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe5dc4250)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdbdb024a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7506a)) (.fork (leaf 0x1762744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12c8a8)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c234467891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4c821) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd45a1246)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6989b)) (.fork (leaf 0xee1d439853) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb4d62234)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b817) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12a824)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235c63857)) (.fork (leaf 0x1da1b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2bc53827) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16228448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe05b9370)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f80e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfb5ef3dc)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021e43b869) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc6d8623e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x12e25449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x12781e)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234467851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x132834))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x20230440841)) (.fork (leaf 0x14227c48821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd5da4246)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x85)) (.fork (leaf 0x1722644b889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xed5d3254)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6588f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xce595242)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c6b8c7)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdc5b1360)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbf57723a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf4de2258)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232462889)) (.fork (leaf 0xda19422825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca38c62865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xca58d240)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3582f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1622bc568ab)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe3dc037e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844e821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd95ab248)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x6704e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf0dda256)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844f89d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd1d9c336)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x10a16f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x107147) (leaf 0xb255d2b8)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe95cb252)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x16224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc357f23c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf8dea25a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232463889)) (.fork (leaf 0xea1a432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da394718c5)) (.fork (leaf 0x1021e434859) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc8589310)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b42682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722a452889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4748b1)) (.fork (leaf 0x16626c49883) (leaf 0x144858))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe2dbe37a)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1822844e891) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19626c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x124898)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f636c6585b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8569236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x4f01e)) (.fork (leaf 0x1b22644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xeedd63aa)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1a433847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x15a29416825)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0x122894)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646a859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13783e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1d239c728e3)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2644b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe7dc8250)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3544a855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdd5b3364)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1dc39857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213425845) (leaf 0xc157b2f4)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12d8aa)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19422825) (leaf 0x130830))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xba16c0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239452865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x121812)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1de1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec5b8b3)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba16c2a853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdb5af24a)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ea1d439865) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbd5732e4)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x73066)) (.fork (leaf 0x13e2744d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12c828)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844f899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce38c53867)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x123896)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021c437831) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb4561234)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac3282d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a224446889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xe05b924c)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc4d82302)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfb5ef25c)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c63847)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc758730c)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1b43282d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d22a453889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de33c5786f)) (.fork (leaf 0x16625c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe25bd24e)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda19426845)) (.fork (leaf 0x1c22844e899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19623c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd65a5348)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f636c6985b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11b806)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x87)) (.fork (leaf 0x1422644a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee5d5254)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcf597242)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1b235c6a8d3)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe75c7250)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba35462895)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdcdb2362)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc05792f0)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x640a813024043084)) (.fork (leaf 0x1762744d81b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf5de4258)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4b88f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021fc3785f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcb58f240)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x102145) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635469853)) (.fork (leaf 0xf21a432849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1662ac51883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12581a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xbc5712e0)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x6d05a)) (.fork (leaf 0x17627c4e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf1ddc256)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1bc33827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c4e821) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd2d9e33a)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021c437869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb355f2bc)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xea5cd252)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b435865) (leaf 0x110619430))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb824c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc3d802fe)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12e8ac)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea394718c5)) (.fork (leaf 0x104a07) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x120890)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de39c578a7)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe35bf37c)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xa213c2684b)) (.fork (leaf 0x14227448821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb956b236)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5b036)) (.fork (leaf 0x1b22844c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12b8a6)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1bc34867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4e899) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de39c718c7)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd159b244)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10616f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb155b2b4)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x129822)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x12223c46889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12689c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x11e88c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12620c09803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf7de825a)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca31452865)) (.fork (leaf 0x2022043e841) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcd593242)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1be35c678c7)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1aa34c62895)) (.fork (leaf 0x10a169) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a473869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdbdb035e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1d432855) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11d80a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x79072)) (.fork (leaf 0x1b62744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf3de0258)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234467851)) (.fork (leaf 0x398370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844f891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee39c63867)) (.fork (leaf 0x15623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd4da2246)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f637c6d89b)) (.fork (leaf 0xee1d439833) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb5563234)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023e478881)) (.fork (leaf 0x13225c4a889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12a8a4)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c678af)) (.fork (leaf 0x1a228448889) (leaf 0x145683286))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe0dba24c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x116a2b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11f88e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfbdf025c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x3812137c8a7115a047a134c9d711ae2a1446c426793ba11ac52a4049809215b44e942659ca213fc72942639142227c08f4261984230da088c1111395097e4e886970f39097643b89d484b7251c550894a84af197c32c42559c6604d471a42539b160e8c6c6424f9c0638144b08963023d04364e58a0f0219092e6ae8d72849337240998dca848b3954122424794ba132a11ac2351cbd091611a8e5c8487254c4a889ea848323f41fa89d2847f1364266423d9292276a11dc7090cb108e6701844d1c0908de41a8a73106508d672c81371cb502c605880c3023d08ce3688a930da505ce0b989da84631ffc415422f8f7e1e5a039c0730b4e275210cc2d9043108b624c849b0da108ae1d0839d020d08a64178aa11065089e30689c8844b13c42614223936a238446e89ea843f18444e4421985a2040a10ac6db151e1b52103c115022e041a102c99d0995080e27a84c284032134427810483ff130c0fec347068a040a0fdc83113a503ce4ea886f01e621ca0c8c9d7109606420fcce7b1d1505b60b68cd283ef05b466841f582da333a0f7c16d199907b60b68cca827b04f45f341eb827a2f920f4c13d17c5079e09e8be083c304f45ef415382a62f620edc15317ad07660a98bd483ab054c5e941d182a62f420b1c163177507260b18bb8838b058c5db41c382c62ed20e0c163176506fe0058baa836b05c45a941b382e22d420d8c171169d068e0b88b4c833f056c598416982d22c820cec169163d05ae0b58b1282ef05ac5884151960605dc0a88af4833705dc578419993820a5203ac9c100e9065e1eb88e513ad065614987f113b1064e4eb88d1154a23520c8c8ef119d063636d8a730db1061633886d8830704942cd88550b1d060608689ca82fb33946738173900e0aac4e9416d998e0004664416796522cac0b2c5a51399058e5d781291761054e5e68bcf029f19fc0b189da827f2ef45158bbe827b2f6c0968bdc8277179c4e840f597362e645b68a2516dd022e5c180f51709002e0058b9517062e14080800b02de05c45ca808b16862d4c5b2800b02e2056c5ca808b172e2dec5be8b6d16de2d845a8817d168104065ab8a2316b1022e5c28b831672284c59d400b8302022c0b88b5502de2d1c0b68b3702d22c9c080813d027e053c0a9813b00163a247438ab68017002c562413b82762b4a0a9c16515b9053e0a98aea827f053c57d413d827a2c2a080c1671631022e0b8816f02b605a40b58b6916d62d5c5ac8b5316862d1459c8b3b16662c84589810102a204fc5798af515de2b8c0458ae082032c0c57e8aff020205ca0c0c17102de056c5bf8b8116da2dbc0bc8b6516a62d140becb3116522834595417996de2db45ab8a1d16b105de0bb8adf02422b820bbc13f15c505ce30d89ca82e32d240958b4a82df056c0b68b3482b705bc0b8815b02a204fc5828b0715fe2bcc57a8aef15c6021c570417182d62c520b7c169164505b60b6816b02ce2c5a0b6c169164905ae5868003161d05a658d81251639059e09e815b161104f60a7813d15f1053e0a9814f15d1054e0b2815315b505960b281671d0e3a1455a416780162b0a0b2c13b15a1056e09e815115ed04f60a7813d15cd053e0a9814f15b1054e0a9815b1d0a3a0c559415b80162b020a9c13b159d054609e813f15c904f60a7813d15ad053e0a781511d063a04558415180162afa0a7c13b159904fe09e8ad5027e053c73f8e7d1559053e0058aba827f04ec564413d827a04fc7408e7f155d04fe0058abc827b2b2c09dc9c5158d002e4e08ab880130024535800a82730024534800a826f0024533800a826b0024532800a82670024531800a800f0024521800a800b00144fd8006825b00144fc8006825700144fb8006800700144fa8006800300044f98002825300044f88002824b00044f78002824300044f68002823f271c4e189e6820f27144e089e4820b270c4e389e2820727044e289e081ff002c4df800881fb26bc00540fb9312002a07cc903001503de40b800681e7204c00340ef9022001a06fc80d000d0366405800681af202400340d58fb2000a066c7d70005032e3e8800a818f1a4400340c58d1e001a061c68b000d03063428006817b1a0c00340b98d02001a05ac5d1000d02ce2e780068163173400340af8b92001a056c5c5000d02ae2e18006814b1704003409f8b0e000a04ec5830005026e2c08006813315fc00340978af6001a04ac577000d024e2ba8006812315c4003408f8ade001a046c53f0005022e29e8002810f14ec0014083800e14e4002407d800e14dc002407b800e14d40024079800e14cc0024071800e14c40024069800e14bc0024067800614ac0004065800614a400040638006149c000406180061494000405f8006148c000405d8a32002202dc51100110166284800880af141c00440558a0a0022029c4bb0011014625c8008809f12dc004404d88060022025c2c30009011615f800480870aec00240418572001201ec27b000100ce0b98004806305c4002402f82da0012016c13f000100ae09e8000805304ec0004027826e0002012c09d0009008e033800080430184000401f80be000200ec05b0009006e0028023000d00660028021000d005e002801f000d0056002801d000d004e002801b000d00460028019000d003e00080170005003600080110005) (q (ReplayFast.packedGroup 6 0x7d60fa82bd1b8d07d61248dd283df07bc15e8dc483df09246e841e983d207bc0be8cf083df0b0467f41e9857e34320f3c1e703d205f467741e9858233f20f3c2bf1a1507660ec81e702fa33b20f3c2c119f5076615f8d0883ab07540ec817d19d507661608cf883ab0afc683416d82da07541648cb683ab001c66241c383ee070c1648cb48387001c66141a383ea068c1648cb28347001c660419d83de06741648cb0833b001c65f419b833607a40808bc503b1066e0c48bf082ef05dc0f381d503862f0a0bbc18917dd059e0d182b302ce06740bb819b05850a9633489cc854738a40d98e2a854336cc6d882a11b620f8c6d942a1832e2752120c24107f2272a073c75113a61d543ab875305461fec08f855f105e0a8415240e5939200dc07380e505fa282414a41ff93be13bc0ff438793be13d40ff41418252062c0ae8140858b362c6c6828f05890dfe000881d10021f921bec1250b2a163a03fc129028e0502035c125014201fc035427593be136426642578252095a139c95112a609d4139434993be0d241014225844a277a0bcc17913b90de61c98a4d0729060e2fc870b0305012e4e6872714f21c92021c9d90086012c210410d821a044211bc23713a50dde26589de86eb130c4ef4373899a277a1b8c43b13b50dbe39189cc86db1c844e643698e4e27321b3c0010fc904d609a898e86cb24944ec4361928a276a1afc94d13b504de09b89b086bb250c4ed43579296276a1aac82b13a503a607489c886a30f244eb434f8c1227221a6c60b13910d2e3cc89d086871e544e8433f90e2275219cc87313a908a611489d2866720d44e94331905a274a196c82f13a50cae46c89d6864f23444eb432391a6275a190c41d13b10c7e0948140826704cc203431d825a1a4a18dc12500d50c6607289c8862f039c4e440eb81d6272218ac8d713ad0c4621089d8861f11ac4ee430d919e275a185c92713b1002600489bc86131e6c4e843078e3e2732182c92113b1042e08589ca821304244e54303898a277a180c1250b1d0b9631089ca838b1e744e841b18f2e27420b5c79313a104060e2810117462e945cd8b9901ea06c40808ba301ea2e645cd8ba50c6e2e145c48b7302d62d5c09d8b588363272408e89cb17062e245b9816b16ae2d6405bc5f7016e275a080c2e503622e145c1810103622e0c18182e5060205ac5ba8b5b03460acc0b3819d02ee0b0c0cd8aed14022bba181c1b117060b944e48b6f16e60c040b5410196da2dcc080816a86032d5c0548b5884c7362c1318d8c85ff27443ca8a950f3102fe4eb88e30bca064a05dc0bf0176040a17dc9c90f4a168c11342f998361b9c60e410f821e272a0c2c6df03090bde45188a913d50bd623589dc85870b0c58041b183622e3215cc2b91c9d0bc615c8e4c85cb06c45c7416782ce2cb2159c2b316790b8e042826b04150b864e685a105bf27343aa872285bb34e41918d3a85b731bc3ac8c7085ab362c44e8d8c819b275c46880cd04f10b3e37a81e5023e0b360028106859332b40b78caa858f31f463f8c6f18e2318c5208c5a858b22944f540e39392039450b80e2837f1efc3c941b38946274c4c0849b13b5067e24c817883030f24528417988d6294a0b8c22513bd03b64e480ed13fe03a20b7c7c313a1058e33d86d082b70ec444e89d482a710f44ed413f8242153a09ec9cd0e4e2a2c39141138cc21c7a078c85510a60412064c9cb03022844089408b93ae234c55488ce801704fc162813d02a605a45e581630366067c005815b02de05c45d58b99175a2d5c0bc808b16b22d5c5cd8b9916522cac06485ff1391022e5988b4501162d645ab8b9b17322ce459d80f10c2a272a045cb5316822d445b38b7b01162e420cfc19f16c206fc07a8b76836706fc07a81b316f62e4c0058bac858b06245fa413f980e3014162813f17ed0b160b48bc703b607ac0e4c18917e505a60e482c503622e4c0b481b316f90b165d481b1171a2e0c5c28ba71736289c5cc41b182d22de45bb817902d705445ae416982a2067c5b1415183620b14163816902d60b0c0a842c782ce2cba162c2b3167d0b0e16189cb15fe15ac57e42c395fa012457f40079972001c65d42c199e6001467a42bf9a060afc16b89d6857f09fc68142bd857a272c6df83f91b790af66de82411b7d0aee70f848d1c410ae64ef8e4b0516392215bce6b027239b20dace73001239d20d9c19f16ce06d4159816f1685067e0d982b702ce067a15bc2b31681059e59489cd1656059c03989c883132fa45f5818913b905f6673817d13b60ab467242b58cce1c7a159cb3901122cea158cb991736193c324811e855f34cc6a38d491a7234ec6968a571a450aae2aa86088553047c153c12b020d0a9642089ea8547274c41588350abe0a8408f883913d50a8641b829c853f1c944e6429d907a047a04dc6d5017a026c08f429b90da275214bc71d139902f636880bd0da90a561978325020d0a4e6378c710ede2732147cd8b1b1a094c45589d4851b2774165428b89b60a144ec42898992277a020c38d00820e4a143c857069e275a142c99b13990a0e0af820a850311d424089e884ff277441082e513a509f64ea8873153a21d213dc9cb0c4a0294310427990de275213bc92313b109d6325864d13d509ce4ab895312a2255408f86450c8e27aa138ce0312b2) (ReplayFast.packedGroup 6 0x59e0b382a3031104061518100800f0a8c21f8167000d0aee1518167057505f60b382a3087e05f46aa44b382ce0a8c0ea42c382ce0a8c1618c8a89630a8c0b381e083a30a8c0b381d083830a8c0b381c081eb0a8c0b380f485730a8c0b382b918c90eae00583aa874b002c1d242bd83f20af212ac1f904a907de0fc81f6879f37541e743cd9baa0f320f7c2a103dd07d61508daf03e912be6ea8dd8895b37546ed44ab8bba178408244a982be0c7a0dfc1bf13a1129e16384a598863132251c76d0ed2047a250c9cd0e021d5409e42ad93b6047c1fc87fb047905ce156817281d303ac4fe80e8893f34e41548d3a88fb238c23e449d93a615a44bf835480e701cc4e641818302275a24dcb9b0c6e2e62106c4fb02c20832249ce0b1c1a09c46f98df689230f8c1ea83148917274c16e8d46873f256422a89da80170a8c1cf800b08ce3022005c19b00150a8e5de82a3177a05345df42a393b20a945df41f9854627720b3c1f90076059a243c5ed0b6a0c02242c2f917ed12064b58969023d11fe5cd811d173106564ea819508fb168c13c40ef81ee03bc19f447988ee29d41fec9cd0ea60ff223bc9cd0ea6199414f40c3860e030c1b74425939a1ebc212447581821b4a21dcd591ae2360c21d447383660cb2238c6df023d11be6fe83db085a382c70682391be237da0bbc32f05f905464e6836d150e0dba07ac15101ea05da01cc1f90072059a236cd171a5911ae60d86fd183911a6701896b1c09119e60d81d7183911966c583af1b19118e6f28df688bf272c042810888bb306c37a8c1c805700ac0a94457988a3132228c117139509be6c5826f1b19113e4e9832d153e07ea225cc1b0dda3072224c9db1be608e41e98dfb1c1610b2223cc6f0ed231c218bc207062d10ee1e483e9079636a41e681ef0875110e3a88442888b15a44e5412f97362e640978131020d110e3ab89ea8883360c6cb431b80da0c6a21fccd50522335a027c04f13d110f63fc833288770f4c6ed842d087337a4218cdfb1c15056e0ad8106885b0af40fb823505e2072412281ea88571d5408f4429989a318a213c59b0601109633183068847166c1b64285933a0a144ea434d8132025c1a640af860e02bc14f4421908620fc4f5441f8f46097a20ec37509e90a460ca829113a9106e46f88e704850a7614e87690eda106a14ec7650eda1dbc3b4829d13d5106e420811e882b06cc25083548423083c516821088270414203813e839f073c154440f8366125c1aa44078d421a7c082440582fe040a201c089010a0b92185c9d913d6090c4b6830a88031fa43f9836684b7096c4ed409b86aa0cb406c809a87ff1a7434d810484af1a6c12b43fd8cca0db21fdc9071212041205ac9d50b420dbc05a833886ff241c1bf43f992aa255c08f416582ca27221bfc7eb06fd08fe11f89de87ef277c27a837507eb07cc0f8810287e3073c0e9822a869709441a543ed82ba0c7a0d3c1a7146206a2142c28509c227621f5c5eb06010f8e47283e313a90fa66cb8d9904a635fc6b08d6a87cb274434b87a306110dc64ed84fb02be0dc21efcd671b010e766b38d7a873334fc6aa43979a2634a215fcd131a5d07b60f682be871731d4645438998ea3242167cc4918bd0b266248c6483c3078461b41898312304a160cbfb182507560c48c0c833b2fec606417d800e0b246a04007800e0b04695400782fa06740ea800719b905f60be8d14833b0b3c0ce839919450b3e161839719190b0e15d838b18ed0aee15c838918c10ae615c82c318950ae60f082bb187107860e881e1184507460c481d1181d06260e0818917f90aa6197883b108a0c9415442b78dda0774167423b8d3e242409486770cc208ea159c8ff10910a66258829882a305441ce417782a22e240bb82b7174107060a881c105662e2a12ac25505710af615e82b887b7380470843d99bfe38421ebce011c1d0f4e6ff8e0e879f37746f743cd9bba37b21e5cdad03e90f266c48d9c878f361c6ce43c59b12366a1e1cd871b350f066ae8d74877f357c6b943bd9a6a352a1ddcd371a950ede69b8d4c876b07a468f416d992e05b21d9cc9902d90ec66368c80875b31b464143ab987e31521d2cc4118ad002e0058c2e873f002c616439d971207020a8c39d02a22d7a1cecb5b16e906d673181b483d739840da41db9cc6399a0e4ce611ccd04060808c168337040460a400b8202002c60c416983362ffa080c39d039207ac0ed810102d22f221cec19b18050e6e0cd8c00836b39940da42359cae08d215cce4505710bc672082f084ab387412a42bd9c3609520fbce1703ed07d66dd81f483df36e40f742499b6e092415e8dc2849309246e742c99a4e0b060be8d1083d3338c0f441e799c2079a0ecccdf03b10afe66d81d482fb001c15f82c119b205f467442c1858233da15fc2bf1a0905b6654816c8387329c0e141a3994a068a0f6cca10339001e1cc81ed000e327c1648cae800f001c65e439999120e5e639838b98ba0e2662382c3986a0aee60f81e1981607460c48bf883832e7c0bb4189856e06240f081d117822e740e0418983122fb215bcb8705672d6c5b8416795de059a0fccaed02cd06d60fc81b5056e39c20dac1b51cf107e60fc82b3056e39ba159c1b51ced095612a8e310576389a12ac2551c7507de0fb8e2f057638920fbc2551c71))) (q (q (ReplayFast.packedGroup 6 0xc7a0bec36f00960a14292405582aa0c7a027c311009e0c8402a8310800f155c19b853d000e0e642af817c890313240958480896f057c25b43898712068a2b6c0490da115ae01b8489828e12240d4455f9a4613f469243a58aae30f41d2455d98d20b1a058c71905f60d3c04a80b08ab30c1c058836e87db051c1f645579862146c61944a798b6319c253455193be0d0427a8374880b27440d884050aa115566fb8d93087d15463df89ca8a9f0fbc4e5454d899637ea2a5c81d103e0412202c4b70361061e0c384048a930e5c2a3c38b03d912e62f1881f097115163fd81fa8a8714f423781230a050876637821d18e113761108c4318e2313426e4365816e0d922a0c53d13962e1423f81d08a7f04142698366885b13d417141c18a7a0704216453d96ae2d64054453b989e318c294451b8a36274229cc5151a6110ee26c843b147e0dca1a8c0a706a1126e384870b02090a6e4ea829b15520cfa0e0c1c101ea126c5c24357847a2a8c1ab41f98752229c0fc453793a21e9417f4535816e133a14acd39052a34ea157cd47055e34e469d852b1a2e20ec0f18533834631e464744f79a7212b62888d3a887f09246f2438d871a29641c743b18b42047a0e1c8e303850c4e024831306a90b7e16f83b08387168c43c407f82be01fa0d1c43f034505b621f82a518d205b463e819b19260ef40e1824b0a2a0f0c69883b51a8e0f4c6ad84ad079507b621f81ec891710fc0e143b3887e0eca239c43f02d9001e21f800682fb10fc0be4317939200bc18b41f983f2041a21cc49708e50f6e6f889db03d237ec0f083db1bca0f2c6f082711c15026e4e988f701350efe68b8d3309160edc6ad83bf1ade0f0c6c183b51b2e0f4c28484390795122e699848a88af31f416382db08ad1326264839f020d13862b084e086c313dc27883608a63128c4e6452f98361bfc60e452d8ad21efc05e452b9a72211469d452998f6310c16745279bbe379220fc81f0ace0d521aec9db06ba2aac1b043e58e0227443dd83e5150a107a217cdf1085e37ca226ce031c0a258c2264525816e0c82291c5610dc61b52290c9df09d6273414284d908f910fe64e82511935040621f81010a3e3042080c1011851147e60d8c1d1476302219bcd511a9e0cdc4ef828713a91136701844d1c0909de1828aab04ed147631e8643023d146e38689cc8a3317ac2f7810482a7276c278815f02a512b66b78e0b1b0637ec6cb850909950f3e5fb82c1184a309c2338c0903390ec6061811e875b15a41d640498ad601244e543ad8f8e058a152c3b1075a31bc6388c6718b629020e7c667054a19940e781ac879b276412189eb13220d920fac1f5079d07660fa83cc8347068c0ec4189831230a221fc10118550f3e25683ce83d312b46f541e783ce10fc0f48d208a2f079c68e451583ce346a0f7cdab03dd0b1612989d504de1bcc37782c484a327343d98251139114063fb850081d7272408b80a301d502d605a89cc89bf0d0426f414d82860532151c2a313ad07564e887bf03a911e623c89cc8a27107c4e8441d93be1c3420e43eb8e16166c1f5451190760a5442281f8889b116c226450f8e0a164c2d583008a1b1c2c2d4859307d50dfe429837e85170a2c14441998522066203ac07300e90b061cd82c082771c1409d4273848609cc3d682268a17277410c45099b5207ba283c5690da1138637186d6899f273427083068277166c26740a9815204ec4e443b5876a0f32282c27113b5140e0e884b104c2119c60444af9b2609262578da50491130626089d688e31b8c23841238032005c5cd8b99025e048c4e4849b139514061fd87e906cd13f669c8a571a7513e61c08d7689db215c27644f3811613b619a89d489d7277c1818a6106ed0cb64e988f70ad20cb221ec9d311de10f2274c9cb11ee0b92272c8e311b5047608e864913910a1614289cc89c7177c2cb8705099d03a607489c889c32a5c14b44df93ae0cd44ea8857017d13766318c78885b27245b7842c89b707dc21cc4ad0871122e157848a89af23dc4e5447d88fa2752269c85910b60412267c85b0b720c0225cc5670d32155409f428389f60a0a0f1cc6f094631c20efc1df03c627a2051c0a10146040a226c44d08b2276c0838961097113366cb8e0b1b5237ec0f784cb895a37a225dc17f09751326229895913b5131e2fd85f9020904260848a17021513163d183068293051c0a483648983207415141658f4a168c1a7407380e6059225dc483097512fe45683f9097b000c1d48106897700dc0d444b98006047a109c213141e083a228c5fd08a203a225bc16f0f7612da117c697045d0f961f289d0896f021410544518bca17cc22889c887cb1eec1f244b5816e06b20abc7a30f5206aa0a6c15702fe0c7a05bc14d054a2762054c0a9016e272a249cd231a8a343c1cb446f983630740ee81e5020d00be0d4802f0355046608c811b13d110ee4ef84d9098910b607a81c108fe2e0a151c8f70be60c32117c5f3045d07e6096811e83c307840fc846e83c327640fc8dfd07b6124c21641d58bae071201cc2a31812272401c8b6f03aa098424281e0854307e41508dd51a92356c6a1843a889307e422443cb83f210b21dac2a107950926150824887370a8c1cd41ed887e07b20ecc43f03b1079e21f81e6833710fc1da41898546066a0b4c2a302d1) (ReplayFast.packedGroup 6 0x7f41fb41358e020b7c267813d04b612d41788443121a04d20f5c2970946084a0e4c1c903d515c64ed867b0ae1175625a830684b7276c12d82ac8b9f274438087bb038915ee01782a884e7365c2848272869f0d3c2bd451d973614745cc45a98dd21bac4f5459188660dd2089c9cd0e121e9408941d58f4a07521f6cd231a62274c6878559189a318c63c82af0b5e15cc68b8d831a5a365c1f683af93a609941d7883b1a7514ae07a819c881b351c2b943999886273469189d31a1e2fdc1cc83970baa151a1d7cd2313a6343c13283a71a7234ec167832508190e666878bf70732173c2ee41e19a62351c1e083c303c10e9e13283050a560e5c0f1854683c334b42b982651b0607820efc3af074e077a294c23b0a5115c64ed89a7100a0d72294c37f098d13766c28d96869f316c1a784dd0a51121e2438c1a8a03306c1af8c1c8163275438980b08767018c033850083cf0ecc0f3447388e6079a0cdc3b3033508d6239819a83b708d40ed41c9846a07221e0c571078115d62b88d708ae715c46b74189831215d2080c1010ae9122e64a848a8ab3309c2b940b581e602d20c0c5e5068206020dfc1bf13a10d9e4838366887710ec4ef441f883e274a228c5e508a2272216bc85505ad112622489d687cb0f944e842578e1e242433c825687db35ac2848d7f04e7132c6c983ec83db09cc0f6453b84920f7c6c941a38ab216920bbcc5b094e14ec6498c8f0916068a01ac03502ed0b0e16181ec884f16a47014009934200221c5c5ad084d0d464eb834106a10a9e153853a82cb05944e4429383da0e2c6378c71052616422efc261059115de167840d82560982139cc430585073613989c8839707340e580c88813102420681af835e27f40d643059a8a15da063c9cd0cca0c14063836c8bbb310c4e68399000e34e469d852b1076078a153c2a718f1176e02b89e889bb098400284dd08dd049e5cd81271731173e60d8c1d0896077424f45b19a1e345c69684ad076a380c702846908aa15e66bb84bd093e365c6a185090aee132c6b585b10af110fe0d584b50b9d0fb621f857883bf077c083417582ea0fb22eac1ed03c611741614459850a136429242a785b6316a127ce031c0a093c22d8459054d042608489ca8ba709242bf8d928ba331bc14e8c708b4f05d42d342ad810601e403e82ac869f316c63c8529069e078a1a8c3ef06a1153e0f48dfa830302a42eb854f0301173e12884ce8b8b04ac15d433796da2fdc2e28261000a0cda2e6c44b093d149e69c8d3b0a56149a2c3c80109390d3e22e8260811b02341a744fd8b0e0d3a1c6c1730719124e2bb84fd0925172e696826483c3365c6b585091afe07d425781e08b93324c24545c7984a15ca2e2cb6d13922fdc130850308960ac2243c2b718390b5e2cd848684cb350c2bb41a38a2a068c132427f85ae09fc4eb44878e0a121a2e1c15d05c516a62d48e048b8319cc4ab86650ea60c72256cd31076e092c6878d771a2e09946968d8b1b1a0a844568d391a620edc1258d0f1aee345c1328d2d08ca12b415045bf9aee127c25e85b39a8e0f0c2b883b51ade0f4c6c185b28b7b098462745078f7e141a2dcc261059d07e66c58d8d08ca07e22a4c549073116de1cb84f7073107e645681f88b6b35fc1e7cd430aee35aa095cc1b183a11bc095835e874b2fdc0b481010aea07041e7857318a61574649848b0a2a34c41d282a508e6066c1de824b1aee05b41508465075234b42378d17057214ca2d9c4cd079516c66f28d7f095d16be64781a28b5709846278c6288630f4c2658431079516a622c845b020d120670184811c0910f64e9883b0879169e0f883ec8213021408445a5820a0fae2db83ea837f1efc0df8a990361167e1cb839881af037c06b825c856b27344cc82b4884b31bc1108c7080131f0400440b5939a1ebc21280b5023d166669c84211a751656079811e84070d0410145918eca27aa2c7c9d1093614da2c6c4f50421162e2f289d084b72a4412d45839812160a2c4c8f70629161e04a82268227168c4cc81128b0b238c1a74583896615f22c0c567027d033e06980ce8aff119408383a99b160ea46c6457d84c21214281425b80f201f412d40cf819e06a225ecd8b1b1a119425e826e86cf1fac400836686bf1bb437a811e84b7276c1fc835f04b61fec339811e8af731bc63c45578fd6126a23ac12b023d031606284748a87159c368453d8fd611f2293c83b023d139e4eb884b11de0c52178c7550ea6110c41c811e848b0bc4122444991c6212c22444d193be13442738376889317644798314877f1ffc11b41358dee04d219bc5570a85099619b8265077d0f6e13283da83c309940f481e10892149a281c5570a7a140a0b6c33704ca05b22bcc26503c10a8619b8265054100e629e855700710f2e13283ca87330cdc1cc43c1866e0f02125c3370495059e29e8166857714f42ab82ba896714f425942c38a7a155c16144b18a7a155c25841d18a7a074207ac53d01e909862ab82608573155c29e82b88757155c1d5400b8aae002c61f8c56846b099411a424584ca09122bbc3371ab115d62ab8c3c8ae7155c61d4571866e356a2b7c049021915664e988fb0aca0d520bec13d02f90c0e4ef8373147e0c0a292c0f30ab102c607980b086af276c338895706ad132628d82fe88571d4c215436f828e)) (q (ReplayFast.packedGroup 6 0x7040ce8559189a31a416385c90a2a34c41db824b0072316c1098c63069e0abc2d785731a2e360c69683c90b620ed46f985790a5219c4223876912ae022c1f6831d051e1bac3748222803b275c4e989db0a520d9c1388df10366120c01b805917ee05a4080800b188631441528d77181230446918d9f1a1e38fc1fb81f1066a32146b08235003a2fdc0b481010016310c62882a51a1e321411a8d61181230444cc8d9f13ae238c2d187a5017e11f4134824111ee2e1407a819d0ab2313463482c70b92145406787a50b461c042e7813d080e1cdc0c140cf98b6318c1a785af095a377c2b58147123e0374069831f060e04340a7877f0f0a15b200ecb6f038206742ac8c4d18d20b1c2e485151a620edc125801d08fe00dc067870104a203b420381830b361cdc09e40cf805e15ac6ef8038803b316c63182af069e15cc2d78d831a2e12b41e48d2d1bbe0ebc0a38d6b07d206b418f8d7f0a1200740aa81f50ba60f6a04dc0370906275c47185a30f4a09a418388f7016e12d425d80cf037606e406e80c880530bb416589d313b60d9c4eb8037090623bc402843d04d20d5419988e30126073c06881290346272c06289990e0200a4128809a81a30b4416c81fd07ed031627a81f10b85026e380842b009502060de81ab01a2036c0e5405993a6275c4e585f311ee0a8c19685690f7e211441d827b023e026c33280c50eee1e1402540418b461e94267403997ee05a40808c4318a230246088b6f038206742ac8c4d18d20b1c2e4851500160a9411a8d231a620edc1258d7713a6266438080411a8e15cc6c183c9076a015c2bc82a91a5a0cb468b8b850b5e00e416482a680af11dc1fe804d84a201cc07140419a7600a412882e108ee149a014c02f01c60aa403983fc804f01342ed401f817a2fdc0b48c09182227741658d2313a6118404382d313ae27344cc8d9f006e274413f8e130906343c080800b1a720bf41f083dd032e0f9c6b08269048223dc4e58b8501ea06742ac8c53054a043c16589d313ae065c13488f7170a272c2308d9f0366123c24a801f09de11fc1f3819707ba0f846048999006e120c71f804101c2168c3d281a9016e00a401384cf052e13ac109821b00b1010601c80d702be02140f8828309d6084c12c8058803f13bc16589d313ae065c13488f71396090416c8483043207f4040837900820f9c0cb83dd07c200dc00f837301c2168c02b802f0356077c13e410f93b637c41388e3f0222310c6268c69058e066c0b18bf702d230246088b8501ea06742ac8483006e310c62689cb08fe0f846b08d0f05b602140f88c8502322dbc1d28ddf0ad6051c06880db063e0824087416398b602140f88c63190a0d3c2e485af0a2a12b46ef856b028e134412680d101b606b4087805300ba27a208cc0e10b461e9429a81a882230b4416c81fd07ed025620380950209035e6878bf702d2040460880f5033a15646298c43189a31a416382c9054e122c28a8d2300160a940cd83bd025235846bb89d31332044404180790fde03cc06b826f04ba166c07b81fb0ace04141bf81e11a2e16bc64241118e0235846878bf702d2040460880f5033a15646298483006e310c6268c69058e0b24153848b0a2a34c46a3857300160a940cd83bd049635dc6c183c9133207c42548c85029a01fc05b85af1bbe345c1da85b11a5a15e46f9807b12ae1d4c3388477063a0d7c0ab40ed84a2173a02cc05913d102f64ee82cb13a6021c16989d7139a00dc4e8827f1c26120c0d988ef04d20f8c17e843d0232058c0d982cb13ae274c477826907c6238c2308d9f006e120c0e68e3f01da0cd41c283811ac204d44e5847f1a1e2fdc0b48101001630246088b6f038206742ac8c53054a120c6218c4d18d20b1c0cd843d0232078c16a8d2313a62e142be82c9054e122c28a8d31076e092c0ee8d0f17ee05a40808c0918222dbc0e0819d0ab2314c01b8c43189a31a4163847f170a15f416482a70916145400582a50336348c69883b7049604a421e811913a623bc16a89990e02044409d8c850b5e0abc68b85731a5a0f1405e837f0ffe37cc1998325065e04ac24082bb074e35ac6c28d970a1207d41e983cb1c1637ec2658ddf03e2051c25440bd8f76274c20380bd0209077662d81f1059e321403f83890a8e0abc1cc8ddf1a2e0e5c15f8573060a0f146b583b51b0a0f7c13941cd85a20b640fe83f682c7276c1b385290476201420f849b020a060c1c58891023e19c41ae413593a623bc1f5832d0ad21efc1aa87ff080e14b436a82a903ba050c0d6411193a623bc01b80a9098e1ffc1998313064a044418b811504a20b84288411993a61584422844e817b173c2b38251089e02f42bd40ed83e2089204ac5670f76058a00fc0a103fe0dcc00f8057023227a412680ec810f277404389d705a5021e4e488e313a2179413f89dd090606cc16982cb05b20b442308269064e274c47b88f511da26cc4e589cd1332168c3d282fb02ca00ec04a80871392238c2f282fb02ca02543d285a313320b2c4e982d304d223dc4e588ef08c20b4416c84ef026a057c1fb81f1066a0c7c0798525016e1c040f5413589de0b4c134824105b208640fe8081083a0dcc1bc83630a49021e4ed8367039a096c09a83f709ea07c419a80f304fa1494059849b0efe1e1408f80870b8602f212dc2d105b2) (ReplayFast.packedGroup 6 0x516069830e80ab051402a40c1939a1e8c08d405b811202144e587bf0be6016a05cc0b90181098e60e8c1b18de31c4212876d056d0306060829e82bb057421642618006151a12ec2cb04ba274a001c4250005097613f82d30545029e05380a9061908b624b80d3045a101c12dc81d0345096627784c2848f272c2f988f704f5041e01083188007078c001821d020d090e235847508dd068e0d189d2846304143ff853e8193098c001815a807f00fc0644227939a1674250422586de040a111c5530ab604fa10dc1db093d044e08980f0842f13fc277835c8417277424c830e839f27544e485e511c61e942d181cf05f5080603e807b08fe14744e541f7820a158c20941898312306c080816917ee28e460e41ef891a25ca06bc0d713b9015e23c805682c712c40b141338266275a063c0c713b107560ea89d0803f007c4eb41eb85a62772004c97d001107960f884a883c3277c123837482d705ac4e8406f867a01ba0efc84f07d5056e0ad8d8a83bb275c1694015802a004423741db8036005c23741d789f60e3a08ac2d313b903a63ac821680db272408a806d01d1073e27e8524839b273424d81b9060d072e4e487ab09f906ee096826282b73634232815a82d706c454c816a83170b2c1bf89d281ef27740c5817880df01bc01c40df81be03dc198411b823627320dcc285060506d60b988050721058e0b185ae836709044778392834723bc118419b9b2a09220c7cc4d094e31a422b417d829e19ec105417793b625fc2b841759392168c471822682c707041cd8c110b8e313c15c82a7139904e60fb813882ab1c2c180414b98b60b0a09dc9cb170a11fc25940a5814a0df209cc255048a072209bc15905c504d61c9824106a904ce0c9832b103a131a097c24b0785046e2cd82b4823311c436e41118b460ad2087c2490b6a364a086c5f90275042e10085a481c3168419f40dd831e0372023c9cb008e09ac07040ed823604ca073ce1303ed03864e583f3021103760c58102808301044e640db83ae055a06bc2d313ad034e0d989dc81a327245b78540819f351c1e040b18a8e0b6c4e6408d95520234078409b906e0bc2043c06904dd01fe16989dc80bb274c69282dd0b95016e22284e880b3076c0da404f88fa2dba018c01d13b200c416c85a7017a0e1a021c9d10f4a17942e7403188c2016400e89d908f609fc169826713a6021c4e4803713ae23bc4e8826907c60bf401880bd01360b644e681b3070a0e040fe807f028e15ac09a89db0642010c02d824d1396201410383330626042c194805d009d026e16c82d107ed021e4eb88e30b16139a02cce131a1e2fdc0b48c0918220404005801d13b211ec6218c51054a27346f0808709ea02c44ed8df1019e0d041a28347066a367c0c3850b1ac2099c05e8147063e09fc4e98d23040a0c8418881551c7e026c0ce8559189a31a4163819b00b2343c5fb81690202002c6218c51054a15646268c69058e066c2048c851a1e310c2ac8c4d18d20b1c2e485151a620edc12580d104c23074225845d03ca093c2df40599392238c00f8b85066e035c4e689c911c638fc19a8d610682367c621805901a6321206bc2c9054e321c245851501a334c41db824b188631346bb8d0f139a0b2415382af0b5e15cc68b84ad1b0634b470283c912c60342069cc5b1aee343c2ac8c4d18d20b1c2e485151a620edc1258c63069e0abc2d785731a2e12b46c18d2d1c0638141e4896308b603461da8578819f0b6416883f6806327640a58311006206b205ec1f303e2142a058c01d13b202c41a28347030e01ac28540b185b20b441fb409b81ea07045c28b6f0117238c00f408793ae0b4a040c6f50da501ae0f8807e80b3273438089c90b461e942f284cf016205f2028cd9303dd013628b8d30807307cc035402984760412013c3b3023d007e2ec8588803b27740d98bf702d204040058d0f1c2609fc4e8808705a6275c6cf89cd05960b64168846113a6007424c846713b637c41388367003e0bb40148d77004e04a46218c51054a00e44e98999006e13d4135808503e205740a0820b042e02dc3808759053e0db404d804c8073272c5c188f7054603d413489b513660b044718e3f0b8e2dbc6268c69058e066c1fb81f102ea050419a8ddf016e050c6b0803911ba274c4e588f7098e266438082d70f7a039c082829f06da15943d0886504520b9412184210e8204da01cc56904520c94197812f0afe140c0bb8c84804f0b4416c81fd07ed007e16589d308c20b4c4eb803709060bf40cb826911ee020200ec9dd0596118416882d9010e0b4c4e689d104fe384c05e801f05da044400e89dd036609fc4e882d3139a0b2c00f80591c7e02f427789dd092a2fdc0b481010016021c241803708c2384c13f89d105a6275c4e6801f0222310c62882a505da01446bb8c0918220b2c69189d305a20b646cf8d0f036611fc1fb815f010a07c42548335190a053403f84eb016e358411a8ddf0116090447b88ed11ea2e1407a819d0ab2313463482c70b92145469883b70496009c4cc80410071009e62d82830426318c12c834f055e16bc2b98d171b0634b41e485b1076a37cc2bc84350ce2111c3b48957071e0fb418e8027051e1bac374813913d5022e5fb81690202002c6218c51054a343c11a8d771812304469189d31b3e275c13488e316de)))) (q (q (q (ReplayFast.packedGroup 6 0xcbc18a834113bd054601b803b058d023e047821e80ef12d41b44063939a266409e815100ee0db2030c06100c60a6a124c59f043a109414a42438006152211fc2f90b7a08fa09cc4cd027108fe17c8c85139a0f9462d822198c6027a0dfc9d10be606fa0f7c27f04820ee418641c1871e29841ca411d833a16e42a38d2313a6167c08e80068377346415f41af850e0dd20d5c3e307a20c520d3c2cf0b72048c24341998a4e0b744e940cf819e03241cb4171815606bc5fb415798120e9a08bc2430b71038e206839b0193157c69640c793b2199c4ca896f04ed00fe4e58117007d03064ea80f104f902de62680ab8382171c2ac851f0339019e1cf8066813f310c4e6853307160b6c62d85b8813b055c2ea407784a2069a03ac7fb09461632033c2490192364a016c4670b8d001600289d513be0a8c17e400593ba0b64168817113be13bc4ef89dd05b20b441fa89311212277406382ab05660b9c016893b13ae0b64168806707f6277c0fe809d05d2027c1a389d3000a061c0bc8437063e02dc1b68736800b277c4ee82d903fa274425b837705d20d1c19782d102be084c0c381ef013a027c4ee8a5305a205e40f280b7083206ec4e681cf060e030405582210f4a0944178803705e6038c0d58075056e01dc36982990ac2066400284a280cf277c4ee82d903fa0b4417389d30566277c49d8931120e27440f7806707e907be4ee849901ed019e02f840703dd00b64ef802d09de277a016c33505ce274c15589d7018e022401681b306c60dca016c9dd05a20b6413f82e70556275c4ef89391262024c199841f07f6049408181e1047e00b44e8806702f10ba64cc89cc85cf277416542b393ba0b2c4e582ab13ae274c47b893904fe1272155c9dd05a50a161b989cd050a199c262429b89561eac15540c793ba031c16589d284070bdc23841ff870a129a07dc9d10d4206fa063c939018e272c07d89d711ee0aa44ee40fb81f62772063c9dd018e0b4c4eb40fb85d20b9c4ef83f50405031e4e880fb018e24ec49882a302f203744ea86a303de0fec0c189cc83df277c27781210ace07fc25b86d081bb27744ef800d04b205e41a380dc8137026c21540fb93be07c40f989dd0431031e4e884331276277c4ee849905a20b641fa80fb092e274c16989d70b2207f40f089d511ee272c4988907096e031c1fd84070a8503ee4ee849713a610cc4ef893904fe0b4416982d9081e275c2b383fb07ea07844ea80c7939a060c4e840ad84fe0b2c4e988ef0125019e4ec805f00ce273424d80c10b36019416882d313ae21540c182f105220bac056833507ed02b64ec89cd133209e4077829b11c22374056811f018e03ec0f78847056625d207ac0f50b8e156428f852a874f0de46088559035e2fdc29543a5858216f417c8bf683530eac0d4423586fa0e1415284a704690b8617089d082cf0de40b3439b9a9215ca1cccd490ae90e5e6a483c08727351c2ba43918a2e34ca190c51506410e2e63d85ae8313062462843898312314a005c189001504060808c50870b0404629437d8202002a164c50305910b3e28182ce8583140c62741c183820b021b3c1c1073503d607a82c085870b0c082417182e2277a1a8c21913b9073e0e789cc8463152c11841f78a3207da088c1111399097e12f89d085730ae44eb432b85a6277218bc07106550b864e988f70f46097c170849a838b343c0e241a9854a06a211ac5c908e506a60d48472838b071411a8c84838b07145fb81690202002c1528c4318a107161b3837d020206241cd8c0901ea07045c28b8316de0a9c4ef835113a21eac34b87bf0bae07142b484b913ba05ec10589db12fe27343858709062e126a1a8c9d707aa0d421bec00b18863144152823519090de607a839a86cf274c1534273884a0054297827286cb272c5c2847f02cd02c615d80b086bb25fc270414b92fe148c0c2811e816302c40a541818bca06044eb409592fe0252112c187044907564e8840703a90d3e13f82d30629097e2f9825e86130c2454281c48127024c1aa43379836307400a86f50901017602e849304c90cbe27689de865b126c060430584ca0c142af839682cb27242f28164823b2e6c5cc8123023a13da195c0830a610ca66c588a51b190c9e4ee82ca850327541408030862315a43e3831085030a4413c41af98120be416f41a9831e1722029c28113d20c3c02981ae805f276401781a9097e0d92163c9c90bca0b1a0ddc9cd133206ea0b8c3f502e1003e2c182ce801b003c00681fe83772734385842282b706ec0ad432593a620144bf841e86430edc1dd855f1a610c664e9856912fe1a7c203831793a623dc400854b06a90c4e4bf83ac833b07040ce43118b7623ec316420b93ba120c10542fd85fa277416883f4860312940b642fd85b2277217dc515077a34c412585b285e303c400e42e5869e16ba171c84b09c90b862c389d285bf30442e3422f845e2742020c4b5139a266402042cd81a6126434b86d4858f16144e4427784ee276212fc9d10f7e097a161c7f50fd214fa15cc8e309cd0abe60d8c1d0de21bdc4f541198d2e0462121c52f04850aa613f82cb09390a9e16589dc84b309644ef411393aa27344e48113039d0a8e4ef84ef03c1069e05b81a68407080c4ef409381260cca14fc9df09e2078213dc357023d09ce10e82cd03c5) (ReplayFast.packedGroup 6 0xdc241806913b209c40168c43189a063c2e48d0f09ea09ac042805f05fa0acc06885a30082018c0db80e880bf348c29c81c50642384c4e98ddf13b200dc3808e3f1aee345c0678d2d0542017a034c9dd13be05b201dc9dd05a5009e01381eb13ad009e01389dd13b605ec0cf402793be0a9c4e989c9007601a44ec807d1392179415389d3007601a403b827d136626d44ec823b0cce0f9402d84f5097225fc3d2808d0b3a165c013854b020a0fec04186710dbe255c114880102320c7414e823d02de0832046c9c900760cd415389d300d2276433384b90f4a023440e81cc811b0a9c4e9803b13920f9403489d9066a01dc13e89b3136a199c02d84f5097225fc3d282e10452272c135808d0a361c2c1458211053e05f41fd8297055a0a72046c33513a601a44ec84f5050901f64ea85a3022101de4ec83e509ea12e434b897f0bca1e9411784c90b1e06c42028001103a200448386cb0f6e1f040e38161047a02ec20d80c680d30f944e485e513ba05744ea88e301a900ee71f82a71a46274c5b68367190a27745fb817b015600ec4ec8ddf04e201dc62d81ff046a172405282a713a601dc02d84f50076276411d82711bbe2db45fb80ab13ba05ec4e48e3f12fe348c1b38c851aee094c19a808d1c2609f403485a30b3a165c6b1854b026a0e84687819f09ee37c405c81eb1b3d01a64e4827d1c262db45fb80ab13ba310c626833504a60d9c4e9805b09ea276411d82711bbe0e140bd8e3f12fe348c1be8d0f033e37c4034851b0e161dfc144854b013604d4096821d026e0d8c1238d6303320452034c9d300b625fc13f89c90f4a277409e817b033e37c42418d0f04fa384c4d989b516da2fdc0558c43189a0cd412984f504e20d9c1c28e3f1a4635dc09a83f100d20cd40dc80c280d302746b180c104a6348c4e98b6d06ce0df4034807d0ec61dac0f18599022903060cc80b91b3e0b4a046c335054e274c03b805b09ea00ec4ec823b12fe27242f287a513ba14dc264870b0512152c046809b0d9a1b140b540a593aa358468783210a72092c1958e13033e367c6f8813903a214cc6318c43189902764cc81510139026e2418229026a0d641ad8035045502360ac8137080a0c644e540778076276411d8bf7054e274c4bf89c90bca1e94642870100860bfc35086c50d761704013807713b21aec2e086c5139219ec38082db04e2377c5b6836701560e144ee817b13a6348c1be87a51aee026c19a823b13a625fc4e485e50f4a238c0ba899906fe023427e840703060294044811f0fde1fec0e18217074606cc06f409b9ac6343c1058df103d6367c11382ce80ef2754471817513320302013c9d3139216742cb81050a9620041aa81fb117622bc1a68026807727744e482a713a617940c989dd08f605ec15389d312fe27242f287a50e02010c17f86c5136a26cc13f830f037a00ec19a843a8077275447185a302ca13f401d80770856026c2a2419382ba275447180d482bb0cd426c8302822327243d288e306fe03fe08880610935035616882d905360a641fa815d09ad031e4ec866703260c8c06a88ed018e0f3407f830a844f089c293416d8b4e0a6a0a1c59f0036087424f41159aee05b408a8d9e8283040c0a18140819335dc06442c5914e000a064c3e90192360a147cd77078e0f0c6c182531ac2038a064c39301920e620dac28f065206d20e8c01b043a16fa098c169015607fc2e48ddf1a46274c6bb8139044207445cd8b9902460804321813109ee07e405c41399a46345c6968d77064214e416e824b1b06377c6bb83c7076a0a846ef89d900220b9c2408138836b16a416240c189fa0304059808d0b2904e60fc8138826b274c0da8134845308a40fd82410719017668c8d2d00b9006e638831718dd006600d801905290b9e03480710331004e03e808303310046008801305290b7668780e2805300a44ef42c7843227720e9c2d706fe0412014c02903e207cc0aac21913b903762d6859302a901962848e3f0861017e4cc8d39002e0bb402b4029805207ac4eb4017893e005c69c84f705de16843aa8062805300a4153856113a500a601689d30ad200a44e589dd05b205741c34029805a274c2b48028805b2774165402985ba05dc4e489cb13ba00dc16380dd06fe2dbc1b38365005a11fc16e8df11a1e35dc1698d9f005232141538d2313ba05ec2418367070a2e1471f82db04e2384c4cc837d00ca017c2cd818302f213ac36282e917ee0b0421f82f103a60dac175841703f2358469c82e685d31c043d1866706121cb439442e79bbe05b206ec9dd13b6126406e42dd93ba05ec0cf40ad900a02b2167c2531c2638fc18042c793aa0afe27a81e0856f27740bd819e8567177c04f40bb8176272a155c3051ad50a8e608802c84fb07ac13e40bb84d602ea110cc5b044102e60ff82350b920bea014c567005102be05c80af023d09f64ef827d0d9a1e944eb87010d8a0c2213ec9d713ba0b2c4e9827d11ee272c062829b86a20b4416c834707ed09f64ee827d13ae1794471829984fe0b4416c825107ed09f636289d704fa275419a841c84fb1b343d28308815302a41a14243893e090a139c53304e6027a071cd1701c508862de822081fb16f42ef409181fa27aa047c091011d02ee4e583ef018a02ec22f40e38722038a09cc3d30271067e0cf89dc84a3)) (q (ReplayFast.packedGroup 6 0x23e0478331012e034208dc9d311de0c92063c1bb0555021e08d83ce80f7021c03d80c682270abc454850080bb348c02e40879ac227542578087018f348c06389d2800f001c093859e80cf15341ec807700b201cc04580a51c0a11a403384628183153406040f18032004c13040c187b201d604580750181039e1ef85548187022c03940b986ce030c06240ab82ae0de415140a59c1a039a03ace0b00e9022e70580e680ef384c03b408584960212031c0630ab9013602680b880bf022c4eb404d80be0e92021c1e70149007e2e481a9014900364ed800d13ba277c14f81f103e60862006c00d13a60c9a006c9d1001a273438087bb13be272400f81810a25007e5b68131018a0d9c1c28c43190a06a40c785c9139227343d2800d13aa35844ef89db014a092c00f89c9139a1e94006870113be010c4ea89cd1332036c350811313ad010e0c085ce803f27646f08239026a277c1938d2318122db45fb819d13ba0d9c06283851886063c64285c91c2637cc4e486a301b61a8434f817913ae367c021827f01e200c4471801f05d62e1469c8d0f0156013209ac1810b9d010e4e489d701be207402189cc826327744ed817b033d045e4ea899910a614f2055cc4316da2fdc0558c4d022e2732006c9d1139a04c44ee82d313ae367c4ef800d03e207cc10c406593ba07cc0f88218801b27244ea85a30bca1e9447184fd18b62db400b80c5188631346318c09007e276c4ef8e1309e235841b38259069208140068347039e03cc64281e31a1e172411a85330642092c09a8065051a348a09ac9c9032a27744ea813501eb00740c3817880cb37cc4ed89d91bc208e4032402d9a46274c62d8b6d01ea00b209ac9c913aa168c13c80610aad04c64e4832713a6275409889dd05a504c606f827e800f348c0f68249000d04b602383de82571b843728202808f380c7028469008d017e02f80c481d303a40f6412783b6173206ac21d0a65010e4e8804309c6101a00acb851396005406a411796da045c4e44123881a038c00c801302560882090c36701560e14031855d0b92038c20680e902c5045e05c8117056504760318c628237088423641198a8e098c0f640b985660be41318bf70171045e5cd8b990246192424340c98192377a08ac25309b904461bf809480cb01341738d6113aa35dc02680e300c904066bf8011079d03de00c857681eb086c2cf40e98032004c09540df93ae179415c401b9a46274c2e4853905ba1034299801b093d036e16989dc81af06d460e405d80ba35aa06ac1270161034604c821e800f343c00340cf813a0f641388df2819308e4282403b895e258c22d803a818f12bc0cd84650b6e0e72040c561010103161b38170807f0e242534003800600fa034c9cb170a11fc0344065802207e403240b980d214ca026c04d1a2e0a3c69683b504ca0f4c06480b88053277c01489d913ba169c05e82d9070d030e23382de818301cc02c40bb9afe0b9c1e7405f88ce017a032c3c308820ed403240b980ee14240e484db00e502de1ec809d047237c204dcde5013502966878320814307a41eb409d89960f5a04dc4cb1bf902366c28d98810b360c1e3407d9b063662005c00b054901de71f82bc80eb38fc12a40739c7e0912029c05313b9018603089c880df0c244e840698592018e05582c080bf059c2e3404b84960f12023c45312d20e7c121402983d6277401489db02f6082a014c2a7002e120c0bd89d3100a275c477802904fe05141aa402d9a46274c5c289cb02860472013c41d0509005e15b89dd004e00b44ea89df066a107400b402793ae0b4a00bc027002e1e8c12f40399a1e11b2016c0d7002e011c4ed89dd0596274c01689d91332009c33387a313be17cc0c588f70072146c384870b0936152c1ff81210aca04fc111841d068207f4279825101ee1dfc20a840300ea0a5c43386b504ed00e600b80270f46097a016c01713b6011c4ec802713ba0b2c4e980d704ae1ef438087a306121a740e9402793ba00b44e589df13ba0b6402580c503fa10744ef802713ba272c16c804b018a07f400b804713b21e8c15a807300720b1a016c02d13a9012e4ee82d313ae005c4ed804713b2062c33387a30e02012c08d873107fe0c22023c9df13ba05b201fc1170a8d005e4ee817b002e12640bc401793ba005c4ea802d93be0cd416c82d107ed005e00b829113be27740bd848305a20b641fa89df061e0d24018401793b600b4153804713ae277c4ee803f13b213d40138d0f1c26367c0e2899904e237c42338bf71c7e321416882d907ea005c1c3834903c2031423e8d6117062dbc098401793ba009c0bd8c4305b20b4402389d713b600fc24182a713b2343c4e98e131a4600dc4cc82711bbe37c464282db0e02017c00b83f717ee05a408089df07ea0df471f8335068e0cbc6b0814108fa12f45b780b70229017e38085c101b611da023c9dd05a500fe4ee89df02d900ee24f85b4805309f4014402d804e00b40238d23190a2fdc0b48b8501ea272c042826b13be13d4062803b1b3e37c44ed89dd1c7e35dc02f89d91bbe09c470982d902aa07f403780a103e60c6c6b0803f026e0a542bf8d0f0171017e4ef816d13b900b64ef802d13aa0bf415f404193be0cd413a402d8e0200ec6cf8bf702d22e1407a8385004e272c6f889db13ba05ec23389df190a) (ReplayFast.packedGroup 6 0x7da008c179007a06840c38023020d001e08089d311de277405d832f13a20044542800711c60d3a003c10f1ac2343c4e881c5190a00a46048b8502ae00fc2e4832102020b54691853900b22fdc2958123009603046cf89cb08fe37cc62d8b6f019a0b94236805d09ba006428480c903ea0f4c6218077000e011a02ec3cf01d20aaa02cc10113a6043c05980bb13b6272c64289d10052302423f89dd021e358462d8b6f0276033401980191bbe00e61a38345030e03ea019cc5b1a1e310c0014019821e358468789d1038a32140148c09170a055c01f85c90642040416a8d230a722dbc09d8123009603046cf83b5139611fc62d84dd0a120114621800e8023043c6b08d0f13a20714642802918122e140ab803f0b920c8408082d51a4614e40088bf70a56048c02589cb08fe37cc62d80bb065e274c0608d9f017e2dbc06682e5006603246218007003200e41ef8509095e039a019c0c11b3e0ed4621805c8023272c4e980bb065e27446918d0f190a00a46048b8502ae00fc2e48539038a0c8423f810105aa37cc0878d6118b603046cf80bf16de04ec06682e5024611b402580110202274c05d832f13a2276c06080bf1396016447789dd090613e41a383450706061c10c81e504fe0b6409481f1029a069407b81910066065c26380e5077d00460088c430005030616989dc80cb30244ee89d9188637844e98d8b1b1a229c45680c1029637c40b780650506086207cc8ef13a217942c7881d05c501461e9805101f102ce333899913a21e8c2d181170972126c38f404781660722022cdf313b6348c4e98d0f0a9a0f6403b81c900e6022c02380a48067274c4e5805911de276c27889d10f461a5c08183f50252057c0a98371026610141098033008a034c45a84c7040e15bc0d1410f866a02ea080c0bb066a275207fc9dd053e0b641fa40fb80d60862050c4af0141004626e850903ea004406480608143026c0504009936a0022073c1f50a9e028605080e681f31534073c07701cd03de4eb88ef109609a2078c9d50156019c16a805c8177277405d40e7811601cc0e440b387be12bc05940c19b16119422680c081b7026c05b8077039201cc04580a51c0610bc23140d785b20b446878219044a01540a7849f031a167c3728292818f082411240198a5601342368018814f274c1bf89d10476212c08d80a700620414187812505a2061a060cc5b031235dc6918d611a1e00fc21485c9003e006c04283b507a601dc0e48073011615342848071088214cc6c683a9058902c60558d771ac2018c2e483210a72048404283b507a601dc0e480730116153428480710882035c0b140af93a227641bf8529047626644bf86970f46199c054881f0ace160411186b50d5e09dc10a86d70fde1dfc05740a981ce2742053c9d113a60dfc11d811b01cd02464e88029181204ec0628d771a4635840e28d0f190a316c01f80cd0b92006c1728321010a01c41da80c080ff343c691846d170a274c6b0807f01620054048409f814e036a033cd0f1a4611b46bb89d31be6276c6b0818f0b92007c16e808500e20ed4284854d07b201dc0e48073011602947018e0508d2118c22a809e80bb348c4e98df313b6358468780390a1215341ec8077039201cc04580a5066e118c05882bb095e01740964019879e024c00c8066800f348c4e98d0f13a200a46048c85018e001a01cc46d1ac200e426e83cf012600642e240a7909627442f981bf01f6130434f810a80cf004c2e2405993a21e8c34b88ef014e02a440f881d0935004622085090a9a019c1ec8d7f00ee0f3c02c801105ce01cc240808a80e311b46bb807081a3274412e40bb85a20b641fb407593a6046c1fd823080cf019c2a68e03019e01d2043c3b1067d020e4ee82d280e302ec03880d080fb35dc220807d08ca0ea46bf846f010d01e612d89d280732754041807904de004c6b084dd00720f3a04fc4bd013d039e196810481c724b40a484a881ab0f3c009808c808f011c07340d19aee35844ea844100fa04040fc40bb9ac2038c2368d6113aa110403e80bb04dd032e0628c090966032a063cc09018e0462066cb8502ae302409d80cb823a12142d540c7981214ac0078201034d030e11d81108167153c0614093879e03c406340039a4609cc2368002811f005c4e988ef001a20144e48093011e165c2a54017802e277a048c44b093e15fc087400380ba0f3c00c80130005006e2e4801a811b01741e780f70a8d01fe6b0805d1afe01ea030cd7f011a14240fa84af0142153c03a404180e6026c0454017939a010400b89d0808327344e480d10f5e01fc00684f513a2179406a89d90082275447185a302ea072c03080bd13aa1a5c27a89cd0aa20d24102812701e60ce424d80b301f2033408f89b3136a1dfc3318185052e25dc065809081ab03544ee81f103e6086206ac0d100fe13d44e881e101fd006e16e80d5003503fe4e689c90f5e275408b88e30b4603fa093c4eb035e116207ec9d305ae0c6418940d181a227544ee84f5066a0dd40f881f30431030628480c081a3272403f88e309ea27340688347068a0cd414389dd030e27242d1817905b20a041fa820481a313d44ee837503e207cc10c40c981923782005c00b017302e41c440ab81560e2203fc07f13ad027e24f810e812f03f404f407b9ac201ea004c8f10011))) (q (q (ReplayFast.packedGroup 6 0x30245c280ab02ae272c23f8bf705b6348c0e28d0f190a276c00282eb04322dbc69c8063077a310c2e480690a7214cc090846d00960f3c26e850903ea01ac4ec8ddf01e100164e885e50009001e4ee8353067a0cec07a400591c60d3a001c0bb065e27440148037000e00144ec8003068e0d144ee818713a623dc2b487bf12fe120c05e850b0552051c1b787fb029e141c11986d3063206b4286835e800732144e8802918122e140ab803f0b92277400289d91bc2043c6b08c5b020202ec1978d0f0106367c0018347068a29840c380bd02f2142c102805509d6310c214801b0012277400289d913a200a4003810101760d1c1a282d9017a08940a78a61040a043c19789d30d2e0d740088b6f0b46137c47189b3136a0ce407980b502561dfc0c6401193a200a434b80050176020c6cf810f190a2e140ab80031aee001c080834713a6016c008806480132fdc0188291081611f47018b6f0081000e4e589dd000a27644e9800712fe00dc08080bb065e23bc4028003001213e41a3834506f6061c05e81790a1609fc27584d10062051c244835509aa0bac179824d009203b4084826d00a500260028de1017627640418d9f021e358468789d1038a32140148c09170a055c01f85c90642040416a8d230a72000c5fb852b0246012c1da800713a623bc4e5847f13ba0cbc0048a850026238c1a740138176020c6cf8c8513a200a46878c09170a055c01f85c90a7214ac09184410a120714190804b076a272c23f89dd006e316c1978b6f01960b94236805d1afe12bc04d80db016e05e403b827f007a05fc0e48491030e028c039806d0042022c07584268013020c6cf8c851a4630240ab803f0b9214e4295812305aa1104284811b13ba274c4bf8c5b13a203e45b780cb05ca11b402e8d7f095e026c06d80b702f201dc13f803d015a072407b8191030e01cc0cb802101161144127400393a6001c40289d10052002408082d511de02ec00289d90106367c68781c5190a30245c28157007e172419089cb08fe27746f0897f021e358462d8d230d2e0e041a38345030e310c05e817904fe10a407b80df06aa006c47088dd16de0124025813b001e04241da800302de1374009818501b6035c29d4011800a378405d89d90106367c0878d611a1e27440e28c85005230245c28157007e1724190812f076a001c6918539139611fc62d89d30276032c11f812308da11042848011018208e40198d9f1afe004c05040119be2153405b8077039201cc04580a51c06381401d8462800b274401489d30202001c00887bf0ad202ec01289dd068e0d140c3832f02f200c400280bd082e13aa002c9d1021e358468781c5190a00a46048101133202ec19789dd000e08ec4e9837f002200741a38345030e05e43df8569004a00c4148847d16de031401f85c9064235dc5fb819d1a4614e409180850682367c47b8ddf076a0a444ee818704e2343c16c82a904320bac1fa8d3900fa142404e8077039201cc045854d1be20014071402593a214a41bf823b0d2e02a410a881f0d5e160200ec11b021500464ee80bb13a200a41a38345030e274c00381010a520dfc11d897f065e05e4008850b017a0dbc13f814f09d6105c00e86970152159c2c086af0dad00464ee80bb13a200a45c28039068e0d140c38179004a37c41a08d9f139611fc003827102022664087832f1a46274c0e28d0f181232146ef8011136626d40578bf7006202c4148804e802300946f880bb13a200e41a08d9f000e04044e98271021e0cbc05f8b6f002100964ee80bb13a200a45c2815700720d1c1a281870682367c53089d300b63214604803f0b92272c00381010a520dfc1388999090600dc0878d6118b60cbc6878005003205e46ef82d9043210dc1fa814d096e083c6218429003600940578bf700620a440278040804b10d44e881ef02d6075c3508697080e009424d80310b360d2c148802f067d01066b08d0f13a207141908d77010a0ed44e5847f170a348c0148c09190a04ec02680710a12027403b81c900fe010201cc101000e274c1bf89d10476046c082859b030626644ee8483021e02ec19780a70522220c19f40138a120d046cf40078176276c00980bb000e043c62d810113a200a4642803913ba120c4e988f7065e276c1a38345030e0bd42b483411b3e302400c8ddf04fe097402f8439081e26cc4da8b6f01b2174462180c5017210a42998066807304044cc89dd01760d1c1a2818713a6043c197817900722dbc2d188e301660a0201cc0bb13b6001c00c8ddf0682367c08789d1190a00a46048b8502ae316c62184290156040409d82e500cd004e00c89d88023272c23f8090800f276c00389d9003202ea003c10f0202274c4e8800703be03040088449022e207c01c40118176276c00880191bbd00465b789d1005230244ed80070202077c4e9809f00222fdc0ce80c50182367c4da89b305aa043c6b08c5b190a004c1728c430851004e68789d1038a32140148c0916de031401f85c90642348c29c812300960ed462d89d308da01141e78d3b00261744621808c808b37cc64284dd0a12153402280cf00ee0724039808b066e310c2dc403989360752011c09301aa098c2dc401980722772008c9d10be6274c477803701760cbc4ee87a304be1c242a584910022274c2a585690f7e034c16680790d5e) (ReplayFast.packedGroup 5 0x201413f83fb00ea041411b81ab1a1e0b0c14887eb006a358c0ad8c4316da302400580c5007e00242e4804318b610a400d804b03c600045c28017001a046c11d84d313a625fc4e480ff1be20d5c00a82b10b3a12cc00780050a8e0454003801d1bbd001e00682710012001c00c801117ed008e00e89d880431af4364806e803f00244e9800d12fe005c477880506aa09fa009c9d10012274c006897f002e23bc402801304fe0d5200ec335087500661ef8c4300590056006897f002e241c200827a8027272413e4011866a13d4013400993ba0b2a003c1d900a1001662d8d2308520b9423680228007277c05d89dd068e0d140c380030906099a001c0bb00060d044eb400393a200a400181010176002407e89db000a276400c400593a200a400183e517ee30244ee80bb065e04044e9800911ee03f44ed800516de067405c80c501a226d44d980c11b3e15a42f98c851332001c00880bb02022744014800307ca002407e89db13a623dc16b85690be60c4419789dd000e26643dd8347068a061c0bc827f006208b421c840f052219bc06c809910fa021a008c347068a298410c818704fe0d3c0bc840f11ba310c018843902e60a4406c8011012e019c6ef8417082200ac27540118a02044c070400993ba2744014800307ca120c01b8bf70f760b6c08080bb065e274c0048341066a0d1c1a28d9f030e05e406980310522004433d80130006274401480110cf60f9408089dd01760cbc2418009068e0d140c3817900620a4406983351ac20d046cf8d7718122e1405589cb08fe00dc5fb87bb0e020b6c69189d3038a343c642899904e214a4061847d0306143c2cd8b6f01120cfc21f828100c602040cb85c9064214e4090808504fe0bac69c8c4300ae01a4137811f0a661fec45380ef08da08dc1e78241115e070403084351be1004e4ec8de10a16051c62182eb035a34e4040801316de14840f840139ac227440148b8502ae3024055818f190a007c6bb8d231a1e172429c840d010a0ed4034853308da01c41e785091afe036c257807b002a07e2008c0bb13b6004405d89db0026377c00c40138176002419a8d6113a20714691802900060f9408089dd065e0d1c1a2818702f200c41758d39077a35dc6878c8518122e1405581571886063c2e48539081a021416d8bf70522266423e8b6f00d214cc03883411b3e14240fa89cb08fe03c2008c9d9003100264ee89d10052000c08089d3017604344778381068e0d140c3817901a60024061880513b209fc16c835500920fd4063810880132744014800307ca04044ee80bb065e0d1c1a2818702f200c419a8d610682367c16a89d311de)) (q (ReplayFast.packedGroup 2 0x2742000c9df0046004c4e489d10012274c00b800d047600142718177012a000407f40058012274c00f89c913a21e94006897f0476023c00b811b09a627744028005024a037438583f900420d840f081f10431001600489d30026007c2b489c913a21e94006897f0476023c00b811b09a632144ee848311de) (ReplayFast.packedGroup 1 0x273400189dd03ba272400085e513a100064e4801700022754471800913a6212c47789dd069d00064e480010bca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001000000080000000000004000004008028000490200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001000000080000000000004000004008028000490200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000001000000080000000000004000004008028000490200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 55, 58, 75, 77, 87, 98, 122, 175, 204, 234, 242] 0x4040000001000000080000000000004000004008028000490200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j5.mp hpred)
