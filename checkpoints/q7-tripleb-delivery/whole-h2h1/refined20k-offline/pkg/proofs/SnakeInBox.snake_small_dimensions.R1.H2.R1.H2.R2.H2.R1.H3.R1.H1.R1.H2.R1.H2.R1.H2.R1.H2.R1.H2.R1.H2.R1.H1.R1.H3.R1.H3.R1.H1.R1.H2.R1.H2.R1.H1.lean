import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd219c32849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xea1541a815)) (.fork (leaf 0x1662ac51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xcbd9031e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x102139) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1288a0)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b435865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19a2744680d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12589a)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x1b627c4d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12c828)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10e1d9)) (.fork (leaf 0x1d21a432849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x720d419825) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x123816)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11a804)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6785f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17a2d44e895)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdfdb836e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e43a869) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc4581300)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xfadee25c)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23646b899)) (.fork (leaf 0x1d21e434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1422741081d)) (.fork (leaf 0x16a29451825) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122814)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1de3ac738e3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc8250)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba15429845) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc0d7a2f2)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x73066)) (.fork (leaf 0x13a26c4681d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d8aa)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3ac738af)) (.fork (leaf 0x15a2744688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x124818)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d439865) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb7d68236)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22e44c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xeedd63aa)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d639c728e3)) (.fork (leaf 0x10416f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc558a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16625449883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x102a03) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x760d419813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043c861) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcdd94242)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc6250)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21b43282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xd219c32863)) (.fork (leaf 0x1d22e454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x103153) (leaf 0xdc5b124a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11d88a)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x6704e)) (.fork (leaf 0x17a2844e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf4de2258)) (leaf 0x1151d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec3686b) (leaf 0x107607262))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd55a3246)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb5d64234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xed5d3254)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba372)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239464869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc658523e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e899) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfbdf03de)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1b235464859)) (.fork (leaf 0xe21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239471865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe95cb252)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e638c59873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdedb624c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23a473869)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf8dea25a)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd8daa248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d432835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb9d6c236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x85)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf0dda256)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac568ab)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe3dc037e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d85d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc9d8c240)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844e821) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfedf63ea)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043f879) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x121892)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x108139) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac3282d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb024a)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x5b036)) (.fork (leaf 0x1422744d895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc3686b) (leaf 0x106605262))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd45a1246)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea394628a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb4d62234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12a8a4)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b9370)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11f80e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd0d9a244)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x129822)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc35867) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12681c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1dc33837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2744681d) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf7de825a)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61bc3582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee1cc1b833)) (.fork (leaf 0x10d1a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd7da8248)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ea1d439835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb8d6a236)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12b8a6)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce394718c3)) (.fork (leaf 0x108a0f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de39c578a7)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16626c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac718ab)) (.fork (leaf 0x104a07) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x120810)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfe5f525e)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x20220438841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xced96242)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x6b056)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf5de4258)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61b43582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc53827) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4346)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x139842))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb6d66234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x10ea1b)) (.fork (leaf 0x1722844c889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2023846f8d1)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xf61cc3583b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc758723e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xfcdf225c)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b23544c859)) (.fork (leaf 0xf21a432849) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd259d338)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xea5cd252)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdf5b736c)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x10a177) (leaf 0x12be50278))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12e82c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1d432855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbbd702de)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf1ddc256)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61d439853) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c1380)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcad8e240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xff5f73ec)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x107147) (leaf 0x121812)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61dc39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0x104139) (leaf 0x1ba354668c5)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x14585a))) (.fork (.fork (leaf 0x109159) (leaf 0xe5dc4250)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2b44680d) (leaf 0x142854))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdb5af24a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1942a835) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x5702e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12c8a8)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720d419815) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x123896)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb4561234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12a824)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe05b924c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e42c839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12620c09803)) (.fork (leaf 0x13e26c4781f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122894)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1378be))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3cc738e3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe7dc838e)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdd5b3364)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc157b2f4)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x79072)) (.fork (leaf 0x17a2744d81d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf75e725a)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2744688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214427849) (leaf 0x124898)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc2a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb8569236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12b826)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e639c728e3)) (.fork (leaf 0x10716f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13625c49883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe35bf24e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de3b47586b)) (.fork (leaf 0x10317b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc8589310)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12f8ae)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043c841) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xce595242)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d639c71863)) (.fork (leaf 0xf61cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d239c728e3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2744a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b43282d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xea1cc32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x108153) (leaf 0xdc5b1360)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbf57723a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x6a054)) (.fork (leaf 0x1422744d81d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf55e3258)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61b43584b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd5da4246)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb6565234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeddd4254)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x116a2b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13583a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12789e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc6d8623e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e891) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfc5f13e0)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21c434865) (leaf 0x131832))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2b452825) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb255d2b8)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe9dcc252)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1de1bc35867) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdf5b724c)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf95eb25a)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d42a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba56d236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7)) (.fork (leaf 0x1b62744d893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf15db256)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3ac578ab)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c124e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xca58d240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f725e)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433849) (leaf 0x1308b0))) (.fork (.fork (leaf 0x760d419823) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043e879) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcd593242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10a139) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x20238440861)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1161ef)) (.fork (leaf 0x10f18d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xdbdb035e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11d80a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x5d03a)) (.fork (leaf 0x1422744d88d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf45e1258)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61b435863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea39462865)) (.fork (leaf 0xf21d439865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb5563234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422644a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16228448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe0dba24c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfbdf025c)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd159b244)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1298a2)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12689c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf85e925a)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61cc1d833)) (.fork (leaf 0x15229c52889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15a2744888d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd85a9248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239c71867)) (.fork (leaf 0xf21d432855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb956b236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5)) (.fork (leaf 0x13e2744d88b) (leaf 0x149862))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xf05d9256)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce39471863)) (.fork (leaf 0x1021c437831) (leaf 0x114621440))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622bc568ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x10817b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x120890)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227448821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf625e)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcf597242)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ea3cc728e3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe75c738c)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4748d1)) (.fork (leaf 0x15e27c4788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc05792f0)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x72064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d82a)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc35863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd65a5348)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc32835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11b806)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x110a1f)) (.fork (leaf 0x1b22844c889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee5d53a8)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x202384688a1)) (.fork (leaf 0x10116f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13625449883) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe24e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1161e9)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc758730c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1d21e434865) (leaf 0x105603262))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xd2d9e33a)) (leaf 0x37c3f8600bf1742b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb355f2bc)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xeadce252)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdfdb824c)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e43b839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12e8ac)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 9 7 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133836))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xde19c27847)) (.fork (leaf 0x1622a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x15a2744680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12581a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1d432835) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbc5712e0)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x4e01c)) (.fork (leaf 0x1b62744d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf25dd256)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639471863)) (.fork (leaf 0x1e61ec3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x128820)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xcb58f240)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1c629c51883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xffdf825e)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x882127c9c308ba0732124cde7080a37a2085ce31098a38ca057ce410216390a056c0ad015e198a123c1c712b5091636186c101d1090e2dd85da84832214484423f938e085c10e423d8ca2242a0eec1dd138508ee4e286df15021b5a11cc9c70e1a08be105829682bb05744e84229938e1c340f440d18cca29dc33140a7814e071407680d10f0108964c6899313bd088e1e98a3d07a9087e4e98205043d088606880ec837706ec4e5421f895e128210ec295138d086e36185bb0aed086642a882c8423246c32889391205080e4e48203147e0caa101c32f139104fe09f861b139d023e04789c50b3a27320fec9c705960a7a0fdc29f138d07e624e89d283eb1ccc3c141f38a7a246c332403f939e0f3c1eb803f080203aa0f8c1010d7a182c30341ed92f625720f4c1ff053d074614f8a370531073e3fd8a890ff107360eb89c2839725cc49289b08393258c4e941c7911a223c07441c58f621eac07641c3909a215c4ef41c1900607020ddc1bb0fbe070640380ec837f17844df41bd93861a3c53a86888377272c3ed80d10fbd06e61a2834301cd06de7318e7282b7056c65c41b582b632da0d9c15b196906c60ad8cb2835f056c6584117822e2f320d5c117179506a608b8bc88347045c5e341a1822e2f12092c125177d067e0928bbc833b04945dd419b824a2ee20ccc125176d049e0938ba0832f049c5cf4185824e2e720bdc127173505e60938b9882eb04f459d4173827a2ce20b8c13d166d05be09e8b3482db01f458c412982522c220b5c129160d04ae0958afa828304ac57c411f95d6050408f8adc82d3050456c416793721d120b2c8551045058e4e1868f14be1a320b0c6210d19057e6658ccd02bb1d644e6415b995a0004657415983a6270a0abc9c505960b444e1862b0dad0556498892f1386014c4e441459122224c07441438cd62964334413596222c4c043c58b010e272a093cb9502022e5a092cbb3176a0486090862d0c5e27140ac89d08243270c0aa8157138a18c44e8411d974628645d2411b979e2f4408cc1910ca6270a08bcbc1020a2f0a071c0bf138d01fe0718b6a8017002c5bd8b6b01de002c091813d16f601fc5958b3b169a002c5be8b6316a903be59f8a0f168101fe5b58b21140a2c8a005c14300fe04f459e8123165e04d458f8129161e03bc08c811b023a048408b800b1ce239bc54f400b80162ab208bc117157504860928ac4823b0484569411b823a2b8a08cc11915e503be0938b0080ff04f4091807d025204ac5a88b53167e2d0459d8b2b165a2c8458d8b0915f603bc08f811b15b62b7456b8acb00fe2b22077caeb01de2b920a1cb6716a905060a08ac701e22b220a0c11b159504f659881031665048e03e8135163901f609e81410246047c08d8aed15de2b9c56d8add15ae2b2c03e8ac8828304ac57e413d82522c2a09ac1350256049c57f413582522c32095caf500062bda094cb0301e62c12093c11902462bc208cc11d02322b8208ec121023a2b42090c12502422b0a092c125024e39bc7368a9c824f002c5554125822e2ae2091c119023e2b7a08cc11d02322b3a08ec121023a2b02090c121024639b47358a9a8247002c5544121822e2ada08fc11902362b3208cc11d02322afa08ec11d023e39ac7348a98823f002c553411d822e2ad208dc119157a046c08e8e671cca2a5208ec00b1545046e08b8ab08233046408d8e691cce2a5a08dc00b15490466559811793762aba005c9b7154100260048a57001504560048a550015042e0048a53001504260048a510015041e0048a470015001e0048a3b0015001600289ef000d041600289ed000d040e00289eb000d000e00289e9000d000600089e70005040600089e5000503ce00089e3000503c600089e1000503b64de89b913b503ae4dd89b713b103a64dc89bd13ad039e4db89bb13a903964d5800a81bf253c00540dd929a002a06dc94b00150366437800a81af1dc400340d58ede001a069c76d000d03463b58006819f1da400340cd8ece001a065c763000d03263b08006818f1cac00140c58e52000a061c649000d030632380068173191400340b78c86001a05ac641000d02ce31f8006816318f400340af8c72001a056c637000d02ae3028002815316c400340a78b5e001a052c5ad000d028e2d58006814316a4003409f8b4e001a04ec5a5000d026e2d180068133168400340978b3e001a04ac56b000d024e2b480068123159c00340858aca001a041c561000d02062af800680ff14a4001407d8a4e000a03cc0070a4a001203bc0070a46001203ac0070a420012037c0070a3e0012036c0070a3a0012035c0070a360012034c0030a320002033c0030a2a0002032c0030a220002031c31500090186186800480bf0c2c002405d8612001202dc30700090166182800480a30ba4000404d85ca0002022c2e30001010e16f800080830b6c004403f82da001201ec163000900ee09480008073029c0024037814a001201ac0a1000900ce04f800480630274002402f81360012016c099000900ae04b8004805301b4000402780d60012012c0690009008e03380048043017c002401f80ba001200ec05b0009006e0028025000d00660028023000d005e0028021000d0056002801f000d004e002801d000d0046002801b000d003e000801500050036000800d0005) (q (ReplayFast.packedGroup 6 0x68c0d4815f19a906a615f8ce28347339c677419d833a068c0af8cd283470afc670419d99ce33b20cdc19b033a057c668419d857e337a0cdcce719d5056e0ad819b05a232720cdc007195505ee0da817b05a2326a0bdc007195105be0d9816f05a232620b7c007194d05ae0d8816b05a2325a0b5c007194905a60b481a901de2eac0ce416982362f5a0a0c1410346066c0bd8ba88283046c5ea413582de075c09a816b028205a416f414d871e272443389cc825b04040c5814d02590e56154813b046d0ac6080839d026204b209bc9cf080604da14cc2b113a5051e4e2814705310e4e0808189029e04b210dc0f30435055e1638156837f26fc2ee8a63037d0e464128a6b10590a6e4e3827d144e0a6a031c9cf00c2018c1e9438d93a6128c51b849c84e309c407e42238446273a0f8c88f03e10e2e34489c287131a3c4e143878942274a1c2c49913a50e0e25189d287030fbc4e8437d8dba27121bcc6d913890dde36d89c486eb1b5c4e243738d16270a1b8c68d13850dbe000872e86db23144e8436b919a27421b4c8c713a10d9e46189d086cb232c4e843638bb626fa1b0c5d9137d0d7e2ee89be86bb040c2d9435b8ffa27321acc7dd13950bae00082ea86ab0f3c4e74353820204b21a8c36d13950d36082864a80e303cc03841d983b2270a1a5c3d7139d0d261e689ce868f0f4c4e7433187a2273a197c3d5139d0cb61fc89d086570fdc4e8432987ea27420eac1d513850c9e080860684af095c4e2425984b22712192c32913910c8e45689ce864322bc4e7431f9162273a18cc11513610c5e19889c8862b0c9c4e443138ff22732188c7f513990c3e4ad89d2861b25944e9430b92c2274a184c95d13a50bbe24d89d2853b0a6c4e341cf853a271a0c2c1cf139905c607985768257194448d866881df06144df80ef17122d545bf8b81171617b45b58b6f16b604ac59f80e3168103be177817116d62d545ad80ef02550a366b7828d1ae10c1e18d831d01cd0c166028699180d0c0e1d280e682c3270c34881608603009407542f9926223fa16fc2df15d105c60b88b728217042c71b42f5821638d2177c17116e904d609a8b1483af075c59242ed9c22384c174846513a10ba670889331c250b9e62a86e918ad0b966b788091ae10b8e62a86ef18ad0b8641f882483ef1a8c0fb80ed000a03aa168cc93024e324214acc6318ca315462b8c49147231020edcd1d0f66347a0b9c6d5138905b60ed89c2827b195432b80e8824f0b444e34125938618ac14a4123830609f208ec37b1012272a08bc32d139103c61f989d081c303c4297407f8cb61964074407d9a3a0d0468f400b823a0b8408b812502522ec4093817302da002c03e8123027a2e445bf8b93167e2d5403f8b4117022c4c2e289be80ff2c64596807f167e2dfc0708b2080ff2cec5948b39169e2d8c03f8b7682db05b45a48b5516bd05ce5aa817316c62de40058b9285c3046c5ed411d97de2fb41708bdd02390b860948bad033e06ac0cbc11b17b104a60cb82e102e22de4094817316c90b865c7817116e62dac5c68b8114262dfa0b8c12916be2d52095c11f168904a608f816d1695047e0b882e105c604a409582df023d0b8e09a8b1685c3075c59342df95ca01545734007993e001c65042bf99b2001466d428f9b420a3c6cf42b39c0e2474704410b821638cc1598e308217273c0858e33057e38c2085c10b13a505d672981151ca9002672d80091cb905ce0b68b4f02ea075c0918b2a82db05cc16f813502d90b7e0eb8b28826b04d44df411b8236271a0afc9cd05be3334665815f05fe274216fc9c919961d5c66642dd939e0e5c01f40479386078c02381cc83af2c840478b2283a72dfc5c085f70bea03b201ec9c303a600f40eb42db820603aa16cc83f0a7a1e0a16bcde7083637a216ac91312090b364ad89d2859300ac01782328587240453d8908857f12c415ec2b3139d0aee24f89d28573012410142b793a6265c442895a856b21ec43e80e8823304644e342b392f212d44e942b192ea21cc4b240578bbe26fa02ac05700aa270a157c401080603aa155c7b90f8603b2153c7db13950a8625683a109490a7e45589ce8533097c12c426184c203aa14bcde711aa37a209bc13704450a5634289c283a3271c165817703a1015e02b85571391096e4e189c904b61174127832703a6016c01e80ea852716e441742918b762092085ce311c66042c4be89ca851f216c4e6428d902a203c0764289943a076211dc9bf014208ec04b80990bb10a1e3fb89cc850b222444380e885070cac4e442819816308213fcc5504ca315a053c7e31395028e4df80a3014e1762052c579043502864df80a50142176213ec297138d09e620f89dc83bb270c0ee8a1f039909d64e88997038e231a084ce1b02123872139cde71bd2238447180ec84e3280c07c426f9a7e3552136cdab020e36b210fce3d043d09ae16580f884d3291425042678742126a12dc9c908ba0caa057c0af1c8d087e0578e4483e3193431381f081ab0e6410f40d381a6035c3c040cb938e0a64518821c81930324065878081730bd43a189ce8167199c05986648147028c06a40b5817202d433140d581aa03b212ac0c1016e198a110c61501d9035611080d50f01087e4e984d1043d094e4e181dd039a093c2348a1f13a2246c12042218146) (ReplayFast.packedGroup 6 0x6ca0dac47d1b2206d225ac42f1b7912c62178dbe81731d0405c89ca894705441a9418983120634073425993a2054c12c44a183260654073449f84fe318a24ec66d14de199a153c839054d126e62a827b18ad12665c085ed16fd12563828664834304d41768199050206841828bf2891b20e42de8824891721544174485906a2092189c3131399120e688847f99e633ea23dcd2919e60eba23cc0af078e087c23d447586ea29f40b94453923610d21e6c45d08d2244c484400b85da0f342298bf103ca11e4005445382d2002a0f2c1e517b910be6db83b71b710bb65d1813f17490ba617689c905d22744709842f08e90ffe1ff8453139511f66ca8d93109626fa23dce51001111e609480ee88ef115c21f4321831e064448040cd819a0d9206bc9cf01da0c8439d80d70f150a9e2c482a6814f298c05344759272270a239c91b047911c64e3818f08df0b2c06542f19246186406840df93a2249c06f836a85d714f448d813d0165024e1788092819f1e14067878281270bf41754085812602141b040cd819a0d9a0b1c9c30d22187c0b1446d866e03aa220c4d109490b164e382c5088111ae34880ec88cf37c46f982491baa376a230cddb1bd907ae60281eb180d05d662a86f318ad047e5aa811e826b05d42a1813488bf33ec688441b980a1aac603432b9bce23ac6f441e5980a079460340f193a203c451f832a882314ec208841a8627201c2c88312886710cc334408193860494315808088b730ac6194459827608c2167cc550dea315a160c4671385085616082cf06e1084e109821501cd1156103820901cd114e65d80b9197910de4cb84d713a1109621b89cc87ff32ec3a08cbc86e30ffc212408181020dc2226c6e10899114619380e8889f0b2c07a444d8dce277a225cd671af5025604a80830711111e6bd8d8a8887271c1658441831e087221bc43703820c4a11fc2c7047d10de4e68a670b26106221ac13d120110ce53686668863377c6f8411d823a03aa217ce1108ce384a213c3c5051e02bc1e38197043e06aa212c3fd13b9107e37280ec86bb1b941ae441d8c9a193c074441b8a76246c3c28a830f0d10664e681c101da1d2c1ad4057937e14e43c280dd0126298402b429f853e02dc18f4417938e0874512829c882714ec3c28411812a199a207c0c301620df2206c9130e7e1e0c042878a8817274c105840989660bba203c53d12461e0a15ec4c705790376049808506bd036e06d80dd120510164878908877f14cc070417f82fe039a1dbc89513a60edc44589d08643273c18f83210e76185c07643a38e6a0dba181c8d111a603b2043c087137d0a264e182890399078e1d1830283c307840f180ea8397220444180e8822b20f408a870703950ef66e38dd8836336ec6cb81b0877735cc6c243b99a9235921d9cd491abd0ec66918d36875f33dc68642bf99ee344a0d7c1af057d0e9e62d8c70836f06dc622439f985e31121cdcc2f189506860d08c208237046c5fe438f97c62ff2168c11b17ed0ace5f18bf68337066c1df8d74833705ac1de8d6082d705ac1dd8d4a82d7057c1dc8d3882bf001c1d98d24800f001c1688d0e800f057c0b5819b000e330a0afc15f19f105ae159816b07623222159c1f7075e31ca0fbc1ef074e31720f7c1b7073e311a0dbc1b7073630c20dbc1a1071e308a0d0c199034230320ccc11b03322fe208dc10b02362f92079c69f03de07da052c0f30b1a02920bcc86b0f9105064d787c6823f047c5b7814105662e1a085c11f02f206dc5b841098212042a1e4c10907910f161e283c887f7378c6fb43f99bca37d21fbcde31be90fd66e08dd287e737046e843f19b1e06d21f7cd6d1b010fb66b58d8087d735b46bf43e99ad635fa1f3cd3f1aad0f7e68c8d2e87bb346c69743db9a3634c21ecc1a91a05056e63e815a87af31fc0ad43d598a6319a1e9cc5118cd0f466298c68879f30a461d400b801630621e6c00b182d047e1e6811f168d0f365a18b5c8013392c00441ab9c9200220cfce4b1c9d065e7248e4e81df03bc600416981de2ffa005c0ef0016300a094c16917cd03be1e681970356067c0778129175d0f360b48bea879705a45f440099c9a0022057ce3f015d042e717810a879338b408542f59c560bd21e3ce2905e904267028108878b380c08442df9c020b7a147cdff05bd075e6fd81d6836b36740da41b39b3606ca136cd9904da0a3c6d2426d84da36c21dfcd5d077b351c1ddcd35077334841d9cd0b05a3057c67a41a9999206a20d1ccc703450676662819c857f33040cd415f800e0b4415f8cbf02be333a15fc2bf19b90b466738ce882b7323c0ad417b991a05ea0b7cc8b02dd06be643816a800f0ec40d78007190a0b4464a4007800e328a1d8cc6f075f31641d3cc43073f30b41cdcc1f071f30240d0cbf50333046c5f04179970a050208dc2b3023606840cc8ba7170605e208dc11b17a50ace5b681b796862d6209acad7026905d656a8134801306dc00481751cb100260048e60836f06dc15981751cad0ace0048e5e8213042470c82b31c1d04260848e2285bf0b7c70b82b31c190b7e0848e2083af075c70a82b31c15075e0848e1e836b06d41478da8836b09b46da41b383660a3c6d341b384da36ca0d8c1b1051e368a0d8c26d1b5d06a60d481b102be335a0d8c2bf19c906a66738cf08347))) (q (ReplayFast.packedGroup 6 0x16f4070436f86de03a2096c1330259042e27a810b137d13d659f80e3168112662328d14870712b41d08267146a0e0a085c10b023e12645b544f187860f52260c9c70552271c1058122877f154c1df403f939e03ac179803e877f16f41df449782de317c63a42b189c237220f4c9c7055207a2128c251061d098613089ca82a30544158416f896205ba0d7c4b1035d05ee258817a87af12c41eb415b8962056a003c4b1000d057e258815e8903273c261813b069229241aa430d93361aec187425194fe0c3202ac83f05220154412424d84a209340ac4455937e211429e836283db07b44e9444f80a6113a03dc13b0552115403d823088b721f427a432f939e04e4201832e852b318c14a82e708b511464e1854d09e1106660286b3180d0e466f68def052e37141de438b9a3a347c03e846c86b725ac4b881c2862f19b452e866a86270c4c20c42638a9a1a541c541bb8376272a12ec6930d2e070a12bc00501d906164e681c106b6164c0c241bb898206ea032c06500ce1934306862508a100de01b825683e7098c12e89dc822f20d41c8405193920c5c4fb8116808b014402289c50902125c24883431396010c00089bf090a038c41a848d0522271c11f814501d204f4163829d082e0f0c0f98453027e1834287c42d06a91226487892b12150e2635e86bf01d101161a189cb008a12121c0cd1d0556347a0aac9c908c6014c18a4045808a16f44df4045800227344cd80450686272c1228967028a086c4df40558b7a0512022c489139a0d0c4e58045009a0144000895312d625c4287883512360864416890b13920534160831500aa014c0aa89c3070224ac09081c30e261a4c1c4450f939a04f410d89be8a1b0b1c20b44b199060f0c64040ef896203bc2248bfa81df03bc6094449980a301c5f98a2d17e10b0622482c1139224bc4e8445183961142048c09101d910264e981b90811142e4848a7911fd08fe11f89c6847b24e411e45098d221854335415d82ba2732283c9d10c5624c41b344f782aa05621adc9cd038203b43a6835a89af1cd4203412593861c5c09244b5813e13da21acded05bd0fd662a827718ad0f564e3827d141a073a1e8c91508690d7e1ea83d118aa315c6268c41147230fa0a5c21d0295027e1af809f06c50fce4e9830915020c321c9c133072506d60da83f4833b06d41f9416f82de06720b4c169182512c60778c1487eb12c41fa426d8962373a0d4c26d1ae636220d1c1a307fe06a4682446983463402232c1a319fd09b613684b4836736340d94449858227444988469138510de4e689a909ae2712160c4651392250c16043c38e1a26fa12dc02704b50f0615a8448846f0f041e1823684b3266c4e28997086e09620b3c0b902cd0e3e1e5838e843715fc2cc821a8a0b20e42dc882881f7022c07d447588ea2712281c997061903f607e8a0d01ed131616584c48a03246c06744ff8e7e244c3c144fd8e7e26243f244fb9b1606ca224c0e900fe189435b84f487fb273c22483fd069513e648d853d0f0513de06780ec89eb183c19344f393a223443a6836889e31a541b94319930e0c6225dc331069604fc48e86648883085c22043ab8d7612ea1d4c3a90756039a277c0bb017a039a275c73f080d139e15a82c287e30fc41f9437f86fe273417289ca846b03ec4fb80fe805f00ac017823489c735dc270c4b51b0e09b2135c05304d5137e0198037046911ae34a846a86ff35bc1bf8d7089bb2e040878b7e88df00cc23744479ace111c0d944db83b6272219fcd1d1486347a19dc33b067e27721ddc3bb0361131602980f688df00dc11941899386063c26240bf938e062405f846e89b317d44df437786ee29cc1bc414b896e26fa078c9d10806052c07841718b7615f435c817089ab05f40c080e689a714f43868664846f0abc01ac231006a08da267c9c5187e0b9c6248c5e892b14f424a44b78b7e12da0b2c16514d20862153c82d14d2208a130c97b054d097e12f826082e316640b842e398aa315c17186f713bd0b764e784c305e60b7214acc65052a30fc62440958f0a033c04a80ec86072744439830306c9132e42c88228533265c14c40e18aa6193c29880e085af05d416780ec84f320e4412422b9bce37a416b827882bb08ac0ae44c789623732262c45d02b113062c280ec897f023c18844bd90aa0c4225dc99b12cd0dae4e8836b14ea0da2013c9c91386012c22e8283004e093a25cc75306dd076644083a282db270c0ec89f502d912de41f882488fb24c4239442f85a60562213c0f9005a03d21aec0fb04e2022c02482ae85ff20fc413426793a612b4133424793a62664123422b8eae0bfc4e442278456089c1aa43598a7217342e3835d01d9029e4e580a706b10ba6174842687e311f41f841b1885e11f40d841d785d2075a136c47d04d90f2e17683ca835f0ffc0d7419d87fe06720d1c3ff03450f661ff83d882d30bb40b4412985da04a208dc13505da046a077c2ed01dd05ae09a83ff05da05ac6af400785da0ffc09a8006836f0bb409a81b683df0bb409a81ee82bf04d417683ff02be34da168c13505da0b420fbc13505da07dc638419985da04d40cc410b85da04d4085411f85da04d408f43cf80160f3a1e2c2e907890426174810887930ba41e442df85d20b7a147c2e9051d0fd621783f487e710bc1f941b388fa) (q (ReplayFast.packedGroup 6 0x75651181d487df35a41f783f107ee0f1400482ed051e37c46ef84c709f615546be42ab80d601b41554311829a0a9a07fc9130585030607f80f9139a023c0a6899b062102de06080b7028512e6406881313bd00ce438803282eb1cd425c409b813605d428844bf89da271a0b5c931110a11ca09ac16b077604d41728d44847b051448d823c866712fc07f42f79af213820f9c0510506012402780eb05ee039a0f0c09f08d505b619981f28293270c0f080eb029205b2100c087040107e60fc89d2852b1cfc489878281fb240c01cca91120100ce4988906806330cc24f8c4f052900ae01580fd007200cc1a8402b805600c41a8446d8b72154a177c9d3095e0e641774461908a14620d7cc41035d0236046854a83d726fc2c2835283cf30146038305138607ac0f34293907e0a4a22ac13d12150e4e16f814f072637ba207c53b0939017e02f832487ff0a6417d832483f313440fc4353937e211429e8360827304e42018330867315fc22a43378a7a199a14cc34108d9016e141805b0629096612c89cc8467097c19c81f283af106c20c80ec80fb14fc0eb833700fa09dc288420f908a13aa100c25f046504b6100812c8087010c07341e783ce03aa0c5c29913a5053e4e88dd704921182061c0b101860dd2030c18b041e053c1a9405980b20184192437d8a7a246c3c141b798be05ea0b9cd2b07cd02be28882e701e5026e07981b705ce1442040c9c3138a2744315808102e60df404d80ae80f70b3c24d807a83770e2c0818380814f06ec39c80a6819b25d41ff40af86ca033420780ec801302bc00441b39aee06ca0bac17503a514762348d14874f0e9c1c045198b0a201c3f241d799fa33cc0eb41cf938e060c2608a0d039d06ae31580cc832f065c0d544cf899e01ca264ca4f05dd12a608f82b287af34ac29043af9ab20eca1cec4c909510e4e6e183bc85eb33cc0eb42e985d2273a0edcd691af5075e15f853f05ea076c68483ae825f37b40eb40f3985607bc2888519035d01ee0798c04801f05f4097400d801e003403d406580d21b040324207873a081c1c941a387ae068a0adc15b03450f661eb83d8833f056c1ec40af815e067a0cbc0af032d0f9e28e83e68ab314746a945218a3a35420b4c1690a4103be077852082f731ec0bd451f9822147a25dc34b09750e361c689d2825f080409743c7878e26fa11fc0e3047d0e0e1c189d28aaf21544e4814d00a60a0a16ec019002a0b7222dc6b708b513c610684f0871b12cc0dc838c8a0f0a142834347868e273a089c049022603e20fbcd7b1ab2359a044c5371be101c60448070835f07dc0d745378a6e379a258c4b113a115566ac8d62846304fc118455390b220a21bcc9c50c521adc1bc455187520bba2a7c5bd01d1148e42a82a6839f271c154820b039d116625784588a0f14a40744319908a245c18c428185020e6a20bc9c7058e085c20b43198e120c62210c83510590a4e42c829286e327444d18753110e141a17acd290a450ba61b882e90695087e5c0811316fd075e08481d7015e0bd40cf821f00110d2e4e7834b142e0cc21d3c10507150b6e1d381ae84e7379c6f482730846108416d454d83a614b22a5c2d301e9151e1368dde874f11e41d343498b7616f41424347868e292c1a445459a2214fa0f4c2c703d1150e03f88fe8a8331e40bd44a3981e147a0afc9cf0732057a097c12f094503ce0798c068a7f349c291453981c6121213cc5bb04f114de29a8de888f70a0461a447985020e7a19bcd1d066e347a218c47b0a450b5e13b800505ad05be2638e27086101ce63a816e80e301cc03844319bbe37c4147847883db274c1c481ec84f70fdc263843104f514d6210842301d514c634886150cd1098e13189c28a571cfc489852a8a5f261c4c089de8a5b33cc003415f82be273a254c4a9070d14ae30b88b287630ebc1d845298e6612e2293c6b70d7203a21ffc3ff139d149630680d086a704cc1a9451b8132055a28bc57f02790c9e31283268a2b14f448d80b28a0b14544e74313939a2194189425d91be097227ac6950a6e199a255cbf10956270a13ec20d04fa0aa44e3445b8cb2189422d44b18eaa146a255c2d105020c1223dcd0919fa344423d427798aa09dc62b44a7820603b21ffc13b03350efe32d83be878f16f42998362872327446ea8ddb07210bb61e3821e85d3129c25589dc857b16e442c882a83632164282419b857a25d41aa41359a6613d428b84b103620ffc09a82ed033636120d0c51709ea068213dc27b05d10ec669983b087cf34cc1f3426f9a6609ba08dc4f5023505ae69984f50a2e12c40b541b789ea145c0db41ef89ea145c0f742d189ea0b420fbc4f50a2e07da0ccc4f50331047e27a811e8503145c14043cf8a2e0f3a005c517001630a461e40af84f602ba10fc27b043d148e6998d3a8a43145c613451f8a2e309228ecd331a79107e371841e826304c41a9451b9346141a0afc13b095e0d52003c5171a6613d400383b1067e057a23cc27b079211e228cc27f187d007600e802303b90cfe683833f1a1109ee4e6827b13a238e44d28e3a84f738e421b8e3a84ef09ec13b80ea8a2f306c1068c1c893f27146208c4d093d083610689c68a2b0d2c50d8346856337b46b18ddb1aee0ac2289c4c71bbd061e4e382c709de0a720bfc18702fd14461d381ae81c3) (ReplayFast.packedGroup 6 0xfb21e9cd671af9002e00583d286bf002c1af43c59c4a0f121e4ce2507910bb671282ec8947389c1e2438f9c4e0f221b7ce2705d90cd61b780e880f301e425e416d866a05b2104c209138506860d0810b071d104648d8410853f082c177411b8236128a06bc29f01ad156600b847888f7360c1dd446988f6133a12bc41b0832095a1c0ccfb067f11a419f855884cb2e042fb8b7e80db315c1328c548033006c00c838a80d701ac036838080ef01dc03c83808aeb0044009838a84af095c0f3457399e60bd415f855884f713ec713827a8653268c2cc83288adf2f7420d856e8a43310429089c48ae31474241453399f6097a23dc3a508f5148623d85328a3f04141c5425f8aca147a11ac171046909664e2825f04b1007e00f802304e111264e782af04550f3e5f889c3079e0b4422442db938a310413f82da867b0cf46e4448389061482299cc4904fe125a284cc2b0ad100de4e2808b006d103e491850908d6103c07641c593a2115c0e2403f865e00fa117c22f185600c226dc55d0a65136648d84f4846b03a43a983a2806f00dc11a43778b72132a04cc36101320dda119c9bf09b2160c1b04163853a049c0b1420988c608ca038c0bb041201c21c5c38b09b50f9e0b9833f07cd15be25484788a3f0f5c290833f867e3442282c1f501d1112623d83048457273c1cb8504821b14dc086822a8217042c251851f08920aca2b4c281092e01cc270c27f0ad10cf627083b51aed08ce4e18053059600f20c4c9c3059606220b6c16d067a097a0b6c16d046515b61cd849e875b134410283ac85e31c14178456b856611e22b4cc3f08f1159e29e883f0f0910de4e28c4104fe31240db411f823e128c28f844909510f3e21b854882b70f3c0ad411b886e046a290cd2d0a411566696855887cf34b41f344699a5615621edc46907b515962348d1688cb11941ed417b98c205ea039cc6100e504a60948c3881df03bc61b439b81de30e2005c0ef001506860d0839a873f06841cf438f834230d2085c10b071d0f2e08583ca823f047c1c744bd80ea12f225ac4b501d1114622889d282a313540a8452b8a56274a193c527064d098e13189c28427084c4e1454b8a96271a1eec3dd13a513de49884f6842f265c10b425184a2274a034c06700d112f623586130cdd056e1af84bd02b5158e328843f9236240216ac93905a910de08f83ca86672714620827f086d08be4e28c3f05ce10da0f7c1d513a107164e8839705f502be4e382a9045d028e0f780ae812326fc4228090812f1e143d881c501460a1c04c809706c105fe222817f087d0c5618a89c8835f03e40a68332815f02bc0d7456187ea0ed2098c17f0261157e4e981b9081507564e1846302a6093c169805303a904fe333813f123a0d52012c9bf0a7a027a010c021004a09c20fcc9d3095e0e6410281f8894b038c10e432781d2182c19343ad896612fc1d684a4849f270c0298463085d084e029824e82a3084c0a880e688a3266c122830e84c7098c539845084cb1bcc13289c48313270c02981888abb211426f455b87b633cc23242038532080a19ac33502d9154e05c87828a9705dc0fe454993862fc41828548897b00c42a044b992261cd43c141e183c2199a148c83f052112ae255839e86df1d4c1b7432d865a0472200c4b91add0ca64e6875509790bee4e882fb08020ca21eec4af07320e1a1edc3db07ba0cfc68a431580a6117418a42b382160aca217c9c302a610ba2a4cbfb09450c7e18f89ce802b006400d8015139e12b40df44418732110229dc99712cd14064e8836915220db226fc53d0a01052648d8148896b1d24398836e886f3134631433792360cda16bc21f05ad104e25b89be829326fc41f853d0a2a104c25a4047808e05221d2c419086d0bf61d289d282ab272417e8154898b2744469887106d105d60ba80e8805f00bc26f84c486472724684838b07bd0c7e18f8a71064513de16084f6897312e46b841f5908a07d2299c41301d90e5671283948a57071c1d245198a7a1992281c0a913360e1a27fc53309fd13264e988850a0506ae0d589d0864f107419341cf938e13b40e74373827e04ec0684083938603b4235808306e50bc629e82f0837b270c2a486950379129e4438528842f274c05489a3070e085c4e24495892a04f401c4495910e242221bc41b094e079a219c651110a24c448343ef8ca211ac21943b5851a000c08e41e38152266c134413181ce078c09843af93a612b41cc81f881e32744268839901e105864e1893102c10e964cb850314fe0c3a1cacd4d07dd0bce27083af1af10aee4e984c9057506fe4e78399139e03ac15782f2806719440194091837e027c04841df85a6014c0ef43758582115c28540a9886e27444d289cc813b02a404e8374859f09fc16789c482d312bc1058394825305a460280ef02522f745158c0683e707cc4e440a793962114053407d80fa27221cec9890a5501a6034849482eb21d40ba41398272273a030c3b500c10e161ce89d284d3274c134838486ef0ddc4e2412d874a04b208ec11d1add140e28189d2802f006c00b81e6880b249c20240ff90f203fa275c2e51a8a0eca196c105051908c61e18230853b0f0c14e432993a20cb45108328892b04f448d849485e70bcc1a5411d9ae20dfc08e404793860b2c02344958c16125201cc0391205)))) (q (q (ReplayFast.packedGroup 6 0x273c6158c4105b60bd40878d4d0aea01ac6b1827309c60e3a087cdd51b8a0afc0878dd513a237144e78b55137e0afc29f8d4d1ac6138c6e48ddb08ce065c6f683bd1bd20eec47188e108fe0eca087c53f1bce0ac2059c9cb024602cc4e18039137e273408781cf033714f44cd8651123606140c08421091a07d4244824506b6259a087c9bf139e0e5c4e28205138e0b1c0874123937e048c4e589cd1336086c29e818112360b3424686c10a09025611d8094830309e42468144824727144df89c3139e02cc4e381ff00720e5c163810f8a7a272c41c8651090a246c29c84a502460a743c18411139a10b428a83730172043a053c9cd0a2a13641ad80a682c7144c29d410f8336029a07dc10f01f504ae0908130820b16ec0e3400798562d544df83b1000e01dc08283f50a9901ee039807b0a9d049667d8062816727444e1816a812326fc2dd833880eb26fc29e80b30cce13d44df853d107203b404880a103d6146c25240639a123444255404380ea0e9a01ccdc5139e30ac5aa849f18660f2c077803117e2270c4df8df9139a147c4e984af0626271c636820b02b615042588249073203541778d590a0630fc62480431b0620fc2368b6b0ca200345ee854f060a14f4037807319fa0f6c2b283e700c6246c01c40639bae104c0318cfd1ab20b940b1844704f5018e6a2825f04f635bc6b8834f102a203c2358337046204aa021c9cf0a3e274c4e3820b139a12c41cc89cb05ca350c6158b55093e30cc06a8c3f189212bc1898503138635641778249079603bc0188c6d0a82056c6fc8dc50ca2010c5ee854f00e60f6c137817d030237144df89c3139e147c2588d59139a272c1728d4316aa0f2c61580ef093e00c4636854102b630cc06a8c3f1892274c4e3820b05de37e4021854f00e60f6c13783e9062612bc1cc85030ca22f740be844b033a0c145f8812516d601bc6c184fb00c6138c6b18d4d08620efc194856a8303375c6c1827a82c7270c49c885504c6058c212417d98562d5424f8c33189201cc4e18305079603bc018854117e215c412f8d0919fa24e413181bc8087271c10589cf05520f5422c817d03020694014804302bd111e218833e801b274c4e3820b095e152400682a9017a0f54223834309a912c64e889c30ca2246c01c4227938e082c4e782a902d20f5422c8783034a02e411340e181c212c203ac07503a50c4e4e189cf0a3e271406a89d11262194448d890281ab03544e941bd80de14445b5806d0625001e61583b1003215d41c58277000d061632887030d260cda0b0c3d7090600642ba8277092d04964e187170ca224c40de812502c217940c2454f97e2153c4e1451f938626fc02a8562895730ac5aa89bf0a7e01f403b84ab03a6137428f400789ba001a23fc1d3000d11e623f83e680df30ac5aa82b308f201bc4df44b193a212c4194828480f730ac5aa849f186630fc6248bf1138601ec4df457b98562d5424f8c3318920f2c0778031137e06dc0bd82d7095515ae49c828512362412270c1b709c205ea2a7cbdd060a15aa03dc54f00f507a60f489c68a9f0b4424b82d784ca0b5a053c1c1014d01be04d806f0a9d14ee4e78dc5049214ea2bbc345094115be4e7839709860acc1688bdd09ba087c222803e87270514228416382c61452176cdd707f6376c6f983c900120e4c176430b88a20914547830a8ac3087c132832c8ab3074c1cf40a580ca0292091c9c70552048a052c0a501d108f607082910479122e070883f047a16ec245455180da15822a7cc2b0a220b5c0514165939226fc0b289cc80f730fc62489c5092e01ec2b4454993a6082c26180af001a06040be83a90811127e1e58548861b0c344e9430b93a6266c18541298252127a22ac91508a914ee6e48df1029e0f2416fc2df05da0022254c9d3133609421becbdd09522724218837d0ab2144217ec91b058509b64e9888505f904be6b181b30a2637c414783eb09c60fc46e4826d1bb604ba019c91500650ac66f88d4d0562065a234c6ab0399111e2568550886b063c0c8803885ff16e417f419785be065a1c7cdc91be2376c21a8197871e065a084cdd713a235642b8844b09f606d46a68d630211105648d80fc865725ec44283890a75042608484e31b86151c124832a86cf23f447d8366821335644e68dd71ac612f427d851307f604242bd437d886214fc288856f03750d1e034883f02e20df441280c70a9d0cf648d83ee86570fdc2c041099bae27446f88df31bce37a41958ddb082a0cf2031cdc508d1017e6e28109139d016602c806300be0d1a211c33f088e0fe66e289cf13a2375c124857e876b35340f28de71bd2108c1f683f11ac612f427d851307f607942518de90012238c1b783b507f104262bb8467051e0dbc08480088b0b35340f2457b894615ea0cbc36f032d024e18d809283cb0fb46b183f1097a05ba08dc11f03ca046a0b7c3f709f605ba234cdc908d109ee1f4844b07e209ea2c0c4a31be215ee2bd8196878b35341e2457f898e05ba2bdc28f06dd11a66e289cf0aee119c147836f032e042608483fb098e09246ea43f989c60a3c6e4846687a70f5c241807708d10f161f68d6307e20f4c1fb84fb078a144c0048df1051e0bb20d4cd7703510ef61de8dee84db09b41fc457984da3782263c4c707f115de2638de0897b35a46be43ed9ace) (q (ReplayFast.packedGroup 6 0x7dc27d4095938601244df807180aa158a001c0491236270c32889bf0a7a0034108805f139e05944e584c300e204ec15480031386012404489be8007274c10584e5073200d425b883f12060b0c26f85670f0624ac05c80c702be0d2c09c8167034a08dc14c874703f6000c0a08215020e1f12044c0550ac501c66a289c300920844684830516d637e44e7805f049237146158b55093e30cc1e580ef00620d7c5f889bf17ba0acc14084e10346156c1378071139a35646c1808318da375c2b4851d09060fb40f283f11a9a0fe421884fb01e615842254075987e27145aa82b31a8a34245b58c2b0ad201bc28e848308620e52038c9c3009226fc02a8562809301244df85b909962732024c00d145226fc0388049096e07a2024c08900e20b1c00684ed13a6059402f81ff1452270c4df8651096e06140248181084208a424480a68073274c01c8074811301c4163805f03fe00340b28a291386272c024c9bf107e273410c89cf098614f41cb8457087610a448d84b705ba0cbc1888229013601241b9820106c101c64df853d001a20fc27689d300be273c1cb89c50852246c038818107e6022406680b90f05022600684ed13a601c44e289bf03020fcc4b8896b138619442448421030a070c4e640719236003421489bf0a7a20fc02f89cb00e2154c2404071937e270c00684ed13a608f46848b6b138a31b403d8c3f0af635142b88b55079630ac077849f00620d7c0d183db0a3a11e4038830517e22f7403784311a9a27344df89c3030a2f7400684ed13a6246c3288dd7138a31b461f853d060a20fc6c1805f139e09246e28c2b17e22d544128055054e11cc244884d10ae022438585c905c610045c0852d07d6076c1dc83f109f6138c1fb81628113270c4df8515066e19d433b809480e3003427689d302d6270a02fc9c3001a274403889d309da020a004cdc5139e15c467d844b1a2213ec02f85131b920fec27184a31ac600246a6836f0a7e0a3c2ba808881a720fc25b882503d216f42dd865d01430a1417c409793a224c441f8371104a16f42dd82850a85020e328841480eb086c0e3852901d101c64e889c302d5012602480210505019e2de82e080c735141e24051824a0e0201cc0670d82091a006c9bf001a20fc23689cc801b00e403a89c70106273c1cb89c3137e20fc00681ff058e246c29e89cf098612dc0a5829d085a0dcc2a98354801b27140b2803900ea271c04189bf0a7a273c1cb84570986270c41f800d138a2dac61f857b16aa0f2c61580ef093e00c41af81a31866270c1828bf100ea00e4041856f137e31b42b483db138e03540c18bdd00de33f42b283e7139e27346ac80d31bae01c41248dc51b06122c6848063067e0fb41f883f71b062f744df89c5138631b41828c3f01062fc4679819b000e35146a783b9097a0282006c9d3053e082c4e6834506860f741c281e309421334328891b0ace1e0c00683d501720f0c15182ad06e6145419d8355066210ac1f080510f1e025a06ac9bf0a7a01c441f891b019e270c4e68651137e271429e883f133612dc02a80cb08e60c3c09384f104fa145426c833701aa03b2050cdd71b8a13ec28980a10a75035633a823a81a705ac4e14071938601d401c8083137e273c1cb89c7098605944e680d3032606540dc8093094201c448d848b085a10f4188832f007e0124101856681a701d401c8083138e27344df89c3039e082c29e883f139e0e5c261816507aa0f0c328891b0916145426c85670f06033c1b9831101da02e4081813906aa0cc4157829908560ae2050c4e309d60bda041c0d3138e274c4e780390742020c4df807508160d0c1a284a1047e20fc412408393a2270c49889bf107e274404183491049020e01c89c701a6274c4df853d107e27444e189c50c5601d44e783a108160d0c1a284a10986273410b820b06ca06ac328891b044e0f5405b83c30ace078404184a50b2602840ab40d393a2270c0b540878172021c3ec835080f730ac5aa849f186630fc624807b138903262de8104816704fc18b409b81f6044c0754075937e272c03a81b1139901d66a18b55079630ac077849f00620d7c4e780b3019203544e28b6b187e15ec0d18cf308ca09bc4e58039138e27341728d5907d2274c1d084af0416140c1ee89bf0a7a21146198c490492270c1828dc517e2194448d8c6d039e15743c18bdd0a9e026c05c807302fa33f417a844b1a9a06746b181b3098e360c2718dc90af2119c0cb814f07ca01d411583c3085a0f52064cdd51b8a02cc01c89cf1ab2272c4e682e51a862d541e58c2b01de127c018835f19e60f6406489c516d630fc2bd846504de0fa46368c331892274c0e7854f00e614cc225819d17e2270c1828bdd00de33f417a8d4d1ac606cc28983fb137e03846848007076606a46e48ddb08ce065c23d83bc8193272c0598039139e271c4e689d3074212bc105838713a2270c16380d30c56092c0b489bf0a7a20e44e882171262246c0648783017201d425b829c81a709fc5aa83cb185603bc24f803106be33cc1ec89cb016600e44e682e513a635646ea89c3060a2dac6a18dc518662fc462084371892119413783e918da073c24b8bdd1b0633ec29983f1089613ec28983fb021d01d648d8651137e14f44e783730a1e01d2064c0c901a60db2087ccf316aa0acc6ea89d11b8a) (ReplayFast.packedGroup 6 0xe601c89c6807f00fc00689be807f26fc18880030002272c01f89c7096e020c1db8073032210fa039c9bf000600044e5807313a601d2044c0eb0412158a03ac4b7007e246c4e48311138e0b2c0298463011201d2041c9c900a60b2c4e784c308c601ee48d883f09f2159c05c813900dd01d62b3820900dd00fe4e382cb139e081c4e4805309860e5c188807508e2109c214803e80eb272405d84ef060e0552039c0030002272423189cb00a6271c4e7839909860b2c4df891b0a7a20fc25b85670f0602e409c806f029a0a9a037c9c9084e0ffc075406d938e0154190814a80c301841cc89c7005602f427781b9012501ae1d282da804330ac5ee810b186606840cc8020805f35644e68dc5139e04740174021892e126c6158569092e0b3c12b400999f634446ea8dc5004214fc1f8857500d60cb4004406399f635340dd85448003273400089bf00bf216417f405b99e634244e48c2b077635bc6b8837f06f620540f383a70aa204d2026cd0900e6117c03e404987920e4416f400180022732013cc2b16d6047c6198c3f189227145aa83cb01de00c44df81b702f60b5c1cf400598562dac08f8c3318922d54013849700e6001413b821f073d01062fa81ea80730aa42a5402f889614dc0b740018002053415389be804f047c6198b55137e312424b807300da1562000c9c7004e274c00189bf00020aa425b81d0800326fc41f802713a6271c10580030596273c25789c900a614f401c842700de00bc07180bb017a0a2c09983c30752039c20483630292000428b89ca80732d541e58c2b005231b4679819f01de2dac5ee811f006215042ad8c33137e14f441f8003138e0b2c6c1802713a627240298dd513a234246e2803904fe20942de80e30b7609c407a802b1ab237e448d8285086a1254161845305820a240fa824d007a008c6a28c41023a09bc62483e9092e0fc400440399a1233cc6368b55079630ac0778b6b17ba047c0188541093200a40cf855b186626fc29e883f004e274c4e3820b00060b2c6c189c900a637544e88dc5138a30fc4d18c49104a16f407185bb01f200ac6fc80971236137c1428783086a125422981fd058213dc0fa80c5078600f40e681211a8a0da41c5802304de0f5c12a811d03a60fac1cf8d5907e201cc004402b938e13b423840278056271400189c703fe009c15480490a95009e4e3800313a2009c08c818f110a10fa013cd0919e631b401589c504fe31046158b6b17ba047c6198c49092e33ec68889c916aa0f2c077833300520f642a08465093211e40208dd513a2000c6e289cf137e221448d8039123614f44e289c703fe0b4c4e4805313a21174096883f02d60c4426f87850312013409083150506016c12d802702ba0aac081825906ce017c280403988662fcc1be833f1bf2246c29e82d300a6360c01c843f04a60c4414880e3027a109c00f81f51ab214dc031405f816e03b2026c05306360c1c277808c8083010400189c7055201240e840418056273c5aa83cb185603bc199802919e60f640018b6b1a1237144df8bdd023e30cc21b8465093231046158b6b17ba047c6198c49138a081467982d304fe27240298dd513a234244e38c6d092e11e467d8d11110a246c6c180390b7605ac071831106422fcc1298271084e08741be8041004627346ac805f090e1394274833f021a37e42298147094e04746a2804c80df0b2423780f6809b3534026402b800600ac4e382a913a201240e8854b041a0adc4e64049896e26fa01cc83f104900ae4e689bf000600ac024891b13a222145aa83cb185603bc5b58bdd023e00c40148cf307b231b42a08465138e0b2c29e8c33133227240298dd51b8a273c41f82b702d6137c3c1878509921b0c190831117e6094c06580f5084e09ac01185371b060a9c033884d00720e4c6a280c504de037c02f8df904820b0427b803d049a048414c80750a02106c20c80e50a6a23b43e2817911dd017e21d825a80a3155c02d8300809312dc4df402b8006273c4df84af0092123c2498491097e274444289991392014c4e7853d123610cc4e3843f107e0b2c32a865702321e0c3c2824106220a4428280e904a602e416084f7018a12dc015803d024203040fe82990a02008c192853501d60cc402e822d06a101360ed812e809327444e389bf00060b2c48d84b7110a0c840654035896e110a014c0ef06bd000e00189c6804337544e88dc5139e15c41da400f80420ae2001c9bf0006003617f88591399000e4e6800d012a274c037820b139e0aa422c8c6d0092246c4e1865112060b040418d83027612bc01a816900be0e6427284e9137e000c1088df902ca0b9421084b7029a356402881f901e2003c0b681e9005207cc02684d480a32d541e58c2b01de127c0ad80310a82156c6848b6b1b8a01ec28e847907d20fc41fc84fb089633cc4e28b6b187e15ec684849900f6014204ac9c3009201c44df406f8006270c02482111a12246c328830516d637e402f8dc5139e05946158b55093e30cc1e580ef00620d7c5f889bf17ba0acc14084e10346156c04a89d30732360c0418903058227346ac82e5084212dc037814d18da0b1c07882fb0ad2026c28e847917020fa405183f119fa10c4211406f987e27146c18b55056634245b58dc518560b94636856900de147423c8cfd08620cfc1f583f107f2))) (q (q (ReplayFast.packedGroup 6 0x271c178818309da271441f8267074211141a1834504d2116c41282a70296273405485bd0b76049c15a8235078227441d184770fe20c740958474804726fc00489c709da270c25b8442803f27144df85830dca0262004c009139900564df857d048500264e389cb003626fc01689cf095a017c25b883f104a16f42dd80090a460c440a2801500661c1429e891b0ac6020c27c84df08a6142c08c89c3018a0b0402982cb04d601b401e8159039a109c11984910242008c14c80eb00de0c9413a805d04aa021c04280ec802b26fc004883f104a16ec2de81450ac626fc25b8039138500264df883f104a16ec2de805f096e360c0168c6d138e37e46a2801b19e62d541e58015058e002400a89bf096e00bc00f802d137e12dc00a89c71396273c1d78343068a13540f4401f81a62742004cbdd00d21c1429e891b09f2137c085852301d2031c1cd8d09054e00cc17e890906be053408c89c317e60b040cf826b089e093c02982b3007a0734119808b049a3564191801f03ae04a4137811d0a4215041f48008805f00e44e14015937e017c25b8d83005a371463689c71bf2351400d8cf316aa0f2c4e28c3f05ce002c0cf802f18da33cc61f8b550796006c4e282e70016067c4df883f104a16ec2de805f16d612dc6c189cb005a273c2568dc51bf2351401f8041012e0e6412480151ab202846eb803917e2127c1cd822f0a82119413787050a7a246c03c821109f2137c68480b903a6126425d83cf05a20f4c20184cf00c60792020c9bf096e00e44e1402f97ba0d1c041810b0a4600cc17e850b073608bc68482a70232270c16085410932053402982cb007a0734232826b084e09bc011838b00de0f5c6ea802107e200ba01fc651137e12dc01c89c28067246c480402d922626fc016883f104a24042de85bb056900b648989bf0066270c32d883f005a2092019c913138e006c4df8191006612dc41f882500a616f42dd82b509ce0f3421789d102ea00e40344033803626fc4e2883f02e220942de82b509ae0f4200dc0011226006c4df84b7107e00e441281cf138616f4016c5bb09cd00ae1dc82f2804f155425e40219ab20fb200ec84510f621f427f80e88037006c4df853d0002271c276883f097200742de85bb056a114a00ec9bf107e209200dc9bf000214f400d89cb108a0a5200dccf316aa0f2c615802901de2f74085803107b231b42a08465138e26fc01380e3003a006c6198001124614f425982bb1b060d0c1a2883f052a16e42de85bb004227346ac84b91a8a2dac15a813d01d209bc05f81010c1a270c5f8851909a619a418285310d2a0acc11c81870ad20a342508c3f07d237e416a81251a120422013c9bf107e209200ec001137e14f400e88450529007600089d1003626fc4e5801d0043038c4e389230a7a20fc2de85bb097204f407481010c1a146426982390536270c0198439032a157a00ec9bf107e209200dc001137e006c25f8018802f2f74679852d0762005c20d81ba803700744e389bf0002003400c82c7003627441d6814b008a15da00ec9c5137e0a4441f853d000212e400c84b700ce11c407480651385006e00089bf107e14f425c88790522115400c816b125e270c4e489c7137e20fc00089230a7a063c22e80530596004c25280250ace033c06e80ed0c2a095405680b5069a0344234401990f214f441f843f09720a4409e401387860f52008c9bf107e248c29e840f03c216f4052400d841e272a002cc2b0a7e0bd400c807700d500064df80010a462732000c001138d000e6848cf3000a33ec6888b6b18562d5403e802709ba0e7a000c001000626fc006802d13a5003600689bf003a006c2ba8013002233cc5aa83cb185600a40778bdd021600c41ec83231a12000c006800118da150424c817316d6087c0108cfb1a2214fc19f89cd137e272448d8d8313a6371417283eb096e0fc40158df9007e06446ac844b09f603f41fc403f937e14f448d81f5041621140fe83c3054e0244175814d027a136c020826a803b06c44e64001800226fc14989cc8003273400d8003137e2724000800d08c614e4210801d010601cc1a085568037273400d8001000600344e989bf0362273c1cc84af1392118c02982cb096e01ec0a682a6805b082c25b8038804f30ac5aa810b1866312467989c9137e013429f839f00ee010a00dc003137e006c0c8818f00aa10fa00dc00d137e000c4e4800108c6045c29c831100aa113c1358053059600b4065801b108a10a422480b909f1006e044801b00de020a00ec2cb00aa0c4403a826a801b007408c8d830002273c02889d3073233cc01f85751a8a272c1248d09000637145aa83cb185600a44df89c718da081c0bb818f031a067c6ac8bdd1bf20e341ef800d082a13441378b6b004e375c61f821f004206841cf8571009a161200ec9bf001a351401f85751a122d541e58c2b005233cc636819f07be09bc4e78003139200044e58051138e246c6ac89d3041626fc41f8d83009609246e280ef16d6087c03082cb0236209425b8df9006216f42dd80390a82008467d85711a2214fc6a681e51bae0a1423e8495117e22f400e81ae80a326fc02882931399020e48d856680a3271c4df883f0006272401f804b00260044000846305960c444e684b7105a0154135805100e601d648d856306420072039c43b08e1) (ReplayFast.packedGroup 6 0x240058001003e00144e289d310f2019c22840058016003c01689bf0002007c4e382c7000a28a400340058016003c4df8005000200244e9802d1336271c163801f107e248c29e8407019e004425b829c800f019c491853d096e0a44114852501d100166ac802d003a2fc400b8c6d19e62d541e5800b185600a40cf80ef001e2f7408580310a8211946848499060a30cc159850908f226fc00489d30002003467d82db0ae6008468880051882271c1638d83107e248c29e820f0ace033c15e8d4516d63534003802700560ecc27d81b50026046429881d300b6372c2bc816b05d9004e4df883f124614f400984a501a2009406e8220803b00244e989bf0016000400f801d004500b600489d3137e002c000801f13860074011c9c500ce0c2a00fc9230e6a0b6200ec9c70596063c00b89c908ae26fc41f800f001600040a9824f03be1a6429e84d7096e0a44114841d0939004649189bf0a7a274c0688011113e229420e86c30391005e4df883f043100566ea8c2b17ba0e7c2888d091392005c01583b30a8e016c6f88dcb0091003e4df89c7001e060c00a800b137e00244e989cd107e019c000830b09ad00564e284b703d1003e4df800b000200244e980ff138612dc01c400b937e20fc00589c904322732005c00b137e20fc412400b8012273400e89bf0b7a16ec00589d3022a26fc29e8705107e05142398185010600d4128892b0b06089406c8360801700bc4e389bf0b7616f400489cd005a007c29589d1001611140e28397001d002e00489d3003a002a007c5b913a616ec2de852b13a20c4441f8219058e038c01981450876008c00a8251001e04dc054803701d500760178009139a26fc01d803d137e1c14136801d029100f613681ee8077271c2de85bb1386014c4e9826d028a246c4e88375064210ba017c009139a271401789be8067274c0a284a8805f274c0b8830d00ce051200ac9d31396098439981ec801726fc41f87050a7a194448d84df002a01e42de800a802b26fc41f87050a7a158c00a8144805b00244e989cf10f200244e689bf139e008e4e989770612019c128838903b21fbc153401f938e038c286401b85961292005c09f00ae03b2004c009139226fc4e68855054d00264df8009108a006c2c4800b0e0a02441e38022803b274408c824e8017002400d89bf00162734033801d094e0caa00ec9bf0012002c00f8539082e12fc4e881d500e1002e4e3801f001226fc4e6802f09da12dc13c848d001600cc01c89c2801726fc00d8009003e27340d889c7005e13b42108279091a007401d814d096e139427482c713a203c41cc800b095a0ebc1a2835706860d2c1fe84d502a20d740fd804f054a109c1748111037d002e4df801b001227344e3801f005e13b413c803b13a2134407881b10842123400e8523096e37e41638d8305ca33cc5aa8d431ab2002c00f89d103aa006c004802c801700dc13f838b188237146848c6d0796002c0cf832304de0fa41f883f909f6112c1eb84990a8215b401c849e803b21142c4891309fa103400e84e703821f9c3f481d5073a02c4262403b908a273c4c4873f1226103400e846101ad00be4df84b7082d007e4df8009108a209400d89bf001216f42dd8023003e271c27680e30981007e004801f137e2114412401f801226fc13c801b138a0c6400f80e30b7216f401189cd0a4610840a6884d10ae00b44e389c51386113c02982cb03a2023c213802f138605dc1658053139e0e6423181dd008e06b40d38058805f27444d182850a0e00bc1bc4033894e01fc050402f880a1132016c9bf108a1624382853d01060d4c48d855d0ca2021406c80db0a0a240c03c82c3083e02ac305893701da1b342f9852e804701a429e891b0a09007e4df80090e7e21142034009803626fc4e58009003e008c25f8033001212fc00f89bf003600b44e382f1030608fc0174033939e0e8425689cd00ce00cc07185bb047e0b144e384170232064c0ca89c303721c1429e81150542110405489d1019207c40748335054e1d4c05c836b0166097425d4033937e20fc412402f907e2092016c4bf138600b407182c4805b26fc41f88248047007c00489cb005a008c4e7838306860d14017823f0942271a017c9bf107e2092011c9bf005a007c00d802305e200244e38183047e20fc412402d801213b44e34023803e26fc00489c3107e20944e380e309da0b1200fc9bf003620fc01189c7001200cc0c1853d0e0a271401686bb09da00bc4e789cb032a064c0dc82a10152007c01ac53d09be0cf2019c01b138a008c01a89bf0012271c276802d0e0a00ec25281270b7a27344cd8032807726fc41f8824806b00244e384ed006a038c0574035937e20fc412402f937e006c4e2802d139a25dc0b883ab00ce072a016c01b137e00244e3802d139e13b44e58267006a0d0c1a284a107aa0f0c1d08269004620fc412814b0b7a049c4e289cd02e202a4019802f13a20dc414289310a4e01fc0404033938a27340b8883f068e14f4328847309be13e448d83270cce0fbc06286750b260274143402f88ae273c222817f063a0c1c098803b07c6088a016c9bf0036272c0048023005a0bc44e384ed005e060c2528127139a16ec2de89c5107e244c22d82b5078212d439a83a309720a9c18f87ef0fce1fc40618358805f26fc41f8824805b)) (q (ReplayFast.packedGroup 3 0xc0ff8001137e27144e689d300aa12a2000c9cd0006271c10589d303fe27144cd8001041a274c43c830e800727344df800b000200244e9801918da002c00780170012274c4df8001003e271c00289d1000e28a41bb80670316360c18589cb1a8a2714620816b17ba000c6a682c704fe2dac4e48bf30312084c0908d5913a627444cb800110e613cc6ea829719e62d541e58c2b01de2f7408580310a82342424c8c33189205840138029033e1194137802109f606d41fb8923137e00545c08b7f04ca074c2fa83030c2a1aac47d8142800f001c002800913a605ac4e84007938e270c0c7801b137e20fc4124005937e) (ReplayFast.packedGroup 0 0x271c001820b138e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008042400040020000000000000000000044010000020000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008042400040020000000000000000000044010000020000090000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008042400040020000000000000000000044010000020000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 76, 86, 90, 173, 186, 202, 205, 210, 219, 235, 250] 0x400080008042400040020000000000000000000044010000020000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
