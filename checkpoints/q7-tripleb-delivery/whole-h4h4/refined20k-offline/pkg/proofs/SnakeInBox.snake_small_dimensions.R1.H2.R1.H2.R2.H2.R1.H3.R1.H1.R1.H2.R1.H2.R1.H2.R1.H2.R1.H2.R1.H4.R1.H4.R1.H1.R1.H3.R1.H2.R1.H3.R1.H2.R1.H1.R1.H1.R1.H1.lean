import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16bed029c)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xa21342280d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642b849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13623445883) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe616c2b853) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a23346284d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1558fa)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1621c418811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11318f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2ec5989b)) (.fork (leaf 0xbe1642b847) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c53867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0xf61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5602c)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x176ee65ca)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xde1442784b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021c437851) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2744681d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2b9)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc214426811) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee15c23817) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2022043f841) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x19a1742680d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21642a849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2444688b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba15429815) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846e8d1)) (.fork (leaf 0xee19c2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1be3446788f)) (.fork (leaf 0x1ce1a433863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15787e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xe214427849) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce33c63847)) (.fork (leaf 0xba1542681d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16228448889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ae1642b817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1538f6)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xde17c2784b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b616c2981b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x19e2444788b) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822e45a839)) (.fork (leaf 0x1aa1d42a815) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce19c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c470881)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xae15429813) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ea1d439835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d633c658c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de3ac658ab)) (.fork (leaf 0x18628c41803) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235469855)) (.fork (leaf 0xe21b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xda13425845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xda1442680d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1141bf)) (.fork (leaf 0x1b21642b849) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19623c45883) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1141df)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3344684d)) (.fork (leaf 0xe619c31843) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62744d88b) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15687c)) (leaf 0x16e2d459893)) (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61ec39863) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce33c638c3)) (.fork (leaf 0xc21742a84d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1762cc5589b)) (.fork (leaf 0xb215c23817) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61bc35863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x6704e)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1528f4)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x19e1bc2884f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722dc54839)) (.fork (leaf 0x1aa1742a815) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023fc70881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1a214426811) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d439835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16a2744c895) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x173ee02a0)) (leaf 0x17a2b45582d)) (.fork (leaf 0x3303605009a1282200c) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1bc2782f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a631461883)) (.fork (leaf 0xf21642a819) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394668ad)) (.fork (leaf 0x13a2344580d) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1642a815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be33c6588f)) (.fork (leaf 0xee1bc33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18ff1862e)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1a214427811) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a232462889)) (.fork (leaf 0xfa1742681d) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xae14c23817) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1548f8)) (leaf 0x1622b454831)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61dc39863) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x85)) (.fork (leaf 0x1c22844e891) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xb615429813) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021842f851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x111197) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0xb215c2a849) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15226444809) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10716d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16ced229c)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xda1742884d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3382f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1b21842c857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13623c45883) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe615c29843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a23344684d)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x112a23)) (.fork (leaf 0x1b62744d893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1857032aa)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xa213c26849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1742d84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ae17c2c857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234467851)) (.fork (leaf 0x1d61b43582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5b036)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1776e75cc)) (leaf 0x1da2b44682d)) (.fork (leaf 0xde17c2884f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436851) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b617c2d853) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822e45b839)) (.fork (leaf 0x1aa1642a815) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ce19c31827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7e881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe214426811) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b6334658c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ae15c23817) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239454869)) (.fork (leaf 0x20220438841) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b452825) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1622b4558a5)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c63897)) (.fork (leaf 0xde19c2782f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21642a849) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19e32c6388f)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18bf102ae)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc214427811) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1101c7)) (.fork (leaf 0xfa1742a81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e6f52a6)) (leaf 0x1822c4568a9)) (.fork (leaf 0x19e1bc27847) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca33462845)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1722d44c839)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x109147) (leaf 0x20238460881)) (.fork (leaf 0x1422744c821) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xb615429843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x104139) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15224444809) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea35469895)) (.fork (leaf 0x1da1b42682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722a453889) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1d62b45588b)) (.fork (leaf 0x19a17426845) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0x1de1bc3584f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023045f8bd)) (.fork (leaf 0x1b21e42c857) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1962ac45883) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe616c29813) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc33857) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6588f)) (.fork (leaf 0xe61ac31843) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d81b) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1887092ac)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1a21442784d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc21742681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1642b817) (leaf 0x11d88a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d86d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61bc3582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x16629c51883) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17aeee2a4)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xde13c25847) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca31461845)) (.fork (leaf 0x1b616c2984b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c6786f)) (.fork (leaf 0x10e18d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023f470881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16a2944a835)) (.fork (leaf 0xae15429843) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d63346588b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 57 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1518f2)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c4b857)) (.fork (leaf 0x108a0f) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a631c61883)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2744888d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1642a845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc778df)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b5)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe214426849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d234464889)) (.fork (leaf 0xc217c2b81f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ae15c29817) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043f879) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x181efc2a8)) (leaf 0x1622b448831)) (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19e324638c3)) (.fork (leaf 0xc21742d84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x11018f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61b435863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x87)) (.fork (leaf 0x1822844e821) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16e2cc53837)) (.fork (leaf 0xe615429813) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021842c851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xb215c2a819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1922a444809) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba35462895)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16c6d129c)) (leaf 0x1762b4558a3)) (.fork (leaf 0x19a14426845) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc21642b819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15623445883) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2dc53837)) (.fork (leaf 0xb615c29813) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da374688cd)) (.fork (leaf 0xe61ac33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762744d893) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x184f022aa)) (leaf 0x10e1b1)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61dc39853) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce33c648c7)) (.fork (leaf 0xba16c2a81d) (leaf 0x12581a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e634c59873)) (.fork (leaf 0x11718f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2ec5983b)) (.fork (leaf 0xee17c2c857) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5702e)) (.fork (leaf 0x1141a1) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1776e72a2)) (leaf 0x1da2b45288d)) (.fork (leaf 0xde14427847) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436869) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b61742d81b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2744680d) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45b899)) (.fork (leaf 0xea1642a815) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394628a5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ce19c31847) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2bb)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1a21842884d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe17c2d857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239464869)) (.fork (leaf 0x2022043c871) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b21842c855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1578fe)) (leaf 0x1762d459833)) (.fork (leaf 0x1a214427849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a625449883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe15c29817) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17def42a6)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x19e1bc2784b) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235464859)) (.fork (leaf 0xea1cc31833) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca354668c5)) (.fork (leaf 0xf616c2581b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023c4768d1)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722d454839)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x107147) (leaf 0x2023c460881)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1722dc598a7)) (.fork (leaf 0x1a615c2a853) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xf21d42a835) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe17c2781f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13224444809) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xde13c1780f)) (.fork (leaf 0x10d1a7) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 58 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x1762b45582b)) (.fork (leaf 0x19a1442680d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x118a2f)) (.fork (leaf 0xf21642b819) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15626c45883) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xe616c29843) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1181df)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe619c31823) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1568fc)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xa213c26811) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc29833) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e31c61847)) (.fork (leaf 0xc21742a81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ae1642b847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d875) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x10e1d1)) (.fork (leaf 0xf61bc3584b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a6ed2a4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x19e1442780f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b899)) (.fork (leaf 0xee1d439863) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f22e45b899)) (.fork (leaf 0xea15422815) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1bc33847) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x2023fc60881)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722d44a835)) (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439855) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b63346588b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac658ab)) (.fork (leaf 0x18622c41803) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43582d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x151872)) (leaf 0x1da2b45588d)) (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19631c61883)) (.fork (leaf 0x1b21e42c855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2b44688b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722dc5a899)) (.fork (leaf 0x1aa1742c855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c31847) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2b3)) (leaf 0x1762dc59893)) (.fork (leaf 0xc214426849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d232462889)) (.fork (leaf 0xc217c2b84f) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2644a893) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ae15c29847) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2022043f87d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b635469853)) (.fork (leaf 0xf61ac2582b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1816fb2a8)) (leaf 0x1822c456831)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba15426845))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61dc39833) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10f1c5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10d18f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7)) (.fork (leaf 0x14227448821) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1722dc53897)) (.fork (leaf 0xe615429843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021842e859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642b855) (leaf 0x120890))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19226444809) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1541a815)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14f86e)) (leaf 0x1762b45588b)) (.fork (leaf 0xba1442680d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf21642b849) (leaf 0x121812))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15623c45883) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xe615c29813) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762744d88b) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x185703604)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc21442784d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6585b)) (.fork (leaf 0xf61cc31833) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae33c638c3)) (.fork (leaf 0xba16c2681d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10813d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xee1642b847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3184b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x152874)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xde1442780f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x123896))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1aa1742a845) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de37c6784f)) (.fork (leaf 0xee1bc33847) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc78881)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1a21c42884d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439855) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d6334658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3b4758cb)) (.fork (leaf 0x12622c41803) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b43582d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x19222424809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19631461883)) (.fork (leaf 0x1b21642a849) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa15429815) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43b875) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ce1a433827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f4768bd)) (.fork (leaf 0x1422744d895) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18c7112ae)) (leaf 0x1e62d459893)) (.fork (leaf 0xe214427811) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d232463889)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16626c49883) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xee15c29847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3783f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x154878)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca35462845)) (.fork (leaf 0x1b616c2581b) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1b435863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5)) (.fork (leaf 0x1822844e891) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2e45b897)) (.fork (leaf 0xe616c2a853) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d633c6588b)) (.fork (leaf 0x10aa13) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21642b855) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d632c5586b)) (.fork (leaf 0x19224444809) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea35469855)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x19a1b42e84d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1de1bc3582f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b21642b819) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xea1742a853) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be344678c7)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x10ea1b)) (.fork (leaf 0x1b62744d81b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x188f0a2ac)) (leaf 0x1762d459893)) (.fork (leaf 0xc214427849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61ec39833) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1742a84d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x153876)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x19e13c25847) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439863) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x114a27)) (.fork (leaf 0x10f18d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1aa15422815) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce1dc33827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e470881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea2d44a835)) (.fork (leaf 0xe615c2a853) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba36c6689d)) (.fork (leaf 0xea1cc2a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2644b893) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b43584d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x176ee62a2)) (leaf 0x1da2b45582d)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61742d84b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2744888d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc5a839)) (.fork (leaf 0xb215422815) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e434839) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de33c6584f)) (.fork (leaf 0xee19c31827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b7)) (leaf 0x1762dc59833)) (.fork (leaf 0x1a214426849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19e334658c3)) (.fork (leaf 0xc217c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2022043f861) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15587a)) (leaf 0x1e22c456831)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0xee1cc31833) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae324638c3)) (.fork (leaf 0xba16c2a84d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x11218f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c66851)) (.fork (leaf 0xf61b43584b) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4e01c)) (.fork (leaf 0x1c22844e821) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc53897)) (.fork (leaf 0xb615c29843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021842c821) (leaf 0x128820))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21642b855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x11e23445883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11465df8a6f0f161e92227c3d107960a321e1c3dd078510d615888550fae1f42219cb5b168d10be15887d7100a1f42215c31f18620c62214c4fd09f20a6a20fc215178510365a58bca87df2ddc5e543df8f522efa1eaca7d15062f5a1e3c48b091a0a321e2c7ad177d0f0e1ea828c878304d409b829a877f121c242828c81272efc2a8809302090ef623e847b05190eee2b385750773273452b43b7888a112c14d43b5a0b241a2198c3311d710ece1988eb687630cc475a43af86623aca1d5c3311d610afe15f8dca87370afc6e44399857e371a1c4c2bf1b890e1e15f8dc2859b0b346de4385859a36ea1c1c2cd1b710e061668db686ff0b346da42cf859e367a1bec2cf1b390de61678d9a86ef0b3c6cc4375859e365a1b9c00b1b1d0dc616c8d3e86df0b6469e436d85b234ea1b5c2d91a710da61658d1c85a30b44686436385a2342a169c2d319fd0b6e1698cfc858f33bc16d82c719c10d8616d8cdc86b32ef439c4357977a1cda1aacbbd0e690d465dc872682eb2edc0ba434f8ada049a1a6cbbf008604121a4c48305190d1e157876513b21d621a2cecb1d9a0d0e1d78bc886633ab40008eae861b08445e142e1978601645e442df810e01f2032c41500ca107216acd15012a345a167cd9305623652166cdb11b660b263f78bc4858b36846098da2858737346e782c1838e2f0a15fcdbf056a3702071c78d01c62f1a0d3cd811afe35646078d5a8017002c6b78d7c80170b7c0d382d91a820b5c69982d51a460b4468982c305820b1416482cd057e002c83390651945002e0058cb0857f0afc65f42cd859a3322164c2c919ad0b161628ce685830b0467b42c3859e34120d3c2d905ae0b2c16882d31aaa355c6a18d451a7e34bc6988d251a3e343467f82e1058e0b0c66f8ce119b6333c0d38ccc85c333bc08f8ce885bf0b6416b82cb1ad635b46ac8d5b05ba354469f8d311a3a34545fc8d1685bb356c6ac8d43180e351216dc2db19960ab466642db8586333a16ccd35056634da16bc2cb05aa3482165c2d705b20b2c16382c319e233cc6758cdf19c2336c66781a519990b661698d0085af0b4468742d585aa0b4c1678d0285ab0b4468842d399f2000c67d42d19a0e0abc68442cf85820b2c67a42c1858a0b0467242c585920b1466a42c9859a0b2466342cd859a0b3c832906319410b3e0058cae859b0afc65e42cb85820b1c67142c1858a0b0466942c585920b1466242c985920b2c8319061193d0b2e0058cac85930afc65d42c785820b0c66842c1858a0b0466142c5858a0b1c830905f19390b1e0058caa858b0afc65c42c38582330416182c520ba416c64c42c58016329a161c2bf19690b0616082c320be417464d42c3801632a2160ccb7057f2eec659400b976e3292004c00918be002a15ec00918ba002a15dc00918b6002a15cc00918b2002a15bc00918a6002a003c0091872002a002c00517ce001a15ac00517ca001a159c00517c6001a001c00517c2001a000c00117be000a158c00117ba000a157c00117b6000a156c00117b2000a155cbbd17722f4a14dcbbb176e2f42148cbb9177a2f3a146cbb717762f32144c00b176a0022143c00b17660022142c00b175a0022141cba1001509fe5cf800a84fb2e7400542779716002a139ca93001509c6547800a84db2a34005426392b6001a130c957000d097e48f800284bb2474001425b922e000a12bc9130015092e488800a8493243c00542478ffe001a122c7fd000d090e3fd800684831fdc003423f8fea001a11cc7cf000508763bf8006841f1dec003420d8eae000a103c751000d08163a7800683ff1d3400341ef8e96001a0f6c749000d07a63a3800683cf1d1400341df8e1a000a0ecc70b0005074e384800283a31c1c00141cd8e0a000a0d4c7030005069e3808002834b1bfc00141a3800e1bf400241a1800e1bdc002419f800e1bd4002419d80061bc4000419b80061bbc000419980061bb4000419780061bac000419580061ba4000419380061b9c000419180121b94005418f80121b8c005418d8dae00220c5c6d10011061e3508008830b1a7c00441818d3a00220bfc699001105f6312800882f31884004416f8c3e00220b2c57d0011058e1e2800482c30f0c002415f878200120aec3bf0009056e1dc800482b30edc0024157871200020aac3870001054e1c2800082830e04000412586fa0002089c375001103f61b9800881f70dbc00440f986da002207ac36b001103c60d1800481df067c00240eb833a0012060c199000902fe0cb8004817b065400240bb82c2000205cc15f000102de0ae8000816b056c00040b382ae0002058c155000102be05f8004815b02f400240a981760012053c0b90009028e05b8004814302d4002409d8166001204cc0b1000901ee057800480f302b4002407780f6000203ac079000101ce03b800080df01d4000406d80e60002035c06f000901a6036800480cf01ac002406580d20012031c06700090186032800480bf018c002405d80c20012016c05d000900ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2f12377c83117811bb600089208d9f0aec5c642bd857a1b3a084c109177d1bae3d28bbe8dd31e9c5df46e791ae2f1a372c8d3178d0e2e000838a82cf0ac40b34581856e1602371c2b510011b86157807c8207040c5df410d821a2efa083c107177d042e0858bbe8dbf0ab40174217842e2f0a1e4c0050791084e1098bc283f707ec5e046dd83ea2f02038c00300e107c60f88bc08db707dc5e041f983f22f0236cc2b10fa10dee003837a887310e45e446d7904e2f0236ac82f17811b4e4148bc08da30af45cc444188822f2221bc43717911b365a58bca8d972d145e546c991b22f1a362cb4d17951ade5a38bca8cb7196c5e546ab86362f1a18ec31d178d10ae2158bc68d470abc3ac45b591aa2f1a2d9c8d1178d0de600486d886db16cc2da8bd485a70de41b68d891b0235fc351836d1b12069c6c58d6f1ae6357c1698d4301c63512351c13d177d0db66b7836c8a4b3db42928f6e83e707cc5e043e987c60fa414646a197962de442e847e8d3f037c06d828c8d3b2efc473876d07bd1a6e5288c8914ad10ee5e4843708760e74034829a8c4f189c676436d86da35da30bc61720591a6630b902a85ab0b5468c45ff8bfe34a234bcb1d15fd1a5601f806b082d1a468038b272011113678f844d1e4111e615784790bf11a3e72a889f1cad1a367b68a291edd1a2e72a88a51cad1a261b38571025114ce537853314a625ac1484685882a057420b467f92fe0f94529467d800a0a6a33dce9306ce3a4233bc88b178904165df81051806040a338c8e511a5197e20e8beb083102ce05980b10619194607086c10641086610c8bc28c870d9c5e1861500b20c32319c189178518b65df810d17d60422314cbc703760c9c18e449b8c1606c42f14459900a2034148443d971e1cb21b3c36717850dce133826505190dbe24d8bca86d306ec18b42dd978205cc19c81f285b310f45e442d7901e204414842cf855a1c3a0b9c1730fca2f02166c9d913aa0a42165c12b17fe04c2162c4fb09ee2f5215fcf1f08b23c82074ca5519222942005c2c50c520afc16682d11b5e0b3c1b7836900160b2c16b82d91b1e364416e83731a8a350c6c08d7f1a2a345c0748797177d0dce68e8d3106e6350c6bf81111a490dce69f8d2d1a7a354c6b38d6f1af10da61b48d4d06e6069c6b1436f86e6069c1b78d671af6002c6c8462985863762162cded1bd618a46ed82c51bb918a61688dab070a0e6c1bec2c31bad0b461be862906da35ec168836f1ad118a66c6836d1ade35da1b6c2d11aca358c16e82d3858e3522168c2c706d2353a163c36d0c5218b416882d30c4e0b1a316c2d51a3518a62ff8d2a8c4f33a402d8cea8c4b3a7c0038ea08c473b640028eda8c433b9c4bf8ee88c3f3e7c2b88f9c8c3b18747fe8b1b1ffd18765e08ffd0bea3ffa30bd0290b5e409a309d049057a412a1b8d0510012414a1b7c3691aa60dc42ff82d71a5d0da61b7861305aa0da2309c5ff1a590b0e6e682c3178e204c6e7460f8306087c10c460d9786088c303c04d083d0bc672a82f11cad180e5e58485004e2d122ffcd250156349a2fecd7f1b021eec3da82aa8bf3022403e44a188da0e4425e4215942e1282108cbc3042202fc10a45f787460f8c1c545e19796275c2d645d593be1d8c3ac45d39556320c556447f97962d146498b4a869311fc1a445d1815e029c15045cd8cbe2f2a2e3cbcb16ee2d122dec2e1069e2f222dbc82b17810b06160880b178d16be5ac8671179516b65aa8b4c8b5323c419e8bc08b4f17942f48bd48b471eac5df45a1978206c42cdcbc102e2087c0fc459587820a6c01e810e80b7016c5e14593819a034414645918b1e1634146457f8bce17ac5ea4187979210f45f88440830b00140c38185079115f61db84168af7089c5e1457991da23c45df85510aef024408245758f6e1ee45eb456995ae2b4c5688ad505561ec43d98bd68ac73f7c56c8fe08abb0edc21f4557978e0d6c0d6842a89b712e45ac866f1695130e4f7879114a1117e3b187a4806720ec41f8bd680632f0c5e484a70c16123421b821102b602fc14d402793de117a012c033178200c45df8061004a009c5e184c309b604c45e28bc7120a23b4404878b11a915064b282908a6727b44b28a528a5b1e144f78a528a4f23b44694525946228b4155450195b62b745eb44ff88762f2227ace091c3d139e3ad8462862f0c5c5e344df9786086c60b841e89bb185421e44db86b604c226bc7d90fa10ae680882b9202513567b684ff1edd1346237865c899b3d0c7aa44c99f520adc7d544a3a066128a261cbc317fe0184012802709862f1c262c35b0255130e018803317862efc5e088ed10122f14261890506b61e2c46a44c3804e00940308bff025513066268660896322545e244a9978e1e2c46b44a79792182c21d448b891640f2251c48b207512864f18a56893b2b4c5688bd68937198c615865886332f1c18c8c290629125e4048afe892b1f7c15544918cde197a247c78b14ad12365e1860b083d122e81b82bb207112264338865052111a64f58468890b218c43082908907202457f44758f0a1e92234c9e90521086e10d8bc288cf2f1c40488d888cb0c645e34315862a2f1a231c9ef10c61e143ac445f93da0a4221fc43f1791117642e8bca88b70aec351431f978e0d6c18f4457863e2f1a22ac65d1795) (ReplayFast.packedGroup 6 0x2f1444c8822910f0d6c0934883913a2f5a440cf651ef101fe03f86e090fb3aec1ca8ebc90f70abc14640d380ae034a1d3c3a70715081636982050da921de22c8afa90e71da47dd886b1f8e21b67eb8fe68a2f145c14d486b8efa187c245872b06fa128c1cd4869978e0cb42ab485391360aaa421c35d17a921067198e488daf20f436b483f8ec21a8a355cbc7062a306c35548378e260b3a41ac24704821bda418cbcb04a220be337865a905b0b24562482b91ca1fec46e482994c629c424e48278bda010420a46938d0e1a4c36548238fd61bda410cbc10d0a1e8c36e48138b6631d4373480b816a0a7a400c5a9064e1b9a3ffc1b705191ff62b280c90a751fee403880305211fe60b6818902cd1fde0b681ab02cd1e6e34f879a8feb200c26b47f38fc20aaa131caad04c62a9a3f8c9290dd91fbe472880911b91f962588c730de51f4e114822f08511f4656a8ad705551f3e0e281b117820b0429347c58c6a1f123e6cbc104461f2e01f81f48f932fec25d47c78cde1f162d786b68f7720245878b028aef2efc19c85768f732de45e247b787220e2a069c03501a606bc36f47b3979619bc12c85cc8f6319bc04484b48f5b087c11184288f5706b40d985b28f53162c2c4828c8f4f07c460c81f28f4b07ec3d1c21f04460a6a3d0c0e10f37159429d479997820ce43cbc16d03e51e365e58b550d6d1e0601b81c90dbd1dfe4be8a508e8305b414f473d89aa3de2083cbbf021a2fdc08343af9f6e3e541d747359ee23e0a393c3451ec51c8e7a48f628e3f3d247ae47119e4a3cea387cef91e1d189677c8f148c431894310470d9cb639c2385ce5b1ced0e1e1c38e448e1338bc722467b9c5e392a1bfc37f1c3d0b0e1618dfa8c4737846fd43ab858637d21c0cde11be90d8e1a287271ebd0d161a287231e950d161a2871f1e790d161a2867b1e4d0d161a286231e210d161a2836307020eac7614345868a3bea1b1c70706c61c4474447078d8e1c3c73946c78ce21c3472e4671870e1c2c7234387870e1c24718438786fe1c1c710437f86ea0e1c705437585860dfc6fb42df855e004c1de82de85870dd41618de2805f07145e381b1039619c45e0400f801e00341568055089e00ba30ec571150d139e157876f09cd185e59787408c272e4439e42f58d8e0bd2163c2c70e690b6e1638d7305b618746c34375858e0dd43098d7485730ae430b47298e52185a396c2b90e591df6394872c8ef73f747f647799fb63fb23bbcfdd1fd51da67ed8fea8ecf3ef47e647659f7a3f2a3afcf8d07651d667b58f7e8eaf3da47bf47559ed63df23a9cf691ef91d467a18f568e9f3c6c798474d9e3a3cc23a5cf1d1e651d261cc8f04866339f419847479cfe0cc23a2ce511ccd1d0e7298e688e7f389c71d47399c5238f2005c00b1c2d1cde0058e148e6b35cc1ba42c78e6a0b1c6a547359a8e35821b8d04106e10e6e81f8370870b4104822437da07e4112168c2d11bfd0d861688dfc80170b440058e0085a70d846f242d18e6a0df41cd838505a60b446d6473586c237a2398c3611bcd0dc68218370891740d42454617a04a185a396d0230c2d1a6681086988e57407c34c42b99ff60ae2394cff90571189e7fb86268c3f3fd431345ff9fe217fa1d9cf9b07650ec67cc83b089933e5c264861f1f4513262648fae8e4f3d1c391cf390e3f3c8c33dcf0d0c470d1477b43999d920e621c4cec707110e0e76283828c433b041c04345875618843118ebf068a3b3a311c6231db918863108eea86633a3c19843779d1a0dda1b5ce8b06d51896743836287571c441d586251d0a19ec74a46258c4a3a8a388ce6f0e1f3964386ce430e1738b4384ce1d0e0f381c1c3cdf306ff0b0c6ef43759b0a0b6a161c61d05860e1c1bf8da51b060dd2161c2c31ba118766b886139a8e357216accdb05a90ed666c82d486e30ed41b88613209d0dc61b89056876b0ed430e8613209918761b8905485730ae4807861d20090ae615c90188c4f189c806861d2005189e15c90168bff17fc805861d200117fe15c901487670ecc30f8fa6876713247d943b18762187c7d243b189923ec21d7c3af0c3e3e821d7c4c91f590e661cc83af068a3b5a1d7c6231dc90e663108ef287130e241cc83451da90e663118ee287131884778438387060e241a28ed28713188c77043838c423bba1c0c38107060d1476843838c463b7a1c0c6211dd90cc619883810cf63a721c0c6251d550dde1d983770cf63a6a1bbc6251d510dae1d8836b0cf63a621b5c6251d4d0d8e1d783630cf63a5a1b1c6251d490d861b0839905a636a41c143618586375216dc2db07120e041bb8da685b70b0c6e942d586d617fc16a836305b60d8431347058e46010c5df427396ae2d442d78b53053e2f5c04a8091177e0f1413987a48e070abc3af87588bef0abc3b38758810b21e443a8ac480fb0abc042807c8bab00042fb45ad855e175226bc2b109ad15d62d68bca8ad32b4456985750ad1118e1578462801300245d1470186ce241a37fc4ef188213c22fcc0d9055e0294238824f0bf11bf63c8884f068d1bee033805d0261198e2798bff09d90c6e5df87a718ce0f120fbcbc7062e307c18d41f5978207d460881f68cbb2f2c3318c310cb919863308bca8cb319645e546f98cc62f2a37bc89317891bd64478bc48de722445e246f1911a))) (q (q (ReplayFast.packedGroup 6 0x2dc5e3878b177e03e40168065178e1e2c5df879509f2043423383c106ce0b2c170406597822fa419b86db058a02fc11e8428805b2f1c3c58bbf01f21e5427c8191021a119c21483c106ce00b403240f581ea07045e140f582ce13dc5e384f901ea142c2ed860701d60b1421482331785142e5e3850b178913de0b68bc0805b00b41654191816e02c40c840f9816e02c45e380f911ca23ac0c8c94303f202fc21440f986820a7a07ac78b177e239447880f50f161e54478862c81eb03bc1e0406380be1afc5e386a50d6218c4324864f0b8216e407a8bc100c6059c27d84f7032205f430388130f161e545df813912ea03ac07c842900ba0b2a4bac21906a62f0a27bc4f709f6169a4b9c02d0851181e2ed87d31785176e1b3821882fb21745e2416991e223b4081803d177d05960b2817d17a905465e383671236204a031c0b10bb603d45e08bc710a2043421485e500c605a40a845db85420a7c07d85e505890aa65e38b43004e201c37241698f162efa0a8cb57178e214447282b10dca201c3dc8027169d04360bd8bc281eb04342f3816d058a0ccc15480f50c1904360b48167085205ec5e140658f161e5424c810c80bf170c02f4063858a05440328bc70f2a018a032cbc710260d9c5e1822f0c0d018e1628063009a2f0a031c2cb06a62f0a02fc6bf0c92193c4b986bd0d7e2f1c02f806311c22f040db806480c72f1c1588063012a02445df84510f161c8439286e517862f040d985da92e702445df8967085105a60b4842892e32ddc5a74065978216a403245db844607d2299c6e706ce086a24cc78b026e2efa032c16d1285018e4338b4301222efc3c5853280bf1afc324864f00ca25c42ed85cb0932127c35f86490c9e25cc35f8bc700be00fc031802d178223b44b7885d1789017e35f8bc7082601ac02f897511ea238436e497592de21745e2497392ce10a24b8c091177d25be2548367083d019624c849f083a01940b1829b12ce02445df4967978e1e2c4b3885d1789259e5e3895f178223b437282c11786258e0b5896182f6059a4afc1b702d2059c0bd8bc28ba317444aec08f0971256e095807b024d25663c980268f932de436544a188da0e443e484a092af29bc52a40ef853e03bc151413b8726107209cc13902762f521d4c46d07521eda4aacbc10fc62c6c36948d997821f8c58786d28f672f2c5bc8b448df32f2c37c858f0f66164237ccbcb0cde198437c825507791ece1de87b2896712cc62584b490e711bc435c66f096914762a985710a3a296a348cbc30306087c10b43b58d2223647da8f2f1e823ca443942d3876a37c45e18bc11bba22741698df91c191d7e348886a8e531a44394473191b21d7a1d7cfb511b20eba2ffc6910bfd132646c84c88d8f0ed4398462190fa18821c1c87d07050b561da82d50d8e39da1c4c87d07111d2643e874886c30ed41b04953876a0b4a161c2d5076a0b0a168c3b505a10d1616a887d076a0d147ae4387876a0b541c34671876a0b54338436385aa21f41da836287570b541da83aa8e0f0ed416a870692a30b541da86c71ce10dfe1da82d506fd0dd61da82d506e9069e1da82d5034d1cfe005873e8e73002c39c4727876a21f416a87268efb1a443be42b98d220ae2396c6910e59189e34886268c3f1a4430f47679f6a1d9a3b2cfb50ec90ec646c83b0876723647c783b2929f3ed47dc494b9f6a3eea4a4c7830f0e0a424a3cbbf026e00ec086494383e6018c0fc493d837e070c146493b978e0c74606845692732c145858bd6926b24342c08bd4925b042c5f481088ddf2f043778c6f0b6d248e1098c210435248672a82ef1cad142e42e84668a07140c2858bd4923f112c01e841a87a70f4c1ec828c923b2f2c42e8b7b0d951a4e349891b90ba2f120fbcbc7065207da16dcf4509aa0b6a48cc1730fc60a9a48bc7d11559245649882aa92272f0438a891191f61b4a487c2d5076a37c41bf478994d21e24529490d888e11245ea490b876e0e7c2204577977e01042a88576920f2f242268f2c9077380c44e883b178124162268f2891af122c39584a311ad23f616b8af891f32c4443b48f78c16186c4b488ef961a2c02470c8ed01222efa46ac343030d1cde5aa892b154d002e1da873711c237bc46d88d5001523861b0800a91b722746ed43b59b4205cc6d142d591b60b5438283b491b72f041da804505a923667c985531f21235e823837091ab0b4c16848d3967e2b12025c04b004a1b7a468c54b0aaa2f52467c1c5038e2bea434cbc7018e21a226ecbc9075a1372464cb79169d23161d084f90cc523066c0813d1afd09861308aca9177150c29d442f85221fb421748b980aa22de01a86de8093009402486de916b2f1c0e2831986b60c62459c3a5071522c601c86de9157026c03f426184c22b12439cf3f1ea63d94439445388a60a6a11ace03046a3812453ce551152395a451cdf107010b6e7a682c79ec23dd20d3c2c7034e0b6a1fdc08d0f450fe61fc83fb03e52286794889f9dfa3c4a41cce031072381244ece03044e3812287cf6d0a1e3dba3eecbc10fba20e436a48979f863f4a44ac37d0735224e7158e32912339544568e56911f09a422d423f8de608fc33b488d829e0dea1f0c3e707c20a32445c24d049e0a32439c7590e7a1d7c7c48765076221ca441c8971105222605588869047) (ReplayFast.packedGroup 6 0x2a9a4cccf6d0a1e265e0b1829a932b0a7c05182a492232f1471f868f1c92397a3c7cbc10e422442307c60f1785042e3c7810a9327088c0fe499194b631b4528498f92f61bb212bc90d04ad26365df80410672040a4c3c9e113ca0a42457c97b13c2294a321c9e50eea1a8a319c6330c851a2e72a8e570d1622bc5eb447b88f622ce1c883cb116525de7328e3f1c9125d63e88aca92cf2f2416c8c3d09fd257e5bb8574926f037436f48f58e2a0b3a474c8a711220aaa46ac9d711a729a4529482781b21c623dccbc1065a1b722e0c4191876105a11ec5c10b72107a11dc23b047a2f5238cc0a50dc103ee06180c5051900b607d802d0d7e18c432687188d2b1a1434a471983be2f1c38c857d17891a5634a829a8e33275c2a8809109711bde2a98a568bcb252c7e341b7978206dc3ca45a78c160c3226dc8e9162a1b42154c0910a1509de1c9829a84af17942d381390a9a157c2c041df96aa261207dc6490c621af412b864d0c9e18f435f802d01f62f1c42e8bc4835330ec25c40fb978e2efc3c582b112be03ec2a98a69097a259c154898e81f72f1c5df878b056206a45df882712be2f1c3c5897502ce0b2415888e711c623d447988ed053e02540ef863301f6278c01382770ad209fc26d427797822efc2d187190bda07ca0efcbc70f1625d40b382c9056216cc3dc86f7169e09dc013893703be29520d4c6e511aa009c4eb81a90dd6025425c8c3b096d0aa647687b905522d3a26dc4db11a5257e5e3878b1672257c5aa8bc70f16154c25e8967131e204c4bb8bc492bf294c07d8af70b6524de2b8867701562b441ea84ee81f72f1c3c58bc914a625fc247857112ea0d9c5e1895f01f523565e3878b1792294c4bf848f0ae225d43738bc306ce257c02c8030904f2f1c5df878b12ea209c373836711aa2ce45aa816b126e257c4bb8bc4926f0d9c5e18bbf0f160a6c49b848f14a615c44bf8bc900b200c246acbc7177e1e2c41382b1130e0aa446a49878afa2f124bbc901120620a24afc78b091e294c2b8898c926f154c1c984bc91ab05b45e0481b8f261e441484607824e300c094450b8aa6299425c425b978e1e4c3034257805a0ac435f8bc70c6218f4326825712b21e4c3c8825b0a1519fe42e85ad96f62d3a285c2b10522142c4bd86ec8a17253426dc3430cc5096e3c982b10f220a443c58bbf072a24ac4c44257805a1af435f86310c9218f4327864d126e261c5df8257072a264412d899284af261c5df82b10d7a24dc013802d0d7e18c4324863d0c9e19344ca8987177e1af449b802d0d7e18c4324863d0c9e193426d850b178e2efc41385db1676204c3728b5516a62d440b98aab1626206c4bb84b9012a1bac1e28bc514c6095c4818bd68a1705b45e044db92be136c0e08bc289b72f1c476850b0f722f240b382c90562009c5e38ac70686198c4a6848905222f0c0bd8bc50eea1a8c2d6809509b6154c52b867f11a9257e5e0895f131d26564c8899914d2294c52b89930562009c5e48bbf14d219fc5e38827132a265c5e34999978e0ac40138bbf179212f42a98a5314ae19fc4c98827132e265212dcbc7177e209c1588027072a2f241e7825b177e2f1c534892b1332295a12dc4bd0aa6294c52b825b133312244ca499792f612224cac571179212a41b3897293271ee40b38bc7132a0b2415880270c662b1c1a18bc50cc625344c98290932b21745e249938eea1a8c2d68095096d26460e08bc289db13bc61e84ec91ab2f242b882c909520d9c3198bc311e22b1c305829b02ba23524c7cbc1036e17b41c9829b0f9a2f0a4c6c97f11e1262625e8bf7096d261e4c382b1126e009c35f8bc70afa2f124c3c02d0c6219345aa8984926f00b435f86310c92193c326893716762cd44c38b55126d261e4c28bbf032e064c5e382d70a4e2f040b681b702ce0b245e483cf1786182c0c4817b158e0edc46a49858aa2024425c4983978e1fec2934937832e064c01686bf178e18f4327864d0c62192449b86bf178e21745e2493793062f043fd89370dc9181e0cb81930c0e2f1a49bc8ed177e238449b4983836e05b40b382c91306278c59f8985158e0d0c331498583122f0a4c1cb4f0f7126062b68bc892f3016425349778aa630ec3758095096d24de2a884bf097224dc2ed497583822f0a4b9cbc301f623c65e48bc300a2182c27f806b091923ae5aa85da904f23b40b68bc08fe3239c3b686ea8f2b2f042f684f68c0f23943fd86e48bb72aa46378aae8afb21745bc8b4e8a1718cc0b344f7808207ca24cc3cf0af900b60168bc90c162f0a233c94d0dd9018e2fd82c480bf2d5c5a7402d80c6017c35f86a50d6218c4324864f005902c63c58795093202c210bcbc3042e2fbc10c419182da0ce414f417d8f16042e5378a5281f7016401840f98aa2209a07ac9650fe102c65df803d0aa2042a032ca510efe0192016c02d03822f0a016c02d0162059c07a8167178e03e447288f101de10a40be881306ce176c02e80b281f32f1c40486e510ba2f1207ac16d178102de11d823d058902c65e380b101f2239407a40b1816e02c45e382a1053e030407d85a908520b1407a8bc1047a00fc36d40f9978e214405b80b109f22f040c888eb0dce0d9c5e187a302f61b6c4b9841e81eb2f1c40486e510ba2f12032c97b091100b65e380f5005a21745e2402d8162)) (q (ReplayFast.packedGroup 6 0x2aba0dec1bd0ffd1c163868620808b1c140228bc0970f2b542ed4b85885211bc25f4b7d977e02342a8892c96eb2d946b788c106e92dce5e4856d00b22da25b6c291130e1bb25b4cbc90c160f3c21b4915922a2d966a180cb1a892d8604a83de96bb119478b4b59812a0a7a5a6c84d109e0a425a5c3b705ca243248acd6f034d1746237866f011e174427e8c3b096d1b6640786d888c32b246438aca86d305cc5534147978e0c9c5e3825106d101a60a384610b0101860308069083114f629e891488c702ac2318bc496932efc09b8106968f13f404f86fe968b0dac72f8e74968311b41464b3d81e20a6a59dc46f16652cde2748c4b09d52cbe59786ca966b00fc05b81f4966710a446284ef013e0a6a502ca6914092cc625a80a7097928163b68a0486d72aec1b54621957618821bbcabb06ed1d1e55d874686632aec1984b2f98f61b12596c29b08520e4c25d4b2b81be014c36f43fb897a12e41c983fa8cd7199c3358a8e857b19ac15e4107977e00ec08345ad93c616b2594c06f00ee13a2593c0c105352c96279809d09d12c8678c890688672f2c4eb8432963f01644434b1b9796278c3654b1584b2121c052807c96271a347ac48939cc625dc347889296130164165477b8b5e2d5c14f466d9c0620f47024245840a091436a44538cda0af21d7cabb1f9e19ec72f8e7506d63bf47898f291e7e3d347b08f7513e20ec47eb877b0e121c34310870f0e221c7c1d78fc51fa63fa430f82b90916225425186990bfe158c7f242bf9e3e3c8415f845295fb0cf43754aef800a0aaa573c08b021d2b9604a86ea95c727e44f3812e95c30c9c4ca4adf979211045f882d895bb2f2430a8059086d18b65df81350c592b6e3f686d89587212c46445bb868216ec57f4ac188e61b2a55fc5f5161e2f0255eca4d17952aee741833d1d010b461688df11bf12ae679b84731e690d061a08bc8868f1e141a34ab58fc624cc55342398b5e2d5425c416397920e742798163087d0836106823905212ace21484f0954b29942a9850b02be12d24b5cbc111ca236241bc96b106d2a8e0de88b8953b2efc2a8804102092a4e07d82de943f02ac1a18a1f0ada13a2548cbc900b2159c21b4a8f844a08845ea4a8d89122d3a545c7630d452a1e5808c7715f12a167b28fd71ef228b42f24a819bba188c5e08e0d1c1e22746f7838091a70b344694a7f96f2212c5ab8b4e94f72e0c3438ac4924f249c16686ec94ef3dd47bb868d1eb21c7a0f6cbc10e3a07b23efc7df0da929d6152899501e20eda539c045059d299e170830c922f024414f41ed83da1bba48ac54517a923ae5aa87d1122e23ac3ef891494c33f943134a5f854a2fec1534a598852281a526c9d7129508ae11582330851291672a82eb1cad281e25d8bfb0979272e33a82bc937b25ec4be8484929f2f1c18b8c090639252e5aa876490ef2c3c43b47438e86393471f48ff940e282452848f192fa2bea43ec3290ecf094419043498022005c1a483a30ac213a23b2cbcb0d6e31fc36240638c12018a30dc96913950ece1d9861a87070ecc3b2436b86d60e0a1b0c3611c210b461688e128c37252c3b343b192963f221ccc3b11ee23e1a1c4c38910fa0e6478344c987123c0a232c3891e010ec6264894e81cf3e2c1d840e581ca039a1a0c61b17850cf619e8bc1068223fc5df40d790362f1c06b835b08c900c64788030928325044de4a3f9796094c3e449858b5e26120efc5af03bd25562f6895482a30d6c0a848b9818a22e23fcc1ab0ff1248e5e58b55168d1e061ee878085bf003416f442f833a10ba45bc053116d11ee2c4847a9093248c5e1481390921d743b786a29007204c5e347d7909a1f5c40186d8907720ec70246238d8e188a51dc77508c528e6158828c946f25f44bd8290935f2ddc362412f825e3024094458786b626ba2c2c5850b0e0a3251ac8510d6d28ce2c8838a94632d545e54a2f92662d9c5024a2d9f120ec2515c0570dbd28a62f982bc944f0cac1918bd4944b038406380cb07722efa073c0e70519288e5e0871511b128863ed86d8928b2b544a28ac6943b273c4a687349433243420e4a1384a20ca41514a118d822642501c42f052128062b3853a885f06640ca8847085d0ee653483b881c7036406e828c8197032c0718bbe825b04b45f7812e8e631cc43b248b7818a06bc45b49ff8bda24342e049fd82da0ef24fdca6914ad04c60968bf1026127e603c8099054518b65df808b0c5927de7ba89f1929e3e1426449eb91da2702019ce030066381211bce03046e3812262c059098927a605380af0545279e05080a90545168e5df83df18c2168a4eec80911da272446e49cb92fe10744868bc89393216c42c8290938f27fc5008aa6848b091415549c59b02050c6bf49c396c21b422d4cbc70b5227062da8c7d0dc926fe1ca86ec937b2494376473592561bb21d7c735075d26ee2b68059025d26e65e3897b12fa26cc14888590dc926de5ea8601044a107a4dacbc710b626c24d9c97b05ad15064b5854093631b9c1b38bc3135f016409449ad80b22f0a330cbcb0cb6313c33049ab978607142d349a9978e240447186e6934f203c57c49a5978207ec5f681f893472f1c2d98c6b0d9126864c3829112f629424cfc8490eea20fa4cec7850ec2212432141b5836a06e4146492d925a2efa4cdc7e3161e) (ReplayFast.packedGroup 6 0x2efc3c583db09022f245e08341079a0184129825504b204fc55f8b0115fe25ec16b8a8b01562ecc14683a3071618fc1a4413f978a096412a8253079a2fcc3c584810ac22f043e68317051a00041d1838b0c7e0d2459280ab15160b5c5ff859b187d01865e28bc907b603945e18bf30c3218045df878b090215845e08341185a2eec0308abf0be62fb45808aff12fa25ec4d989c9151602ac29e8333079a2f041108353134a049c094817102da148c34f8145027e0e32030c48101ca2f245e18c2d177618643008bc115722f241ed8bc301ca30b47df856304061204192859b0c0218647df8bc1062e1f3480e83cd1cd62fcc2408561068237c40b18ddd12a60b4439c8bdf1ab224545408bdd1c721d0c1988ef50e921134785874f178222741c084f51c6a25e473c837708ca3c5c7968bdb0ea225f44bd859b0f9a0f342b08fcf1eb23fbc33c8b831c7e392430d8bd102da21ec21f8445133201843a9870d1ade0e1a0b1c5cd02c619a414d861b164a2f441d1842302da0a54146841d0136148c3704325988237744a982d10e722f7c6ac891515022f7471c8743040639ac1988ef50e922f242268bc117862274072834115f237c41c084f51c6a25e473c837708ca1d341ed859b062e1f34616901d0ac60f345f986190c0215847e78f591fde19e45c18e3f1c920c945e8816d143211144cc8f0b00c23c5c7968bdb0ea21d4c3868d6f070d310633785cc987f058c14d453d879a14f4486841a95730ccc19d8ab8977719e433485cc95730f345dd4a1995721cd450c4ab9902221ec21f4a19868610fa192c3cd064921ee1a183a310f62aea30dc53d08a6186a29bc33b08a50c9629e845314310c5e1e68ab90072148c20a420397860f6c3288bc0831b22845f040e587b62f245e08bc7064e094449d8317031a14dc2918bc3064a080c47b8bc1064e12042b089a502e205b407283a3071630dc61cc3b7164a18ac33c8a29121930de20e8bed08352dc65858939093a2dc4565486d8cf22c92383c7070c410f6e1a08bc1172230dc57c897b12fa25a41ed8bbf0f162f2457f8bc3035a22746f88bc51cd62efc4e486e511ce30b480e89151bba0e0427a8a8117ba38d4715867b1e16113477a895305a21ce45ef8e390e860cc43a4874f12f239e41bb84651e2e3cb45ed8751157e3f3c7ac8fef0ac613543a98fbf0e1a1c2471f475f81b60294093470d9e163d647308e7506d622845f08f530e1a3d947bc838301ce1c463b485e510da1d7a386c44d1dea3d6461a87110e1e188429f870d083a291449083b6986f2f045e381ad1785194619382510ca10c665e380e1063130d67a78f6109aa3dd2619c3370db90aee15d8a8e985f1fb4510412d813e04b23c0c053018a1e025adc6130e5d17562ea828c95872d6c561400f806e003a616cb550af90356240854701aa14ea614c33f0ab2114a613ca6512d22972610c933161a2d9c5534c1d8e1e1c4260dc4810a8e1e8260bc95b053530565e3880910a21b92609c251181f28fc5e24c0d96f22aea605c4810a8e1ff2603c2510dc930161a5832306392fde42d8bf698072f1c40486e498030ac451b4bff864e16a25fec1ff07bd22867858bc91dea11344504bf994d21baa5fbc775151519461ad865097eb101c0fa4bf1812a1db41504bef8c4e235a44ac2b90d322252284c50f0a120a6a475cb0f11d514267b685091edd2f3e12a8bce920b3c2c5e48eff1e262412530cfe71fa6298446b4beb82da0a323ffc9310ffd2f9e5e1860b17912f9619e88ed175d2f8e72a82eb1cad2f3e0b68166905f2f2c23b882e979b0acc1554b95876e108c5924325864a2f1a5b2c02517992aee5e78290933f1e144cf4325864a0d2c18e4ab980721b7c213841880c335fc4e280610535225624584a3112917561df85d48e571cac251490f867a0c9c37243af972a2ae41d743b595722e541da485f90be2d94487475f972a1d7a388cab90e210b565b2885f05a91d4655c8750899b2ae426642c396ca0b0a1a2cab916ca217c55d8344870f2d9442f83868ce32d9442f867086c72ae442f8b6515760d8a1d5cb6507551c1e5b2885f0e0d25465b2885f12a10dfe5b2885f06fd0dd65b28374834f2d940d344f590be13d239fc85f0e7d002e42f800b1c4e38f2393cab910be2d9455d872689172e5424544a3972a128a5f0cab91e7d2f7e42f8e2497bb217c7114bdb95723d025eccbc30c162f225e9c045104a07ca5e8c333044207e25e7c7ed15892f3602386de977714f450c48539132214a5dcca69176f1e2c5294bb58072003a5d9c03901be003a595c03916552ec63c588dc91af2e5439688d6975f2f040b889a501e20a925d6c5af012212ca5d5c17315512ea67308e2b0e112e9e048877a974b11bc5604ba3961e202457d44f7957e2c3c27b8bc08f1b2f2c4eb878c9743217c5b283ab09ea236c1bf42e785ce2f52385c70b06d528d65e58b5714692e7e6218412871b0a6c1db838d08352e765878afe897711cc4eb84ba97372c3457d4b99908a1fba5cbc56b06f12e565e2902f170640c239cc85f1c4a1ce24bcce4f12ed1f4e4bc8bc885df0d9c18386e684571f4c11582c485d70bbc175829a97271b043724b9183662f0a42fce191c36094e1298bc710be2f125c7c3a305192e3601f844b0b812e2e2f28fd69713011420a47ff95aa)))) (q (q (ReplayFast.packedGroup 6 0xec0fd45459cf20dda11dcbc104761f2c28445378aa60752294c84511ce1b9a283c6a70a8a14da274c2d715fd1346592848780d6265a212ce0d17b907560ea841480c32f2403086151785108e222813a8843252c5e543498cd21992177c48709d1082633784d083b73ca45f0418180821ee2030c06103010756210841283032af45e2414f8ede1c0a09fce5f10f5040e1c084f481cb095412c828c80c301841a0896911dd035e04c80af09d9033e2b8852914b501865e0834101ae2e440728bc101ae2e44067806100822f2419c834115fe2afc6148419084a2f0c30c8209183206ac0d781f1077e05c40ea83b70cf22d2c446890c81af033c5e0806100822f2450c83411786186430080d712fe10841e88b01157e1e640fa8c2908260efc22782210a9a09645e28bd5185a2eea06bc061019e302c50c834100c22f240678bc11786186409f88ab157e2bfc58089b3055e203c19c897b01ae25f45f980411332040c5e081db1131040e0fd817102da0efc1468145074610fc20283b71872022c5928bc505ca053c31f862b1392040c087837b0546239c177413f80c22f0c45b8bc081cb25fc57c40cf978201840208341019e2e4457c8aff12fe2afc2a88414819f062c5e0806100822f2419c83411786180455c80cf12fe10b4210843116022afc2cd879903ea1f3420983bf089e08842ac854d17aa04fc43680e50a0e0d22067cab9179206040308bc903162f0c55c88ab157e2e545e48bf303162f0402083390902151c2b086a7186e080c211844710da07ec0b8816d076e033c31c4b9594320d045e08aff101e2c0455c806117922f0c5f98041067225ec4d9881b055e266431c816d1131060612a864b030122ae5e080410f3207d420a8419077e15642a68423088a109443640cf819e22aa436c7a310da2a3a55ccbc907a201845e188b7178118e61018bc917820a341df8145074618e421f8b250f460edc0b881fa94332f040308869178526662b8842514ae154c61b489997922f0419c89a5043e19bc44c49238f0a234a11dcf6d1ede14242868505047524161ce86629163247c14d48a1888a0f2244cc0910aa2247c5c244e9814a13a243dcf131cea0dac77e46e38fd62b5c3f088990dc51ce61508c1105451c360b683088d3313d471a441189ea1c22207c411081e1b72323c5ff09471a642514575978e1b045e58b790ae9186e77f8f128a5f3ca45f08f4c883b24145f0430997820c9c0d689a484072f241ce8445087d01861848bc104062efc030852f177229a43c58a570ae22f145e18f81185a1074193896912fe11bc1288bc1035a0d6c1908bc917e62eec30d89a502e205b4071814502a610fc1db809f0c5e161a20ec9691e162f2471f8bc51782227448a8a8117ba3774735841d1be22f841c088a109ea11fa317c0ad09e1186e30c8bc10c3617cc2a784528c3708844868a8f0a9230da184cddd122a2a045ee8bc51c7e2efc030852f177225a47858bc91782080c5e18a690f16295c44e8f81061239ac6f8838109ea38d42138e7506d622845f0841d9bba254c168873917be24545408bdd1c721d0c72688930e8e25a477a8749089a1d3c7358e7906ee119478b8f2d17b61d447e78fef0ac630b480e8fbf083914f65f1800511d10c264be897b13922f245f9857106820c4c1848bc1035a25fc458832712f62f243c58b1f12b602ac0528a8b05ae28dc57f82b1157e0a342cd83b7087e0efc0a981448a5f2f045e1820300c22efc5348bc7064e14bc4b485348a5f2f045e18bc7064e080c0308bbf14d214d40308bc3178a3f3c7f7856307b6407448a8a8117ba2f146ee895305a22f7c71c8e3f1c9a224c7368e7906ee3bd423287390e861d1c1c48bc1113a3e045e48f0b089a1d3c78b8f2d17b61d4429784f51c6a109c73a836b11422f847df841c8a6b294c06585568a5f24546ee8df107010ed67ac8e4d112639e41bb84651c92397c3a68f171cea3cb41b58bdb1dfa1d4478983b48a4338d421344a5800a17f223fc36b1c6a39d4213ce3f122239245d4441d9eb23d4c0eb43db96f226f45aa8b4e871b39d41b5434985360edc1e4432589ea38d4724408181021b8218bc3a309d107560ea8171172a1062105c03f08961062101cbc3179601845df8203177225f44bd84891245080e5e58bbf17822f1c1938c0f035a05940b18bc483af3d943ac873d0e6205e651687690bca3f5c7f3861f11ad059646a80cb063d058e5e58b79137a11fa030c34100c225a4477409b829a2f52030c16300c214bc29085290a6a14e45e083170d4e026c5df8bc30a6a14bc1a08b9115f22f240d581af0302082c104897b12fa1e2c290852915fe2afc20e8415084607540eb81af03562f144e48b9311ce1d7c14681450c5e18e414f84a509e5026e61b8bc31792109c04d88b10405026e5e08c3702f22efc3c5818b14d20d04211842711622f1404d8abf16022bfc4be897b1366272454580ab09d2049c278867906a6059204dcbc1186e111c5df8415008a026c1db81710b362f4419e8bd50dd619a41748bf0862f1a845e2420384aa060204dcbc1164a18e433c8145121a2f440b6828d0102026c370418184b2191c0a2828c82c701845e386c102c501860308163957a2f12030c34100c225a4477414587460e2a09fc503013613c2072c679030213ca030cbc301ca) (q (ReplayFast.packedGroup 6 0x27344ea89d9203a0b5c5e4861517e63f3c57c8c810ac621ec4bf897d146e38ac57f8ef5041627243f68adb1c661d240b98a991f7e2b2c5648b83068615b41018b2517c61e8c1da83091cd51f963f28bc499132a3c0fa4c8793d20a6a642c7ed1595320e5e5885d16f21b325bacbbf1ab62dd2640c7b9146e2be263fcf2d0ea131de382868f0f0531ae3c1838718ed25de63f85cf1fde39b45e38bc1178622746ee895305a2002c5ec89cd13ae3d645e5901d1be21b0448a8df91f02040c2128e350a4238e47278977071a0ddc3a184c907123efc5e48f0b0c2a113478b8fcf0e9a3cb42b1875111ee075c77a8c6a98ff2f644eb8bcb17862f045e381ad06b62ed263bc68f0e0931d610f89a4830306045e04c6f946e2be24c5c93313151e565e083390f29302e1eb8c0a88330f4420c4c6d8c56075a635cefd0c572f24785844d0c5523a65e383271116253a1c2c8e900062f8a1b8c38506e131a64738bb098cf0dcc6074201978208043fb4c6586ee0e22631cf7501cd08060b6820103f1303e0638c0e98c311bc41848a7914e17f262fc0c9140131762648f1698b700ec0fa4c599eee039a16fc58d0b1e164407d80a505bd31562c885d4917322e43fa828c896331a42584c5381ea0a42628c69f140131365aa857c98131f6c5534147978e06ec0a38c091769312e2d78b550cc12f6e128849097b32f645ed4c499256119a316c0cb0c593116422885310e10e6e5aa857c86fb0df41cd43b597923c2c22683b4988300e42c84c3f8fea1e042c84c3984a20c9c44cc0e31131124623784908b5b2d542d64c3392220e32617cc550cb530b61e68a00983706e423d8372981f0cb40d6889897fb069c1c04bf79e2e2fd67968bce8fcf19bc04882a28fab21643ea87e70db12fc60d68bb497b7058c5ed4651835a19425e9c5cf17a52f7e23782c509dd2f76027807083af2f440eb4b4b9ece3de23c1ce2b1c7e0752171cb4b05c62432178c78317ed0b9e72a8e5705e20b9a5edcbc90c2a2f0a5e9cbc902c618545e14a9396f62d3a493c9bd0b590fee2a883fa8027004c00a8a92924725940ce89268e8f064c49143898e8e0e22198c33107111d263a3874889170cc43a4438589160e121bec48b06f91d465ed875097a32f6c7a94bcf97b63d421b0c36117bd0b461688bde86ef39ec1bb4bbd9c1e2f725ddcb831789095e2f4825690eb21d45e34b2b8d82306a294c529178d2c565dd8bca841308245e54ae38a522f1a53ccbd1178117d62fa8bd2949b2f242b8805909fd22ae5268bca8a0f17cc283400f818a003a3fac0c3162916ee55f85ba8e6721643f687f482eb05cc0ba435780b60d5a1aac05b177a1cca106c05b06a907660ec820c837306e44554a25979e0a323f4cad70fd211820b1c163068225a4477438b872e0e2a4e1c3c10255254619e832d0dc90f661ec8b2a8c432f040d587988bef036c040c097010114de53c89c283e306bc0d5828c83ab2544310416397820d045e48a25008207c42a381d5157e2c045278bc1144a01045e481f10a8e07540b18abf00c22f0419c83411602151c0208aff13662f144be897b13922b8c3ba85f7020907c65e48a251786058c03085370f221e2c0658bc100820d045f8897f13662ea432f8445067218b41db87a303e114de5128bc51792058c5e080410a6e0ce4030834115c6024454e41f182e207c25f8caf9143b287416b4ae397ee2b8a29bc3410a6d2b8e4d98ae297d33c5c7964a25977e058c3c5834117d2018450e8af914492cae0d78b2a97d32efc0b1878b178a2efc0b1806106822fa4571cae315fd2fa65df8bf713652f8647988e3093905e63988f7902f12b8e4be897b0f162fdc4e48a3715b61fb454c8460944b2efc0b1806105ae2fdc5e2499f880a2fd2386c70d17810dae72f870a85ab0b541b547f18fe22efa484c95b076d15d610e83c48a6b2c344998aa687b7185c4844163978a2f0c5e08bc7035a058c2ba831882cb2f241db829b072e10fa0b1cbc317822f144cf8163177e21a455e4163978e0c9c0d6816314d22f1c19383db0a69058e0b18a3f02c9267e5e08bcb178621a45e18bc706b62f2c5e081ad176a2f0c5e38061177e29a45e58bc1068230c45e48bf3133e0c9c2ab8535019628944bf83bb064e0d6c0d68a1b04060b2410d87a30cde2b8a4cfcbc71796267c1938556933f2f145df899f14d22e045e380cb144a22bc529897d142e2aea5dacbc7064e094418e47119f9e3efc2b18710976713d433d4a0596ce281244ac5e51f863f5c7e98fe71fca187c2ff889497532afc2dd4b6f96de24e25cac3cb0289286e50d8a1715890b1e16380e696932d242144ab983f22fa436d42d385a62f72540ca8117b928667958be093330d9c36440d58d8203524cbc791146d134626884f2929736040a48d7e85df15b417749238332248a455c0dd176922661ad8320860b0c142d9488d844601c243ac78b0a51026e0a5809a84c3214c43c887504c121ee5868afe8e33021c38c4847867a26923f9c7f30ba514de5808a53157e14da20cc03908311f2e1108c3287630ec47eb40d58ac20f3406a435980b60d623dcc847185d1dbe77a8bc91e16113460e46a797fa1baa31cc67908a9040e6ee8bc1178637c444e81028c573c4c0ed450d94ca25a452945059eda3dbc282850d17a9156615a829a8a9b) (ReplayFast.packedGroup 6 0x28ae49e8a2a835306a425b4c93815e06a463e45378d8e2f0c6f88df90a6d32467198bc51c9e224a4abc96912ad18be00f8019013e10a4277412f813e18bc0974c8d813a04bc05680a1096d027603c809d096d322e5df876d14d20f7a63ec0af014612da5cec2c11739313630c8bc885ef0cf412982f70dc9311e1d68b24987f27144a5829a980f24543638df9084a14823e5c7cb1781235e30f88d697cf0b5c4e04ab98e422c644194aa38a86317a427c84f0d452a665878afa944f2f9c1bb412d826a04b20eace4103a927d616a868f0e151c0e55c8bc0841f083c38149998ee21a8a4b0cbc90872311c21f49379796009c35b42359c0638145e1823518f9049e05581268f932f2c42e87c88fbb217436545c79796278c2e347cf97962ddc58d476b88e613e44c445e9885226220fbc25303ed17665e586bf1061168e5df809106722a7229dcd5b177e35bc460878285ab24543638df9084a0e0427a85211c560b5471f4125879e0492098c3c10536025c098415b82b61f4a26cc88713e9134e3ee841e892b016426289990255124e27f815b82b610da0c5c8ed03150dbe3c587ce852b0d0c21b422986ce124a092c125191504e64988b86824b2f140928bbf02721afc3c588ed10122702103c445191904e65e28125177e1e2c4768409040e163c2c6856d00b220242ec89c10fa6038c2238b1f0272134a103c60b024a2efc02c856d081229a43c588ed10122c3c5fb836f052a081c4e085e9189619841ad84950cd230a4159876b12ee1f4c101890d0536168c19187b50451134e2b6860b10120a544e087d3162a0d6c44c84491852289a204c9d718990cd6266875286371d8c2d1429584a6301a092c125178904e626c84d316d104960928781056e30fc3fa85d50382095409c8125187e1fd43c085d50562206c4958b7306860c6a09cc2950d6215b461f82b700b22a8c3e981390a7621742378638852b07042b680590c1620242f187d3126e16a440185b510ba23b4330840901160a544b083b6827311242b68059121a04e419a835304522a643034c8f876e0a6c1ce844297070d0c5634aa38d4a2e0a171c44508960b8a41ac39f088a110a29dc80306ce14ea258caa30519091e12384b11069210e4ad803086970d2c42142e385d20b8a646c39d08811026202840902092ad65b38ab48faf1fb43eb44958fa22ab43ff8494848b09145564c8b91562f12219cbcb10a210ca55acb19156904965e28c8b024910864768948824b04942104c8b824a275c5e5494992921b9263ec22d053531ce02884fe93a32c3c55341799dfa2c8478c8bcf0e963d943a8875902f1257e5e589d112bd27d64cc812692c702e41f4493786ce14ee29d803091470d0c376485985360edc02884428f370714364453b813e181a0e4c1c90a75124e164830c85db239436442e985da0ba414d41258926049212bc2550ff104961e78257024a23b43c586bf101216d43728c7d1789049612b81248a6f228c256c8db084904965df8bc50fea1e0462b86bf00b20e543058b7312ce0d0c09283fd08021ccc14688090382095418d85a9020a022c4b183b686371e4c3c8881b059a28dc376422985c608a44864257879e095c256879b0c1601640a0839512ce10045e28c3f0b1e1ccc3c588ed0bb224dc4768b0f0a6e1e2c53489d9059a28dc38a87bb06361bac591856910b124de5dc8a37055e216c1468937180521664fa85da8f3705042c780590c161e6c1fe8966840f1c7418d82070ddd12b612b8bbf0f021fd42c84257879e095c47680590c162f143c5836f07fe259a1b7c8090bc607144e0425790b2095c32d84ac84af2efc42c836f00b2182c33c86830ada1fd43c08b73024a1384263828d0c0e07041a982570bc51bc637886f518fa2f1216cc15902ba0b62636c68317a93116382876e98531a0c5cb465b84aa09641f444ad895a124c32d4b4d91ca2d343724bf78bda126a5c1c5e91851228e31188a317792dfe3ec8aa6845308a41bd49c38422270a15bc6bf018e0ada2d6c85d0b592d6e0ac815d15bd2a6604f83b693b71e04146497780a2112c4b3485993ae31345e2453b83820a32173c5610a750ade0e2835b10f9097e473818b8f161b92030cddd12a60b440058bc106822f1471f8bc3113a25dc030818b13b62e0c12f8e2b1c6e39343a18bf71f02275c4e689d9179640747ac8bc90c1618543008fef16b63f3c4b489b310b23c2c77a8adb15fe11346f88df9084a224c3a4874f1f7e158c54c8c8516fe31141bb84651e2e0b9c5858b05071a39ac354891502061c2415b870a85cf3cb477e875118d90ade17382b70d153116290891502052fde4ed8a4b17052f9e081852097a7397c1bb45cf82e20a6a175c8a915de0baa12fc9db13b22e0c2e7834112ee097c16b8c811789173e2e780609707276c1a0897717862f2430589a716b727544ec82d718dd0a6655f8b0084f30a6413c84548c7319a431c4ac9959a31cc56449db97a6018603089cd17b123f62328bf684172d6c1ac406197ce082c1a0897700c223f455f89d913662bfa47ecbe704162afc1a08b008417082c5ec8a4b068225dc5f38bd913aa276447e47e1833e1f8462243b593aa276416b8af884172f045e1889d1bba24543118425178a38fc4a982d11c723934449800b0e862f644ed8be71fde0d044bb8f8113ae))) (q (q (ReplayFast.packedGroup 6 0x16d62da8c790b65245e60c8212914f023c413c4fd09711f96164830c8ed72c3c0208bc08e4b021c41346fb81961e2c2bb46df9792185402c8c9d15b9197e5988487097919365e5862f93c624722f3c47313ae281a2eaca330519172e3e48bc48b7f15b409445b98aa200f459645ad8fc62d5c556450b868610da207c3b705c6023c39c4397978a220c42287e486d313547bc42a98b5e19bc3664187979215c40c38bf3087d0a06001897484ef15c42b28a54847b0d9c1ad8bc71236268a0dec809178102a6054829d01e20304424415d865219bc128891682b3094433780ee8243084420f86fb0535033e4948466816f31ac453870480bf2f2c4258b790819014e5e48b5b088a197a016cc070719004e0098b791789004e0098bc5177e02442a88631005a193435f8bc710ba2d3c5aa84b50722014c5e1405590a2017a027cadf09fe013c02a829b072e0a32009c6bf00262f1c42e8bc480271afc0098bc1178e20240c540a9817a03ac42440538c9a18c40488781195a06a2016c6bf178e004c5e08b4313da27bc3fd818b177e275c3268631178602442a881a909660e443c08cac804b2f1c14d80a901322f1442e89b08027009401680b70d7a1afc5e3878b004a25fc46a85cb0bbe17b4009864d0c62193c39c81a9192613e45e181070c1a05443e6402d8112023c01683c2804b1afc5e386bd016e1e2c00986310c9e1a9435880250e72014c4eb8a6914ae2f242b882e30fa62f0a029c0cf0c9e18c400980250e72014c35f8bc70d7a02dc3c5864d0d4a1ac425a855302422f1c3c589ed13de2d0c16b86e48243295c5e4857105c61f4c5e140cf8c9e18c400980250e72177c35f8bc70d7a02dc2f6864d0d4a1ac44768be5019e2f1c3c589d714d2295c5e4857105c61f4c5e140cf83522cd4214402580a61afc01285ed0baa0224047802d051a00e42e084150aa6033c2228bc8819f04845e240538bbe02dc2ea86bf019e0e4c044808f005a0a342f68039011e2f1c3c58bc300a61e8c5e4848d02a207d2067c0130c62193c35286b10e72033c1718bc8819f033c01f864f0c62004c39c85df016e193431e86bf0d7a2f245e3878b02b2182c5e141599786056406b8c93149a0ee20acc10716b504865e3885d15fa2f22083cbc305361e8c0608216819f00942f685c0816f2efc05b80130c62193c016808b032102de5df85d5016e2efc3c08bc2816f1fd414640af811e324c39c40638aa610a40d484bd011e09da023c9950f4500964b480130d7a1afc5e3802502fa2efc2ea864d0c6218f43278091008e018c00986bd0d7e2f1c0be8bbf01220ce4065864f0c6203bc5a440638a16033c0318091019606445e484b101022f144a385ad131205640ae896100b22f0a031c6630c5e2f144a3840902b22622023c64f0c62004c35e86bf178e00940be8bbf0672024407787e70c9a294c1548aa5015e041a012c9e30c9a18f401284f90cc60e745e440258c7a1af44eb864d13c60da41ca876b14de1afc5e3878b14aa15c4317802d13de2d0c4f6898300261754318864f0d4a009419e8339182220041b38bc303621e8c0238bc30f4606c41998281096e018c3068b26808f1ce404a80890dd60a343928053047a1b6a012c63d0d7a19344f18369072a1dac53786bf178e1e2c52a85710c5e27bc5a189ed1306004c2ea86310c9e02dc04481bd081e18f432689e30c5e00b42ea8089051a06f44f786bf178e1e2c5a189ed13061a943588025008e04841118bc2824307d42f385bf0dbe2f0c11e835302422f7a207c29b02e20a945e180c101e216e42d040b78d7a275c4f18369072a1dac4f786bf178e1e2c5a189ed0c7a19345378a550ae218bc00986310c9e1a9435880ef10e612dc14d80b7081e06c45e1440f8d7e2f1c3c58983081d2c9e59382168b7316e410b476b93ae004c32686310c9e2efc19c80910fce1dac0778c7d020d0da65e48b0d0c7a19344f1856d0c5e00b459c8b4313de27b400985d50c62193c35f8bc706d232cc5df878b130632d45e3878b13de27b416b890e996b17b414f8089037a0a3401c81f298b7316c14d4cb38672245a0c1cbc30f460a6c0c182168027004c5e445cf8f9a173c53c47198f9a0a6a051c0a3192512a65df821f0f460f04046892c8027004c5e1410787821754016829b01f6041a009c719002612a2658c7ad07f5004e2b680128e331afc5e3885112e112c61f484b080271754326863d0c9e18bc009802d07d21c62254c6bf178e2144326863d0d7a2efc12f84a913da27bc16b44a9978e214447384a906ce2f0c0d8825f079e2bdc5ab8b4f132215c402c8b770c5e00c2657c02714fd056e1b3815b138501fe04b807e995b193c00984fd1959004e05280128e3303ec45b8719051932b6016828c995705cc3f181f892e32d5c4f1897099532f1c46f89010dcd17561c880170022005462b85d517912bf60478bc701222efc3c58095178606c43d1860b00b22bf4470896e95fb1e8c0d885ed0f9a07d414d804515fa1682653c2c90de9251e3c580cb177e0ce40778947053532965f08ac699470e4c5c249db8fea276a650c33d11ca239c54e8bc0993f2f241a082e1086e3276621843899372f2c34387a90cb92dfe5bf8a36828b113c0a244ef811e27a425f40ad835a2f0a053c0a700f213ba03dc0ad00f613ba64cc28d089e) (ReplayFast.packedGroup 6 0x3040788218999f2afc3b58414999b0244337812097d32c2c4798a7116a61b4215fcbc91e160afc5f44865979621943e74ccb9796219c2e3470191c62f843804cc995f20d041864c71955e31c455547018e022bfa13fc27f108a2f12662cefd1989330652a8c9514a509fe13f80c7177d0aee4b48b0d15f509fe5e2809701b203743d48591061e0c1c4ce8cc7146e09fc2b88c9519820b5c000894d08ce038c05d8a6715922a5c580427f8196239c5e1899d012e036406e859101c20c4c1878307060228dc4d08a551022288c478855314c629c46348c81157e2c1413f890106820b845e48cc1057a2f5c20f855f0ae60aea663c80f0f7128e651b81651471197e335865e94430e4c61b47e58fca288204bc0971795299e1a08a66998b18ac7a642d5913a0b52661cbc9079a272a660c0d9061e0c1c57c834105c20c3405d80e30056054c21b402b82aa00ac1464cbf885206a25c1c2c91706327a65ecb190fc61e3a612cb11184932ee53780cb1972325452a417d804e05f265cc969021512964e28839094a08d265bc0950c862f1265ac94d158d32c607580bd043132b63d1841e993b2f0c111805095cb2b9414f4993807e264a649cbc3121e20245e04b4392fa0b3a1b7c1c506de2f1a59fc34112cd10161e789ed13de324c5e084591686062c2b689d7167e11cc0098bc30c1608f40e285e312e61f4c1548405114d324e6498bc2992f17b41e78b8c9927004c4874527978e20242934827811a209a644c969173531f665886dc95530e543e88aa898f724540814c79978217b410f81f488370e4c20d43db9fae0f6a0bccf4509aa05e22aac555096931b65e187ad043114ae2958bc0828f2f1c35f8146987316c47e74c2f97820c9c3d3497392e62f22612c96918210346068803712ed08665e1821917e6086a608c80915f52fde5fb8c0792f62c025fbc45915fd0bb642282ec979b20e45e6823497df0dcc3324be793da27bc013845911e12f9635a8c2896fb2efc09a8b7c83032f040d681808a4b1494001850e929325245e34bdb978206c43ca4bb797762dec26048c5930e033a423c09102b11b86343846f1189025e5ab88468107020c04b86e087db0fb445b4b3597960dcc59a4b8996f21b325b7c5af0c621b325a6cbc90ada0eb456e42638fc62c3c1314109977e0ca4084490b92160a6a5a4c125121e2f0237bc53f0ded1d8e5bb876318f61b2a59ec2c913552ce64f88a2b89aa3dd21f2c6bd07ca28aa2dac36706b616d2466c091053e2e9c33786c488af032c4668456966b2f2c61785cc965b0c2c18082a2954716bc5a74a9397761a1c5624a4197821fec3694767864e1d9a515c4771545274e33c8c6c93831b943738bc306ce016418682c103662f02448c891178926d61e78b88934712f44c485530a7e2edc5df498f81f6038c12f8bbe86c30d8470182d112a637746ed8c251c090d4602283508e33239c38c404f809e2f22291c9b30a45173e2e78bc0823306b461c4115822a04624bbc01114550dfe4738be4805b0dfc016492397ce2f1a210c421178d1f860d187e08737275c1cd424793c62a4a120c241048d081e1038bc88317062c5e346398c722f2a12fc25f178d243e1e78bf6853317b414c48ad92ee2f2232ccbdb179512462488bca8c5b1e2c31644c19796130432c484797961b3464b86b68b6b16d45e3450b92fe142a03fc0c300fd049e1b38126852b15c414a43e793822f1a069c3e701a50bae45682ea85e3274c178482f832e248a3fbc9ed131d143e2878f6c8f33023c0d44763935e2f2a39cc01d003208d2298c023003e08d2295c0410f31148e40882d7101e0b3439a44f9872613e4503428193de20fa03ac3cd179100960128a4b12fa25ec0708bcb178e122403a414597962de4301407597961b2c5bc8bc4804b2f140708bc7177e268c5e08a41149614ac4bf80cb12fa25ec5e489c9178600945e4853100ea095434f8391028900960128b35167a239c41f87610fee02ac02c817b040626d2012c0cb178a03845e1897b178e25f44e48bc9165a19bc5df89a3178214c45208a4b0a7214ac291897f0cca20bc5dd8b3509ce016459c87f902da06ac3fb82c902f6211c33780950ec60a7c39c8393067a243c0128af10501211e35180ab114e080c3d188471369287e50f8ac4967b2f2459a8b398a621a7c157839102892cd65e48531146e0ac406d869f072205124ccc75b133100a6014828c936b0f7c4da814902860a6a596cb2d01c22f1c29c80df178a10242f54b2d8a622f2400b8015072205123d3c7a71781246e5e48bc1035a258422383ff080232223b1c0950ec6246a593c2c5140d1f763ee8bca95fb2d345e349a3934603845e349a38196202407089a317892a961a08afe94c3054c05d828c94670d0427f49cb876e25824d1cbc7138223b40648bbe9307086402e8b3c92c32f2421f8bf3088120f65e4897f17ed1c065b78acc8bd72f2c072882e8b6f3f9480d8bee896b17ac4e543db9f7e12d2106c70107b6083228bc83d0b6d143e7b7850f0a2d12d67e184b492bb06c45e0471991da2f9438c494790a22d5c366467393d2165225acfcf0ac62982090c39109690146028841e823b2f0c1ad860c8237159c02c895a823304d408d811d0232048228cc6730a322572494c5ed0b81246e33784770969017610c805d0619)) (q (ReplayFast.packedGroup 6 0x1f1c514830f06160c1c2898b57005217245e244dd97821374528897f161e01942fa88ad01ad18be52b8a5508e627bc4bf83a7146e0ac407145ff874e0ac407145f58682182c24b40d78bb6035c23787c91789176e02c821089bb128c004830f06160c1c1808473147a2e8c30583cf09ba21745e244dd915a035c02c821081af154c27c806308520a6c2d78bfb0552281c5dd839501ae24644e843a98432030415240778c1e00a630a869307521fe44568b9700c6103c03b802909b917262a98b790f9211bc27c88a700c61e8c4568219068220b2289c57d1789128e06589d714ae29a40638bbe88630c4c20ecc6117950e9e1d187b6874b0d0414c437d920220a452a43698ed62afc218400980122f1215cc76317950a8e78584c91e2e1d2c48384cd179e3d943ac87310ed23de451685e51fae3f9c30f82b906fa128c2ff8fe51fa63f0c4f88f75198a3d8211fcbab0bb62abc55f87a684032afc2f68afe81472f241d28adc8137144c5e14009979208fc185831301362edc58d80d901ba0024187830708f6090c1464009814615c4185831301362edc004830f060e08045c18a668403285c566419f935a2cf2051c0a300120c2c189809b176e0c3c183819f01462f241a1856d193d067e56382c914cd028e0638bbf01b20374070823f06160c4c04d8bb716360024187830701960c045658acd190a0b241a1894d17862f2402c8219167a0c3465d842d033e231c57f85bb19922c3c4bf897d146e2f044c3899d0c861bdc04a84230552080415187a3077a028a0cfc46f1062278c3bf8a5113ba25fc5e087b7144900261d380e1018e2efc65d8f811ab238fc185831301362edc11f819f1f7e0c3c065830113c610245f4897115463d141b48a5714c6002448089030939002607080cb13c6295c528823f12e20c2c189809b176e10745918008883b031c5df8a6306160c4c04d8bb7047e032c4148be111ba26cc3ba86430de602544528b2c874f08fc185831301362edc58d846f10610da678589150d8e0b4400585371c721d0c72688931dea1d245e4844d0e9e13347158e331c9237c45e18ad50bfa2b4c56885631f9e29f454183d51ade2f84345890110762e8412088dd1cbe1c246ee8baf19260ddc38587070a4a3fbc2328efd083a1dbc5908bd11e9a1c8c3aa8f6706d23dd43988a2d13e21da444a424190122ec211fc09b06260c2c42e8bcb0cde19820cfcbc9178a026c189830f0616032c18080c7177e038406e80d9176e08fc4618b1b04822f1458d87d50c66067c3f586f50b921502120c0e3077a113c23d8391074e160211fcbc50626026c11f885d179611bc418423f81960384183830b061e0c4c04d8bc50faa08fc5db8b1b08f6090c071423f978a09045c087eb047e172456345818fd6150656b8ac6885b29a41788a371981090e5e181a380b215020cfc1a3033e214c45482430b0210b22e4c775142a283451b8a508b0319bc0b682a48a832f0c0c485138c2a0c32218cb9f199d10b65e08b0f101223b43ef44198cea28a213fc2910a8223120c2cf6d0a263dba0b2c99513060a9204dc09b179618bc5e2413b97920edc30a8c731215026e5e18a4d01c2334c09d8bc90c02186466d880b19c632ec1db88bd0b920d04670827f0cde036466f8bc1018e0c4c187830b01960c0420c8553145230dc4bf802b086210b458080b50e1a0a9414f85f50f46061404a83c5151e026c0b244199786038409d8811101e261c5e48cdb1016338c1db88cb04fe19bc18580cb060222bc6608a5705ae25fc0c3815301c602d414f8cb682cb14442c0413b949a17241a08ce1101603646718cdf1782336c66980e119762f0c18780cb0b762be43e6897f17920a6c1db8bf30276106451c8cd301c232ec52685c906822be44bf85bb19b6202c6718bc9076e1704022830f04fe337c5e187cd053604ec2a98bf315be19bc063830b01960c042b88a7d1506061c0b2834301c61c0405a8ae494731bdc4f2856d14712b7e06c80dd0f5129360708a4d13ca338440580d919c6337c5e08cdb19a632ec5e180cb17920edc6738c3715be154c0a98cc11802038a670c80b19c6337c5e08bc302820e4c3d1870d01c5293640580d919c6337c5e08cdb19a6038465d8bc3061e0c1c0658bc9076e29346738bc2949b29341c98c9d053529365268ce099cf00ac05d830f060e01641864ce18dee30da405c66f19be334c0708bc301960ee453489cd179215c44578cc101ba036402c897d0f52202c0658bc91786334c02c83b90ae20c3c1838341193e0c340a980bb01c5202e670827f06160c040a084af1016038a670cbd90a162f145c082f11575337e0708cdf179225fc4048b0f19b6334c5e1827f0616032c180866f19c20ee4092857115fe01641a084ff0b0e0eda670cce301b2337c5e48b0f19c2202457f834112fe336c1878307076e03745308ade99cb02ec186458793f2279c2c34ce384fe19bc1858301011e26544f480b5035203741de4a6194c2299a670c58d0b1e038a66fc809161e2bec2c6858f01c5336e5e18cdd10120c041878cdb17920c3c18380dd01b201642c88aff0682084266ec023003e2f040b887a3061132ee4b48cba99b72afc587859a99b30c241118bc099af2f0458787151481335655f8b0f0f99106e222841a8d2f24e434b4cd3818e2efa668ccb1054e) (ReplayFast.packedGroup 6 0x16bc5ab816483470c3c1838122809f068c02786151785013e027846d1165068e18783071786068c07146ef929a2db2197cbc10e2a1bba15ec32f0d5217cc15e451d8ae214744c8892c8b1711f43d842578b16095a392c46f051a0dcc392474b8e963c2c78b474d8d0e2cea23fcd6f034e2a04081847e8bd301643058436871f0e3c2f44317851a0efc18b4381922a0e02385c8e70eda2d9c3f040ff81fe0b2a383c78b0a5104ce09a809f02651c061668bd88bd3008c00e85e88dff24bc56a8c708deb0d04170841e8db309445e342699782395449082690f4915664e2894b0ab217f2349cdf908491a2e2a282511cd511fe1288e6b08fd0c6e5df8a690f0a0c6a32cc46f014d01d603a87fc8ca7240c44144dd9792008401184dc8c67008c00e86328c5f0e745e4445b97aa2b6422d45c997f22efa2d2c25310ba0c72285c5510a15167e5048a048b3b24fc4928b6c8b3329c466045859c9a398a29ec94b0a790e860658cb9192a255a1b4c9691981055e5e5846f1935047e5868368809f037406c85850f522f2c0048301060e0c2c187802917860e1c5d18bc1178a21742b8860f023a047c2398157146a1f1407180b50176059418683a1009d047e2148b330dfe047c2cc859f0619013e5e1804f009a047c5dd85991582183c559455d979210fc21c83410861142e5aa8bac805300a45e4425d9202237203bc46f1581011e2c8890e805303842ce80770aba2f1442e8b79178600a4187830b01960c041c88393008e2c3c2fa825d00b215b42858a50808f2f040238b7904ba0152023c04702da038a2cec55d00ee2f1442e8b7917860c3c18583010e661fb436c8cc702e60e4c023cbc10552011c4d2455d978a167466380770fda217436c81730e660ac45bc8bc300520d0c185830101b22f241548cdd089e01642b689950ab916760708077178a21745bc8bc300520d0c06584090b3a16bc5e480590ada09745288a570d9625fc285855308de2dcc21f834116620edc0328cdc84bb2f242b6834304ba27bc5b982d7146e327c57c459d978a01dc42e8b79178600a41a18b4f04ba009c4f78bc916e615b44be82d7193e2be22c4c66d17991586237866f035113762b08cc2898725f449b407780ee031c5df412f8f461c3203bc077025e2f2c06e80d90b22176224bc3c30f6d114e0bd821a86fb29a415fc76d0f5d04be2378bca80ef2f2c237837d0012125c1a080771be20d840058bc300520d0c18980cb1ade03840d3853712ae01ac71c8ef502061d0c71a89790e922f247c08f4509aa3fbc80e8f591f7e01642b6844d0a4204bc1bb84650e9a133466e87530e621c445168f791eca2f3c15f43fd8cde337466a806286fb125c1a08bcb178600a41a183130616032c18080e106fa203c4d3806b0b76313458a897f179201642b68061087e0ff4229891a892f125c0148343061e0c1c06c8122892f0c4c20e407797960c4c18580770b161624071438792fe2d3216acdf117862f046ee82d482f32174366412397862f242b68059086e3394015404f823e048c59b4029805200247ac8fbf06260c3c18380cb009e2f2c6b780c701c2037406c8bbf1ab216443d48179059202ec071815309062a4c32c417992ae3bd40d386c705a2002c7e78fef1f0240745e58563178a2f0c6f8853714ce38e40358ac90e862f046ee810315ae2b5444e8e350bfa25e4290874906ee119432c8a7b1c7e1fb41c3837d13ea05e2241c981193d0df60748a6912fa0b3452b415597461ccc51b41458fa22b22037c96911dd01ae5878482809f013c5bc8bc4809f2f0c014830f060e013c2ce85a5061a01645e4404f805213740278ac500d600a426e804f060e032c0708a51098627b416b8bc9033e2be2035c02909ba013c5e1830f06160c1c065830112fe03845e4897b12fa122431780c7178a2d345df8c0d09ce2b140cc89ef0fa2067c0a28caf14ae1f1400180650ca62ebc0314065961e125a027c3410d1602ec027864101c2032c032830f060e2f0c037841f04222f240aa85e1076e023c035842908e606a42d78c83178905564b3815501c5019603286ca80df01645e4404f97920d0418783070b922f1418080cb060e0c2c18780091786031c5df86f513da27bc16b84730d262c8c34580bb06822174070804f0f7231a451b837c809f032c42e8bc90552176c214806309da295403789f9076e15b44bf804e814f10a414d80a703511bd63498bc906822f1442e87c90f8a194c37b84f9114e176c14d469388122f12317cb5513ae18ba345c30f060e299a26ec4dd0d160c1c187802909ba1a4c5bc8bc48d272b1c2d28a668d172b3c5bc8bc48c6710a41c988a08c5f01945a745c9978632744568bc112fe175c5d144dd89ba0c3c1838bc9178a0b245e18ac900b2026a26ec2c9061e0c1c53344a394c6295a218c97f079e2be2014c02917850ea60b98aaa80ef2f2c34384c080532f2407080cb086218bc5e480e10862128c004830f06160c1c065830109ba03842a98009179210c42518313061e243c0148473147a27bc4f684f917460b5c66e8afb19aa018c214829b00ee2eec04f84ec80ef0aa442e8bc4805310c45e48313121e03842a984a3061e0c2c18380cb0602019452887c712fe28a40148b0f092e0d042898b5700ee172410f8171075117262e48bc4805333742a983010626))))) (q (q (q (ReplayFast.packedGroup 6 0x31650c8f0b0e1d00960128bc4806f15cc3088378804b095413482af004a2efc32b8037051a0c4c128839b178d00de1288bc704d22f0c3c88025177e094c4bf8037178e031445b8bc10af2300a134c251178e00945df825312fe28dc4d98bc304d222dc5e087d9061d09a61288bc7004a2efc32b8409042b0c4c07241998aa20482012c0250c9e195412989150d8e0b440058bc505ce38ac1288e37178e39ac3a1878b178614dc7198c910a8a0e244b4852707b62f0423f8103107a06341978bd10ea209a412986550c9e00941738251178e2f0c34b8fcf0f16149c5e0883d1fde11fc4b48ef5122a1b1c168800b1c5638dc3a18537192239ac2a28389178a3e041cd85631e8a0a8c128802504a619543278bc717861e2c2938697178a0e6c4f788c916a22fa45bc8317033606645e0883d1352195c31b84a3147602540d483af15e219141288bc70f16128c5f4879d091e2a0c24e82151599191637383671206127423082c918d90ebe3228bc685473d6426a8fbf054509a64bd8923136616cc481826913c6128c4938b5102c909a632a802512d225ec1288923067a193c5e0883d1fde11347858ef500b238fc7358bc71f02195c4bf8f590cee15b41018f650eb21cf41cd8a2d1e8a0ecc1d384d501ca0ebc0d7803904d11a5e1c38bc28c8b25242d9890302c90c5e32a8bc304a22f1c3c582530a4e2f0432b897f035e0e9c07242e797862f141738a4914fd0b9e32a864f05ce25fc1338265178a195c322863704a61a5c02c89ef133a20fc055856d110e037418b4697946e0e9c5f7842f03722f02173cbc50cae19141298bc70f16239c294825f13722bc44f7883f10fe22141c38a1e804b291c5258a4f0caa25fc01286570c9e25fc2a38c5e804b009432786570dee0b9a0abcbcb0cde055a33bc3871785198e1468039193119665e388090bfd128e53e84a28c8314542888a8e8c5f016424646058362008c00f801b0c0a060a2ffcbc70f1627aa2facbbf0f161fc22f7c4850d95064e5e0819703262c6438d8a408bc72eec5bb84c08bb716ec5c645cb963a2c1c581416591c61a5c0b245a788520a6c31784f28a2722a45e24427978601644d5432f9e160cba202c91706190f6e7858bc9089a1d3a197c4c9065d0ed600187d0865f3c5c48343199f9e1da41ed43138aa23332187cadb146d00d6127824d0b260a341f4803512ed0c1e01387b286032f1c0d6831885ab04dc13ec03b021d01f6445807c84e706b418f40a39792159c051424b826a2b9a120c47309fa13c2106cbc90746083211fc0fb021d083e278866301562eec33b420d87c610da00ec01d194507fe648854483db2f144498e4d1c7d061e5e08b110f1d048e5df878b0b91035e2e68c5708a901b60d885a6809f16bc3378c82805700ac189841d009e21745e2404f809e00ac1898bc30c160c3c1e785e30bde324c065830700520c041858009083a2d244878bc1115a15c4103806d148625ec4be8489030d01b65818b1d04fa048c476824100da11cc4f789ed0bfe009c197871519ae092c5a1817303da08341398405190501b645680cb01ae1f1c52985db08d6075a027c02b06261074185804f1896275c289404f80560c4c20e8bc3005215c41878307009e2e8c587897f148625ec4be85f5091222b41038186809f2f141838301061e2f0c3d48bc100560c4c20e804f024600a45bc85a500ee0aa4036800319aa088c64e81ff04320d044bd82c909d2139c4ba41878f8e176c0eb846f0b9501b65e0842903ae06a41ce844509f201b40c383f5089e0fdc0b68c2e83ff2f0c66a8c9d06822c020ebc4290f320a6a091c0c7177d00ae5e1864119ba19046ee895305a2002c6b781a7150238e43a1802b1796037406c85911fde0c4c32c800901c23e042268ef5203a013c7df8f59020638d44bc87490efe196477a86411bba254c168800b1ade069c5408e390e86040c71a89790e9200ac5e580dd01b216447f7800901c23e040638059089a2f1480e804f0ac63f3c7df80290ae23d641878301060e032c0918e35084d048e1bb84650e963c2c0918f171e5a1d440eb818d03fe290c1da41ff977e29a46ac8a5312fe080c16a897b12fa27245df8a690fe2331c5b3870b0d3a01140ff8a37041e1f4411f82aa85ab30fc16a477f9e8a13543bf837708ca1d2c26687530e621c445168f791eca2f3c7968f171e151ea65e08cb118e91e9640888d2847f24c411f477f9c6a109a32cc02b179619642c6858f01c519664b48b0d061e0c1c58081238682037406c8a61024519060158bcb0c8216342c780e28c830c4c5e28b0f10121ccc187830b06020c1c6088aff146e0d04157812314ce054c05d889880bb1864614402b978a01741a080290efe013c5bc8301061e0c4c18385a50012102403b805d068200a42b886410c6a2f0c3058065178200ac164821918da088c10f84f3073a1962015cbc1178615c45628acb06862b643198b2909e62c943d18c6d134a02ec658802b13951dfe3e489ef148627b43b1860b17851d8e16b8af880bb036402e41a3879e22b20b2c8e311e62f5a02ec1a302a6038c1878301060e0c4c0b2805d0b1e2f142d28b8880bb059405d800903460e741878029060e15c45e1821900ba2f14641857d0812190431a8a430cb22e8c10f8bc082cb02d405d81a3073a0c3c1858301060e) (q (ReplayFast.packedGroup 6 0x4645e5852116f22f1208cc1e104be06b41b388e700b604642bd84f90cde09944538ba9195904662c7858d18ae04620f0c83303c2016c12f81ad06ce239c5e4857b112920ce5e58b5700be2f122bdc36700d61f8c5878341106615ec20f489589f23374337826503ae2ea464e41e1912a078412f81ad11ce2554132489597962d5c02f8bc484cb1f3427c8cdd0cde075a0f0c25f035a0d9c02d8bc9005612343d681e503c2281c1328bcb072a2d5c4cd4265835a1afc190849b04ce09941f445ab8b5616c420248938156049c4438ae2910b0f345e4487f9cda00ac735486b85ae22fc545485f88ee14fc616437d827a0df241dc9c9178920d62268bf4905b38ac3cc416b82d627c2346c68d1eb23d82405c415072a119a3fcc09110d51fc625e8989096e2efc04a855311ce1baa333c80f15f5147e4bf85530a3e294a32ec6790cce1972262c02b09891a5e77e8696857f239c15f40f58522261c4a680f489d713ac62784f08db70a4416b8ada8c4b0d6c5844479814a11e2173ceff0c4905ae0b582e688e306242388b40817f02fc05e86da8fd71af452847e18c2a1e3a040c0d9049e02023efc61500b2159c41a47d5978206c42f687cc8f8f1a1c62347c5889a2f223dbc7b10d8d1ece42e8bc48e131c243d8cf0b1e251ea6068828c8ab706ec193832088832f24223855b08811e76103829a8f372b6c51b46f38fc62d8c58b8aa68de31bcc11486f081472f2400b801507c2028a21dc341042210ea182c25306ce0c12311c623177a37c41c04405880a2f0a1d4c395075117be5bc85ee8f332ecc1c687148f1f2f0c02c835b04211dfe21288db034d1d661a0860b15fd1d465aa89d70af91d2e5e1835b084d0bbe34383ad05dd1cfe01583208e370e04208434f80b20d3a38ace3f08211c3e5e3819d10ba16ca0d3c1a7177a37c45fe42698c5e1a641348dda83ff1cfc0ff46d38cee19ec3a1867d0da50ff623783fc85871a7416147099e5e2f3a383cf2f17a11b1e7978750899313243a546b389923c62232c4650e951a5e2328f1886ef39841bb438d9cc20e321b0c3611c6d1a2e1b08e3880170d8400542d185a238da33dc2d11c7119de168800a8c9f217c33d463390be1c22317c85f1c69188e48a86228b3b245436341a7834e188a2b7c59d0521072e0e5879a86f31ea45e142ed85da2f1a0e0c56f06f1059e0e081668483278c120461193ae2b0a036c06d178518163178bc284e709cc5e34555935e2f2a29bc707178d01d623580748a43251c5e544db96c6136a25ac33b09690cfe19f855488af094c22b40d187a2034227ac86115b50f763088bc6862f065c18b4331965e2f2a0e7c0dd07ba073c5b242bd8c0a2f0a06bc0d7179507b62a782bc830f0e74319417d939e3122081c103122a1b1c1688bc303da22740be8ddd150219dc5ba84f50d2e3194290417d8206356c48a86c705a214dc0be86b30d2d05f60be8bcb1786061c0f689150d8e0b4429b867706b6031c0d6832d08da3bd41c4868b06421afc61241ed830e2f0c0be8bcb08da3bd415b8c251781061e0818d5b1cd6245436382d10a6e19dc19885450d661a5a081c46d1dea040c5e087e31012061a081c70f02fa2f2c08186bf1ade069c36382d1178614dc3278c0f1c7207b438a40cf92ca2784067410388da3bd46b781a71be20d8429b8e390cee19f46328521184a040a38ac68b07111c3e3c58bc5108a149c38d46f78d7a302a359cdf1178635bc4608ba082fb1c3c37b8df11786245429b86b30eb205f438a8bc516ae320a3accd6f11822f145d086591ab51c5615b8bc28d6737c41b086770d2e38d4632891082fb05f43ac871508da3bd440486b28eb32f0438d80c70aed1c5648a85371be20d8471c8e6d0cee0cc42a2867c82fb05f42368c891de91bde6f8836105a638e433b867d122a289c1c4417d8dee2f045e1846d1dea1c54407881102fa1c6c5e2865116ae320a38dcdf106c20b4c33b8e6b0662151463d869682fb25a40be47159be20d841698e390cee39b419885450cf91bde37b88090e1f39b46f883611ade193c0d383310a6e151471c867c8def11b477a896908da2e6c77a41ff8e8607fa369c545066107fe0ff83308d672c444b48afa8d3b069c36346979c7238d44bc467d978a38fc34785848cef002c71c874288db245436382d1178a38fc32787490a6e38e47268892885b1e2c21643a788da0e9a338c3c1021d195e1b08e2b001638dc3a1464f9c7e2f1400587450e861a3c7158e368c8b04944ae407b813e01ec09443498cf20d220eac67103a918de537878b198118464728c148bd3020c14d457985c20d045e182131832299a2b9c791103628dc233448f8bd22f2223fc0910cde064612a819083ab31dc0ea427d99660ce40b8829b078209f21d7c901072d0de61b286830d660de20cec19d178a206c39986fb178106760ce88090df62f02197c9c5129619f42fe419d875e066c0ce832f178a120c1a18959146e15f43fb8a9f15f50ebe0cd819d146e0cbc54386fb17810cbe197878b177d0cbe1978bc30f02154423787f50122333407281c9051a02c42b0816708510e6e3048378865f10245e2416b8e4629da03ac54300e9059e0b5817b0b1e059a18bc19d08d2119a187c04300821b4a173cf450e4628aa151cbc7018e22d212ec84511be0972134c89d1785) (ReplayFast.packedGroup 6 0x239c3d087fd04be300c09181d1005103f60038a690f16017413b80fd11ce1db4022836700b61d1c0748bb900da275416b8afb157e1a143d18bc5083e0d04640410181fa1e2c0038a69013a0d9c02d897f03a60d645e4873b0ada10f408083510a4e00ac312895b087601aa080cbc90ada29a43c588e70bea028430384c501562f141a389b881ff06944128028814329a43c588e706fa17d204ec1e903ce0afa02ec09d12fe17b447380070eda01143c5836700b601742b68bc880bb028410f805d0d2902861b3805b02322f2202ec09f0c0e0174094409d800e29a43b6878b11ce10cc05083d70d7a1bdc3d081230d4e300c04e40a1800e29a43c582770bda239c3b6804500b603a4050821f00da12645e440a1800e016c1b381b1083e0d042f688e70eda01143dd81f4813b0694014406d86ce027c303868900bb050c6454045808201140914007800e11bc2398a34800f001c29f805d12d202841108225043e088c00385530f160d9c02d85490a9e03fc00380a10aa602745e2806d16f2004c29040ff9796274c660827700f6169a02ec0a1000e154c02d855100ba2f145e4897f0f160d9c473856d04061e8c04f895b0b7e00ac0a189b90ec20f7a02ec05d000e153c2a480a10f5a088411285530f160d9c02d8cc114aa15c404e8bcb13a613cc03d87a3073a2f2204ec78b14aa15c452981810a5a27b424182d717920e7412f87a3005603fa02ec0070a9e30ec2a480a10f5a154c3c58101179607840e9805d0d621afc335825f0fe220740f3820b06a10176473878b000e154c05085490a9e04040f0897f179617b461d821f06ce016c5e4809d00ba19aa0f0c221044a2f2c4e9821f04460d9c52a857103c21ac462b866b197e09ec22a41e1844208945e589d3043e088c1cd866b197e09ec2e64101800e30ec050821f0f16239c5e2810103c2004c5bc852083c325fc2f6805b107a2de42908635013904065e2806d00262de4290406d8f16001c2a98a5313da09dc29680a118320d9c473805b17922dcc1e7806d121e0e8c16b892312e602ec4c780ff813e2c7a050c36700b6028408080fd083e0d0403740f381e603fa080c05b06ce04645e440a1800e154429f85530f160d9c473805b01420d9c02d81191791028607e841f09be086c1a082c900d62f144808903198e02840e98a3706aa1d8439d86a702021baa050caf914aa2c040e88b7106aa09c439d86e9087a079c1a8409d979215b45c68203197e0a6c04e8c8d014226c20c0ca5315f2269c0e8802681ef267407a4071836603da003c007179619bc03881810726088c10f81d6830301c43d68a0682df0d0c5b94007800e01c43d681a516ae079c50383930f460acc55487db004e15f45e24101887a0d42038c00703ce06941b3805b00e203f420f834100de01ac1a8872f0c260d5a07ecb9101ef06b412f407186ce016c08c8bc88053082c1a8400780522f2c0038b57081a21e45e2402980e219bc01440ed97920eb42b686de80e319bc1b3805b030206cc10d82c9083e0d0426f816f10120744003878b11ce03b4038809500b60d9c20f834100de1e2c47384fd09f6127c07b85f3053225fc5e48c370c320edc48680fd06f103de0fe8429007e07d2038c4bd072a0e4c038882703c22f12038c21d157e2fb41ff8c711792040404a800300e21f4407b857482030a6c1bc8bc50202078210ec1fd0f9a0a6a076c05b06ce06040d9816f03a203b410d41fd86ce016c10d82c9083e0d0426f80bd178a1c0c0f0418182de001c1b3805b04be06b410d82c909be107c5d4834111ce15ec0c081e1178905be0b7866f005104f6537878b06ce016c22887af027a01e606382ca80531eb400382490f160d9c473805b097212f41fd809507261bac1e287a314c607a410e814300f21a2416587c100521f0c12f861703a20d620f0c2490f16239c481887904c22b2c0f488290dd103f612480fd066e1bac1e28a6303d208743e083590c2e1f0a0b7c36700b62f2408cc1b1091904364d982d716022a5c233400782320744407816f00b604640e888c7000e20240d9878b11ce13e433788a70f4614cc08680ec82df2f2c0138a34821b0a4c14b89a481db0d9c0d984f90cde229c3d184df083e0d04404878b11ce21cc2b08121072a07841578761021a17cc55f816f07e231c45e48619058a0ccc4d2837902da0a2c214828d06f60ed402580ed0f6a0f120f0c2c9101e20240d9878b06ce0a444d98c07053207d40868bc50ed624044818b7114c6029413b86e90f7e04a2086c7cd03ea10a401c817b0519001e08c81b306ce016c2f681fd021a13e433784b5114e1e8c20f86090bf6205c1ca8265000e0b1425c808903c1001e0d9878b11ce001c2e7881f0de62a9c638886f178a240c41485690f5d099627c88a70f4606cc6558265052612e240bc5ed10e6162c0f0c297052607842c841fd97962d5c02f8bc4821b016c1b381190f1617b40d988e709f219bc45387a31092107c30485fb021a0e4425a881709720254048808904f60a5c14986eb132607f4031803902ce0a32086c4f90cde229c3d185ed0f16239c50388730b161fe404a827b052e0a4c375899303fa32ac031810d007221c41e185d516ae131c1044817918e06cc3c582c50a4e173a25ac6a5096909963d181b3102e32ac2e7833b0589078601c81fc8233))) (q (q (ReplayFast.packedGroup 6 0x13247df8563014210a407e80bf18d63bfc35987b70ea6016c2b680590d7a0f643af804680b73e0446987311e8a016c7b28f79145a179418c89f105b618aa07ec56d00b20d9c4ad87a3073a13cc5dd8acb15b2061a05fc56d1afe271408887a3073a13aa021c18d017e010c5e48bc5161e30444bf806b0056055431282af00b215b41ad813301fa120a0c6cbc9017e010c5e28bbf0f1600ac4048b990c4a0d9c02c856d12b60d3c0528b0f18221d64035897f086e03f621d83a31279039e41c866d05bd02fe0218bc5108a2394601879102a902767ac873d013a3d92055cf5909aa1d4a04ec7b10e0d01b60c7867917bd010e0218bcb179201b4015809d0d82217a04ecf811bba254c33b8bc50d1e38fc3a28d6f034e19ec33e8bc917822114036802b0ada01641ad895b0156010c5e5846f017e3bd43a4844d0ac63efc26a8f45035a227480e8fef1eb237c404e8bfd1f9e1a647248bd308ca13343a987310ed2235c7f38fd70bca28b47bc8f6517ea2d7478540bf86b606b42b6805912d223bc15d88f70af2231c20f82c90f461eb410740ab979201b4015835b178206b40218bcb0ece2f145e08cc7179215b402c806d0056221c05586fd146e0d6c4ad81ad00862f2c360830306f20edc23785a30df6234c40888f10aba3354167406d9782168c07685631f7e3f3c6ee89531ade069c73586d30cf619f42a283db00da3d142668f5909aa1d4c0218bcb08de3c2c5e48059178a21145e0889d203a3fbc6f88bfd0d3230cc62e88351eca3de41c1876911ae3f9c7eb85e5145a039c7c082db079a14fc0388537031a0d9c03788f7167e107c10881c101f9002e0d5800a80db2f141a38bc9008b0a04422825f10220b3429b836714d22f04038878b0eda239c2b68059008a01b45b3870b0502211412f8811059a0d9c534878b0eda239c4bd89b915d621ac40987ff01560aac30386a680db073452e80bf00da1e8c20f83a503e90d1e2d18bc0865b1a4442c421d8cde0872140c84d101e097a124c0db08f108765e083390439073612f8bb910220b32026c04d09bd065e4bf8966817f0e7426e4043978a010c5bc842f161e2f9c02a409d80b2185430780a080872f2404e802b00862f044288071178a1e2c5bc8ba5039a01642b6835b110e224c4ad8281198e092451b8197102229cc3b18afb19920d0464f8abf017e0474167c4e10b4d02765e2804310a2097c4078811195d010e4288bc516f202745d28bbf17822f240e68043005606b41968311198e32bc0ce881112fa0b3c4788abf0aa20d3410e84ab023d010e5e28bbf17822f240e6885116ae0c44663857d195e06744f782ad102225f416788f1190225443878043157e0d041b387a7153a016424180b3010e2e3a10ecbc1008231f20e6c34706aa0d1c4288351000e239c0e6821c86ab27bc0aa8bc4843b087401343518b462f021a3ca7f17890cde72b85131ca9025e5e58851012d0c465e58b790a410c2e256862285bf2bbc11a421584aa0ef410a412d8e66092208bc25301960c2c60140738ada182c1068253025a125426c8073022e072418689630875045608a89c2859729b426d42bf8ee21d74427429788de10a42764293961a29944c5428b93662872141c78105bd09ee3c0804684c7160c48741d1978a21143b9889b0de107360e881cd11b903d63eb80f4848b2f044048b0f0fc6098c122427787b20f1a138c02714a509b63c785e8841f0e741074265818a3d32130cdf90efd09260138b570af9091e4288970843b21344078c688437001c4228bc48417076c38341fd8b562b720f4c0cb00121b920f3cb0d15f507864b4863682371e8c34f811a83a72d5c12341a5970212744a68acd158e0b242bc41818726104a0a1c53f079a314209ecc5d1069048e0918e48824f3bf402d41238d321294317411984522b12080c56f055503fe34c8bb281fb100c223865e81e738fc63540a189be088c3a6409d93ae2b0a03cc09f028604a202dc6b30e11002e10f8452800f0d9c02d80071782376c03c81d312d22f2422688e70f16300c0158f0b1dea20244bd897f1be2002c6b78625069e0e1c2b68bfd034e2f1471f80ab013e080c345868f1406267411a87430b0a0a0441f83471eb21a643a4901d14963d14724874f1f0213545e984cd0ea62d745fa8f651ef228b41d9809d1fde1c44587831108762bfa04ec02f12e501e6003809d000e2f043c5802f11ce300c1b3805b0f76120c5e48c3d00f102765d18bc080f300ac1e7884280bb0f5c29f87a08053113447e40078f16001c534809d0eda00a402e83590c2e2a244998b0d00f2309c517828304da282c30e407996ce3024166405d91ce074438b813d04bd00a6014800708de1e32014c0290f16001c534809d0eda0d9c473805b01e6048c0d283590e7610f41a8805d020204945e4405d91ce001c3b6805b06ce00a40798123034a1e2c534809d06b21cec21e835101fe304447380070eda016c1b3802901e6048c0d2878b14d202741ac873b087a0d440928bc88053017400381010f1a00a403c83cd179101e602e878b000e29a404e836700b61d1c5dc89d505ae097c57d80ff0bea028403c4029800e29a43c5827711ce027402d80fd00522e4c29c81d1024e0d6440782cd10d6185c5e28a5d12561bb45448a051206285c136861c80531e2c534809d0eda) (ReplayFast.packedGroup 6 0x59a042c0430c9d01d61e583a6801b00340684047827a2f22021c6230c5d00be0468007005e2f14663899d146d00be01780c9179200bc2a183cd010a010403a808d0142106c5e2808d000e01d404b802f0086001c004804680872f2402c85670f16239c04288451702010c4ce852907ce01c416b8367138627844a68341021a2b32050c007161a0aec333881101ee2f1204ec2c30849024e5828b1d16010236042802f019215da043c4cd0ea902160038075012e00bc5e08b0f10122f2460888f1149e25ec06a8afc80eb00bc03a80070d7a025a03ac075005f001c017808503c2168a01bc68106ca00da017cbc111ca1f8c042880912d2064c1658007178a21145e48059010e182c66380cf170203d42e5898710361dd434d802f11ba29f432986f0810f20244b481e6810b2f140498845000e02144078811130e03b42d1878b1792267425189b305ae26842cc85711506021c02c835b0012069444982870139021e663878b04be267429b8a3713520b5c1b389031982166453181a4810b024c4228085000e331c043878b11ce2674634807104ba254451b89030141021e6638093108a001c0438a37132e190c4a880951539021e0428afb15322f246638093108a2afc02080070aa2023408f839507260e4405587a312a21b7454e808703e102862cc8cc114c61e7c57d8b0509ee24e4441817316be21c2046c08d16fa32840f44093810a2f04003884511ca20240f487e3161e0c3c5e48059198e2bec3ac815512fe265c4ce8643180616d404a80930aa2106c08482fd02290216003824717962f2404280a1178a331c42282630d7e06c42f6804100b20f3c3058007192e154423d80f901fa106c1ca80ab07ce270437382bd03062bdc408818906ce0f04046898701f6147409540ab8f26261c2b940a1979201643c080850c16001c1238bcb178223943f1855108f62f144228b810fae2024587896b040a02845e088e510122c3c5e28845000e07a40e485c503960d9c05540a183a209143e885af18e20e544da85c301421e4c3c889970ade0aac411836709a5028647283e70b6a109c2388b34810b2f241e780bf036201042f680fd000e091c5e58bc9017e2f146638845014220444c38af515ee2f145c080590f0217b402081b1079e182c2a880f910160e4416b881b01d21dd43738a510de20a5404240a1800e091c5e58bc9017e2f14003884503d21e0402081b1079e154407c841b072203a405086c909520d9c30240fd91ca0cf42a88ca1011a2082074c6bf18cd02fe5e4860b000e016405f8bc5170207445e088e5161e1f8c40482050e66001c5c0884500b2182c3e880e906b6067c2698945055503a64048c030d92206c1148cb4817f2f245e0855111ca001c16081c5178a211439985c511b2300c4da825b132e1e4440d83950ddd02ae2a883cf08462e045e087e3061e1b5410284150b820e542258c7102622b543e8822d10a61dcc65388488143001c5c0884504be21d45e4899d15ea0b5c3058059129a046204ec3af1789011e360885f1791011629f8a208087001c1e687df0f162f144ce861500b2239c57183e713820d9c0d982d70312137c000811a800f2f14003809d16ae0114021805f008e2f2204ec00700862f2c0228bc9008f16342c780e306b6071430583cf069e15b402c809f014a16440e7878f191d001e5e2804716ae001c0228043056e017a023c047083a0112003cbc501422d5c5df809d0fc6011c02187330afa04b4003880715da20f448940a1808e1074022409d8086011c5e0890f1791011e02180450d7e2f2c0238bc4800f1e2c42889ef13da009c415800700e7201c47a4055814a0d3a023c013062101160228bc5008e0c440ce83dc808f01140218047178a2de45e081b10bda01cc02a8473043a0c42039c0450c222f12022cbc91796010c0238045178a211404e88e500e6028431f8282814315b402c8c930d920d9c30384e116e501ce5e58043008e01145e28733108a027447280a100b2202408b8c0300e6265c3dd40a18506130204ec043008a2f140238bc90ada177c5e480590c1621144728c0310121774065815b05d901165e58043178206c402280470b061a1c3c08bc10bda2f2c3ca852b077e09e2022cbc517960114237804700862f040d885ed0439011602287910f26010c663881b146e0b34495816f0dd901160238bc1179602840228bc90086182c02c827b079e331c15780c3014a28dc1a780e90b6a0a54291404597960114237804700862f040d885ed043901165e4804701fa040c77a8e6b1bba254c6b781a70cf619f42a2846501422f0471f844d0ac63efc7c088c1113a40747ac80bf186637c477e86b318fe02ac398862b013a28b42f2831913e230d45e08d6f113a377473580450ede356c63540fd808e010c5e081b10b86308402082dc817f069c34c8df117f902860218bcb008e159406486bd09022f041f688bb07d6175c2f5405b96ce1ffc3e887f2808f2f240238bbf0cb22f12023cbbf008e2f2c428825f050220445ab8936808f2efc140804710a2097c408802714fe2f12023d01d178a2efc1408d590b3a37c46fc830b0cf62f0444e8ddd07021a644bc86770e8639ac2a28389008606c4305878b11ce3d6442283e715c627046b78af510222bdc1b382c900b215b4302860d08de08442848e3f1866)) (q (ReplayFast.packedGroup 6 0x10d64bf88ac866328b4099424597962c3c5ab85ad048a2f2c58785ad10aa215c5f38bf715620cc2122c2450d9a130c55b8805086904ce7df856302662e2c08b845508fb04341b842c39f7e158c161447993ee0ecc1d8877902360dc408c856308a911d61738264859f2f0c1ad8a8717920d042de82e109060154584809f073a24f43c782ce885716ac36f44038d0e0eb45e1861506b601642b68402825710ac589812a88e33efc2b1821d971604cc10e4269978e0154134421d8236115410e4469945a0d945c582c3912e3f9416143df913e056a161c77903a60f7a0adc20b0a5e0b0c1ac815a88cf1354215439f96c60e7a228cf81145a07344fb8f610a5e076c7a282890edd110e1ca8b7e87bf1144221837086eb071c54c8bc086af3f9423342c389aa021a0adc731145a056a144cb0d058625a41ba8356839b0ec43bc811706e204340e681d282b72e2c099811508aa056a142c28505120f7a20cc54f06761062121cbc3037e090a0b3c59d02ce2f0a130cbc30d3a09820e9cfe903a5119e7f48626822b3f9c08a44559fce074a229ceff0d6511467f78646822f3fbc08b411b9fde046a221cfef0e5104ae363812a887b1334095443b98fe1d4a219c6c70ea510ae36387548087010c4bc44278d3225e2062c0c50e0d076e0ed8f4e87330cf419486e480a301445e1426987322f1a042c26901090cb64e486da834f069c5e341fb83f62f020eac6c103a905be0b78bc28017002c5e140ab81562f2a134c09d04d10bbe5e1861500b211ec37082ef08de15b41d6844f03e22d1c196404d809a2f0a212cb5116d62d3a040c32701022fac4ca4423864e2ebc077808903690fee12b83fa85f72f0c05082fb127a0224077441b81da2f0a20ac3d904920a32209cbc9079e0d6c3e98281064100de5e48c1b03da2f0c01b80f888071e3c26f84d108850f4e5e1835b08f624f418a824301c50f2623d83d2873f29c458586d086db1b0451b89cd14221e24148892b0b3e1cd20abc5f902ad03e65e4847b178601341e9835b035a185402c847d01b2020c05080f9083e0edc1c9839f0c8208841e486df0abe0db21b4ca6f06d10a96171840f02e20a921ffc76f06c90ff6157877513ca216c146810302410fee071830287db275c5aa867e87d72f0438e851687bf0f545318a5c831b0e4c0c643c1978223ec1e043dd81da2f0a04ec09d178509ee5e085f9064e09ea138cc89161a25a45378375101e09c21e9cbc3035a090c0718662878f2f1c19381ad06b60f6449d853f0942222a1e0c80d14450de65df88fb0e4229bc1bc439791120e5a1dfcab51e890e9e5e18df1074d0ed6065878b0aad0ebe7ac84d511010216416889d01090e9e44e871a874b2f2c4f18b7b0d950d3e1a78290860f0c1c5e5405f97962d5c02f4377838e06b41bb439b86ba30a21ccc35b127a0c521c3c387178d01360d6804c870f038c1ad86aa858f3d6426a82c686fb2f0422c837686f710a44824379977e1d8423a4377997a2f021bac81112da2bea1b2c72316710d6626a8b4a86af199c1664355817615e21a8ca17141e295a185c92106150d3e242846913310d163ec8344869b17dc146427784ae09da1a3cc05178d0a3e5e380e3116909d6147827512750d1640284f48647006400d813a85030c8c14041fb864e06b40fd430386062f1a19bc3f50b150c3e4de86ca810b38ac6ed86231c662f040428375061d0c6602b888a861f2d14490830e86230ccc486430f9c561e645a2830b9122039a136c34509aa04f20d3c8ed10120f9a002ce2b1ade069c7198e491ab209b45a2838d000a2f8c4a5863286070c9c13942fd97e22f1a176c46f03ad09b60d38e331ab22efc7248b45071a0cdc13642df8406075a0c2cf6d1ede0614287851b0422186407b42db84a22652167c29b00ce107a02ac35b01b20152165c2d1023d098e6c08d7f0bfa1ef413142c38f1614320fcc33d11da07e2149cd6f05250af6736870485730bf452f4293816e0a1e60e87c485071c8c6314281865624320eac0e110bd02de7158d590702104405b8bbe83431c541bb40b7816e06840ea405d88d61b0c02e427b8f2e0a3213cc563026509b62fe863284c71efc28041d59c561c1429e81d484b701044ff42479fce3f0c7e981330b6d0136111835b009900be0178bcb16ae017c5e24245953220345e58b571532201449b424386b6090a116cbcb13c60ae210ec11906e1083e5878be714fd081641788f880a308ac028842883d3031c18f41e793aa228a0b3c1670c45074e7f7861e83a33f9c31341cf838a071c57d41cd9f7e225a0c7c3d3165500be0178bc7056e063a0e5caf51589064e51b8876831f00bc5e3835b018e2f240c7802f178e031c1ad834f014a21a45e08b9d127a0e8c241418f865210aa0c6c8a10313144428a8bd482df1854348416791b61a4a0adc10d06e105564cb8643146d02760d388db013904c67e18130827b3dd41cc41338bca1dda098c5e51fb104b67b38f7a82573d943ab41298cee1d1208fc6770e85046e80d877c8233406c3954117a03a1df208ad01d0e59043680e872a821315c41b381288207025435140fd961e0ff207cc0d904d903de4db8bc281eb21343f240e98dde0a4206ac5ef179503464b48292817f212c0e940ab88de1972050c7e1178501ce3c38072812f0a045e3408d84aa) (ReplayFast.packedGroup 6 0x1dbc1c181db06ed03f67c082891dea227c02a40d99e8a075c0238003089622b41d78fbf167e10fc47b838306863bd45c68145113e080414c852f13660b1c2738132819f2f2402c856d040611bc5e0832706b606b412881ed0bf200ac0dc87670d6a0a9421f83a301fa198a028cbc1178a002c5df8bc7064e2f240288b8117860d6c0d680cf00162f0c08f40cf9796171c4f18253137a115c36280cf1276042c2b68cc10b5e161c2a983b7186e0e441c9812f01c50286128866f015e27f405040518b3a002c71582d11bba188c6488e6d0a8a07fc1ed8f0b17822f147ac84d5178622740768fcf023e22ac7a2833502462f140058bc3023e2f2c5bc8bc1178e06b4455835b17920c041e3846b0d761abc06c88f700a1048e7c08df1070203dc02383af145a0ecc238411f979215b402c8203178e0d6c2fc8bc1037219bc12881ed05fa11bc35a840f12c20e8c14680fd810204ba024c35b01ba070c0248c1681ef03fc07b40ad97862efc5e2865914d22af417e86a90d6a02b4406880510322074469845f146d02b60058bbf178a19641938b0f015a09445e18aff154a2cfc20f844703ba2a3c3348a7481470f64051827701ca03f2088cbc5177e2de44eb8b55169e26f446a40fd87b2095c051834d027503e673580f78e2a0e32074cbc71202238c373409b9786016456e85b1013503665e081ad06b60f6419380e10a7e09cc129888b16de0e440908a07166230dc13a84870611033e48e8a3f04e502fe1d98470814f28b41d9845081430944570409d870604ca036cb0f1822332c432897b032501367ac84d51792113421d4043945a01b201bcdf102cd002e5df800b11ce0e7c3c5804317862f245e28845133a331c51b8ba301262f0402c804d1982298c01b881105ae26842b88a8300e2027400488c7072d0276654842b034901c61b3835b10e900de5df8043178a26740058cc7146e1e2c0268cc114c62f245e18059108a2e8c5e0807101262e04473839f045a0f9c2da8af904ba2ec466481ed164620a45eb865305922d7c36788ff158e00dc60d86b501f101365e48bc30016010c5e28059177e21144ce8cc7146e2e8c5e0807101262e04473839f045a1e2c1e681d50ace097c2948ca910220b5c1b3890301d2261c4a6804d068208a40fe8ac7034a2b4c142404d929a2e8c5e08bc316022a5c0fe8acc807f112c01f888c8087002c0038bc2805b2f1c13380d90629002e5e38bc306b637c4005822d177e2f144ce8b811cda02fc0268bc11bb60f0447d842f019e280c1cf8a37130e3bd44a6817d12823d1404e8bc903aa00b40768bc2805b16042fe8fcf1f022f242268d590b3a059c33d811f09163c2c3a78b2307022c3c2b1835b177e073c4c88a6714fa0b246b78ac700862b4c2a280331f7e2d7401683de813b2efc5e2800b133a01345e083c114062c3c603406d87660732026cbc3113a002c5e280bf0ac635642ce8df102ce19ec08f8bc7045a2efc5c0868f1cda3efc128865106063e041d08ef50916013400089e112f625340be894107f616047a285fd17923c2c7e7844d0e9e35bc1d580430a8a38fc5ae8325013901366ac859d1be2059c33d811f1cda002c5df8bc7178608b4328835b05fa094418183a11dea122c7c08327076a1ad47df81ad113a07b45e280bf0ac626745c083791bba0e04213854508ca01341a082e10af201b420f8bc91e1603e41648cc1044e11345ae8fcf128a29a437185fd1e8a056c44f8d6f005901360058bbf178e2f0c116865104a20c0c1d08ef51ab216746f881670cf6047c736848b113a2f144ce83791bba0e04213854508ca337419383b51f7e02fc2b18b81179211340268fcf014e06543f48abb1e160cbc5ae80a1113e35bc01640a19f02056c0508f44814f002c1168bc717860d6c17e8bbf0ca22f144ce8327076a06b451b836d198203f458040a194d20d4204ec13f02b5020e24183a309c60dcc14680bb098101b604e8a36809b2f0c02c8bc7037206b40f6835b183611ec12183c9014201342d5809b09be0e1c07183bd01060a6c2cb8221044a1ad40c6400b801609140538d591be2059c36c8bc91cda2f143478b45001635bc5df8e3f024635646f88167178601645e3835b0ada07b417e80ad113a0c0c35a8325075636046bf814b029a044403680f68247376c1c08122814f16746f881670cf62f0c05380ed1f9e19f47858fbf0b3a37c40b3867b023e2f0c5e38bc903aa3e04226800b09aa3d6473685450712132462e843b00aa1cc444f80f3077e3bd2053c00b014e2f120abc0cb12b503ce78580ed008e3f3c19840a7885e083a005c00b00be2f12005cbc50d1e39b40058b451bba188c5e08bc31be222741c083251c7d002e7368d59178e35bc6ee800b17922f040dc80a70a8a1674311867b023e0e2426481571f9e07547c0844d178a2efc5e18df1113a3c2c62e80550c36227c77a8969161a23bc37f8483073a156407940a78b3a188c33d867c80ab3efc26a8f5908761cc4105833080172f1c5e08bc903722f14308846f17860d6c02c805506f618c4324863d00ea0a3400580a704461c321bdcbc1178e2f0c0d6835b1769029e2b6837b014d0cc61d78330813b2bc43dc40438b3a027433d842711b6010a1bcc42f03250dde1638132819f0de45df88fb019e0ddc3f1837d08b22ae443d82270de9)))) (q (q (q (ReplayFast.packedGroup 6 0xecc05681b305761dbc38f813d07620b0a037c0a70a7e141c124806f03e206cc1c88b9502a60aec2d48c371522297c30c82e280df2f0c0768fcf089a007c01187a31f7e0e0c09982c703b61dbc03788f70906085c1d1817b0829029e7c080a6815b2efc5e2878b10ba03a40058be916f2007c0118bc30cb22f043d18171134a0dfc400896f0a66240c1a082c901822b2c150856910522d82028c1f1036602242d480ee809f002c1288bc306b63374587880917922a94170878f009e014415c40a380062f0c041c0491cda002c5e38cdd161e0d6c128866f179201640278051054202240418bc704a219bc23d82fb07a5020e0058cdd17920754337825106b62c3c02c804f00a20a8404a80a30b3a38ac1688df102ce32442a281ff07b63c2c0418ef50a62297c1938ddb070203dc44f8b5d089a082c2338fcf1f022f1471f829303b60d6451683b30265028e66e8bc9161e2f145df834514760112028ccb101d602f40e38aa50425013e07880c1042608640e38aa4808b2fdc51b80448093002c5e38cdd148a39b47158df102ce38fc4208b45179211342ce82d103fe32442a284c9161e14c45e28f0b01da31747e7804d01063bd4056889f0092013c1058ddb075e0e040288411014502b6736859d001638ac1688167192215145228e3f10822d147858c5d1e8a20d41d781ff099201345e381d51f0228b41d980ed1f9e113426a8f591dea227c2978f6113ee0ec416140a3988a076a041c96911ee073c3c74051858e0ecc099404f80163374587835b04a22efc0d683270f1e0ed46688aa5012a206440e85c880932de44eb8b55169e26f45808045839e0d043c74003978a2efc0228b0f0cb22f0c1ad8049008a2f0c5df8bc50cb20d6c5878bc900b2000c404802b154a15b401f404997962de41a28be717921b143658059137a218c543856d039e21dc1a08c9f01360c341a182c90fee2a6c563403f921213fa001cbc90ada013c2ce800b1c560b440228df102ce32447368545007e376c1c080490e7203dc5e48f0b18ba2f140ff84c90896000c5df865903aa3e045e18059089a0c8c21f84ff1f9e0d0c1a088f7028a3bd4448889f0416119c71f84110e0a1dbc0ed8359145a0ecc099404f97920124028856d178a01141a2844b00062f0c02c8b0f177e0c8c21f84ff009e0d0c1a08aa5028a301c406834e80a3002c0228df102ce167471582d11cda07fc6488545007e376c1c080490e7203dc2648bc90896000c5df8bc50cb207547c08bc300b21134237856d167e2e742018fcf1e1610fc1a1814518ba2c3c5e28bbf00de2fdc77a84e7113e0152024c051179215b40248bc91786016403c404f808a2f0c02c8bbf178a19641ad8b0f0196013a03cc66f08de0b7a027c78512b62fdc1db8a3280932efc5e280450cb2002c5e481d517860164128866f06b62c3c2fc856d04060a6c0248079009e161c4ad831b05f20bfc5fb808314cd01462ce800b1c560b440228df102ce39b40ff8bbf178a19645e481d517860164226866f06b611bc2b684290e9a3f3c71f8f0b07b6080c14d8be305da027c2788343009e16740058e2b05a237c40b38c911cda15144208b4518ba3e045df805112d21d1c10240519dea227c02a404f82ae044201fc00b177e2f14022865904a219bc5e1835b161e0c9c0d681ed1792016401f8809184a00ac5528321083e1ad40f281e3054a170201fc00b008a2f0c5df8bc50cb20d6c5e48059064e0ed40d682510cde2c3c027803f0c1a052447b8aa5171a206440e81eb16b20f12027cbbf178a011432c8bc3064e0d6c5e480590ca20ed4337846f0ada02b416f4045978a2f04028804f1786033c5e08bc3177e014406c8bc900b201140f080a308962e342b68abf00062f145df8323087e13fc1a18341154a051414c8c07101e20444d9875b13920552051cbc90ada028a067cbcb0d421f2423989ef13da0b5c15d8bc900b215b407e82de81472f245e180590406033c0288bc5009e0bb2022c0cf17862f2402c800b178a01440278bc107b2159c29f847702160edc27f88f71792159c5e1805900162f045e28051009e033c1ec853f08ee042c1db84ff0682028c6618343159203645df878b008a0a6c0018b8d0fa22afc1008299180e20444d989c90eb6190a085c08f015e048407240cf977e01443c58bc1178a002c06c82f105162ffc15d8bc914d20eec4e68bc300b22e04027820301da033c1f380fd021614fc1ec846f08520a6c04784bf072203943a08414821710b41dc84a306a21fb45418ca481fb176c45640d997822f0c44e800b178a01440278bbf0b3a38ac1688ddd0c4632442378bc91e1603b422680590ada3f3c10180cf1cd607fc2a28df10e9e0e0407b8c5d009a03640058e2b1bba188c0288bc5009e2f0c0678e6b178222745df8df1070203dc5e4844d1e16167416881ff0e9e32442a28c5d01da3f3c20480fd178601445e4805900162f140278bc107b2141c085806f11ee120c59f81c107460394207410b80a22f1400584091c563774311804f1786033c7358bc1113a2efc3c58df1070203dc5e4844d1e16167416881ff0e9e32442a28c5d009a01642b6820301da3f3c77a889f04160ebc08580030032112c5c68cc3167e2afc1a18145053225f44bd8a4b1392053c274410b979211340058e2b17c638fc1d387051f7e) (ReplayFast.packedGroup 6 0x3dc0248f45008e0ebc0ff84c918ba01345e483cd1f0228b41d980f3177e2f1402286591782002c5e3800317862f240248f0b1cd6167471582d1006e32442a28ddd1be20e0444e80f71e8a011c1d781ff0992317402683cd1f0228b41d980ed1f9e11343c5856304e23bd471f889f1f7e14bc14984688093002c0018bbf178a011432c8bc717862f241e68f8101da3f3c735859d1c560b4401b8c910a8a37746f883811782227407b8f0b18ba11340ff84c908120a2477a889f00a901160308bc1178617e4001897f161e30440248bc9079624f402c844f0ada0d6c022825108de19bc54383410906299c20f8be5073a02ec0eb8233045e019c02886a9045601a4005804500c22f045e185f90006376c6f8838112fe2c3c608804917920f2c49e835b00b22a1c1a0841f17ca0144354822b0ac202547a28e6d0b3a38ac1688623192215147858251089e02cc2e88483073a08d407b8047075e13547ac81ff07b60cd40ea8f81145a0ecc5338e3f082219bc23781d7045e08cc1648343153220341218fcf056215b45e28563177e2de4013863d158e2f7c56a8463070a314c3828ef50c361dbc1328fbf08d101a610480ab13a6152449a405180c22f045e185f9000625fc5878c1100922f241e5893d06b601645438341083e19bc022846f09060e740eb822f0466113c53380bb15322034158856d04a2107418e80510cca009c19589d3098e147c0344061808a002c2fc825108de19bc001897f064e07b40578bc907a20f2c22781b502da297c0158061150e0d04241811d073a041a030ca5f175e2694030811307e20fd42f88b2680570d7c35a802a80c307cc4a183f307ee2962022c06f008a11bc5e4856d00160c9c33782510bf2000c227816d053e12bc1e581b507a2020462189a500c22f0c02c87a3073a10e2037c045178101460658268808b000c4bf8bc9079a2efc3a38a8710ee120c49581e6805723a401587668087010c386844e808719bc0448cbf0f9a0fc419b4003978a000c0218bcb00a219342e38bc710c621845e18cdd161e01145e440518b3a002c71582d100862f2c01b8c91178a2af47a280030a622efc7ac84d500a22f0c0218bcb178a2de40018cdd161e0d145f38bc90d96218c0224051978e39ac32c87c903fe15146ee8df117923c2c20d89ef13da0f6c1c0844d1f9e0b5c19a80f70576011c77a83af113e14bc16380be809f011c44f843d0a5e3d840968c6308f1010e051804300062f24028800b178a2efc3c5804f178619645e08e3f00b23c2c03781b307ce094c3d58903013a167471582d1006e324473585450a6237c46ee838101ee2914208870508a6113430d820b05761dbc0ed835904b207c423d8fcf072207fc264846701b102761298bbf0f16278c012842501260a140b2406f806e35642ce800b1c560b4473581ff192215142988bc5177e1e2c6f886591bba0e0407b84c9148a10443828453089a186c10584671702094c00f802317862f043d1817100360ad44d2816f067a0cec17b833310023f3c29980cf06ce35bc1648f45030a08444a2852f11ee17f41ac8ef506c61c9c62c813d07660ec41614051979211342ce800b1c560b4401b8c91009e39ac2a28531178a2efc6f886591bba0e0407b8a451c7e1044382845304aa09640ff84c917862f0402682ef08de3f3c02881b303e20aec1c88b951e161dbc7df86550c36076c1058359058e0272028c00b04aa2efc5e2804f0cb22f045e4878b05de3f3c26a859d1c560b4401b8c911cd615142988df11bba0e0407b8a451c7e1044382845303fe13240268f59178601642268253003e008c3d18171134a0cec17b833304de2004407881106ce084430c88f70c023bd416282e70ac2082c20482cd02c60ebc1c880a707b20392021c0a3177e2f14001804f0cb22f04005878b178601bc5e4805900a2010c0d9866f0b5203bc04a817114be030404481f1072202b42ce8e2b05a200dc6488e6b0a8a14c46f88ddd070203dc5228e3f08221c14229844d1e16186c10582bb0ede076c1ac8fcf03fe132423380d989aa15b41d18fbf086e0e0c03081331e8a0a0a056cbc517022efc4f1867f047a28ec2bc8c6f15fe2a5464240438016000c52280a3009e39ac7158bc5177e1e2c6f886591bba0e042988bc117862f2402c8e3f08221c1401b80f700de3c2c30d844d02e2007c01187a3134a2ffc0678f450a5e167416881ff1922151426484530416119c0288fcf0cde02b41ac804308de13542ce800b1c560b4401b8c91009e39ac2a28531178a2efc3c58df10cb237741c080f7148a2f045e18bc900b238fc208870508a61134785861b041605c400f80230f4626945ff80cf1e8a14bc1ac8811101e19bc02880ad1f9e07fc26484670a7e0f647df83830266318c39180d90edd010e7c081e107fe010a06cc8f704fe085c0bd83fc819f2f145df82f1051501465e1866f08f601440b7406f8b3a002c71582d1014600dc6488003009e39ac2a28531178a2efc3c58df10cb237741c080f7148a2f045e18bc900b238fc208870508a611340ff84c902e23d6402684d508de3c2c076861b1f9e082c1d7806f0b3a002c71582d1006e32440278e6b0a8a14c45e28bbf1be219646ee838101ee114c2268f0b0c36082c1d78fcf09aa07fc264804d1eb22f0c5e0866f08123d1429782c71ec2)) (q (ReplayFast.packedGroup 6 0xe67858bc500723d140018bc9079e15b45e1860b040e22b45f18e3f0b3a013471582d10b0a01446ed862310822f4c0038bcb16f2123c1a1805906b62cf45a68ac715aa013c2c48df1070210441b58047075e13547ac812907120f6c19a805d1f0228b41d981c512e60acc3e8841f1f9e11345df800b13ee2c3c0e58f6107d614bc47682bd0c3501460018bc517922f0c02c835b167a15b41e7848f06862d340038bcb16f2013456285f9074606e4193888b051a05b452f805100062f242b683cf17861f4c35c86ad05c501461aa890e809f17e40018bc90ada0f3c5e181c5178a123c1d1860b040e1f4c456800717962f0466e85ed03720c9c214829b04f6222c146808f0802101c0b685e70ef61d92026cbc5000e017a01cc00717962de42f04037978e0c9c0dd894e80673efc44b400b87623efc2b18246800f000c5df80330d7e2f1c3c58bc5034e002c5e180030066315c5e081b1179201d4003825501ca00dc01540079786000c0198c5717822f2430583cf0362004c005846f0cde1afc5e380070d4a1ac4057863900b215b44b3897306a6243201bc03918f1002e00180330d7e2f1c5e1800b024a2f22005cbc3177e000c01986bf178e1e2c35e8bc103622f241e7803700160c14325863b00b215b403d897280173efc5e1800300662f045e4860b079e113435f8e6b0b3a2f1c0038e2b05a2377431181ff192215141ed8f0b036222742f687d50ac61af47c080130d4a1ac47ac8b4d16e601647e7839d12ce2f8c224800b1be20e0407b8c5d08761cc43b48e3f074e1c1430d820b110228b45c5811506e204340e88fe5112e27dc7b081db0ede19bc207840b18f100de0018bbf101e2bdc3d24033977e00cc12c825504a22f145e18037179200ac32c804980062f040d8890f188231e201bc03304a22f1c5e1800304aa09641e18bc90c162d243228125115a18fc2c88bc100ae00e44b38c79076e027c14b403380062efc5e280330cde11bc5e1803717922dcc1e7856d0c160e8c1ce88ad05da007c046828f008a124458a8683098e158404481c90cb2038c2094045977e1e2c0018bc9079e21741b7815112e500de5e1803308de19bc0018bc10faa051c0d88007015e2f245b983cf0ada0164487839d00f21f4c2c787a318f2267c20080390b163152019cbc500062f241e7856d00662f0c0768b730c161f4c092834307460e74456844708922f1c14781c506b60e6c046858f068e253c0cf829b06560a0428182e313a619a422d866116f22b1a019cbc90ada000c1e78bc51782051c204866f08de124420c8b150d062f0c3e9800706220a92015c46f0cde000c5e483cf0c1622b41768cbf088a0e741c9808912ce015c2ea400b978208ec282817114f1000e5e2800312fe00ac5e58b79006619342e389e3178e218c3628bc306b6002c5878a8710ee073c533894d062e0b2454d83dd158d002e019802b178a171c0058bc30c9a2f1c1ad8df10b3a38ac1688037192239b42a281ff04a62af47a28bbf1782377444e8327035a0e0407b84c9060624ec1d08f8107ba3bd45e48f0b1f9e2d74093844d113e119c2978359145a0ecc23840338b3a002c71582d100562f2c01b8c91178a2af47a2800312fe158c1658f5909aa2f0c01987c9174627bc4f68df11782377416b889d0702221415d8bc91e1603fc7c08ef5089a06843a4846516ba3efc19a8bf50e620ebc516821d01da3f3a019cbc3000625fc5e38043178e2f0c5e2802b17962de4001897f179217e41ad844f056200cc5878a8715322f9c1218483101a1b1406a834300c22a6c37640339792000c5e3800b178a00ac55e85f9089e0f347c0844d0b3a38ac1688037192239b42a281ff178613547ac8f4517823774193889d02da0fe477a84651e1603b47e78033009d010e0d68374806737c41c080f68057000c5e18885005603b47e7402b801638ac0158bc7006e39ac001897f1be22efc5e286591bba0e045e18bc1113a03dc2ce82d1192215140198f45008a3c2c0238bc9089a078477a889f0a5e0d640ff84c918ba119c7c08a2d0766024c0998bc70f1616644f1885d132203a421283d480672efc0158bc70f160114001897f14d22214660402b979200ac00183cb12fe00cc06582ce8067000c4bf800b00562f0c58781cf06b62f2402c8a870682107c0218ddb008a30440418bc51702299c0ea8bbf153220144068987132215c464f85b105920d0c2a085251cda35642ce8e2b05a237c40b38c910a8a07fc1ed80491e8a3c2c6b7832f075602140238087158e2b4c61c8a7d16463e042cc836900663bd43c184750ede0d641b28a2d07620ecc161404380062f2462183d103aa002c0158bc300922efc02680a103ca078c3d1855314de0602015cbc1000625fc005802b178606b45e481d5008a2efc3c58cc104a219bc1e58423009211bc021822300c500ae00582511782000c5e483cb00920f4405081d503da0c9c022897f177e2f0c0d683b5060600ac66080e30aa61c3411082250f4606241c9846f140d0126024800312fe01145e481d5177e05f40284049808a2efc534800312fe2f041938bc903aa01245e1406195922b1c1648a6680a31d1c43b404d808a000c4bf8bbf064e01261da8cc0808b2efc5e280450cb2000c0058bc31e1639ac2ce8e2b05a200dc64885451bba37c41c08bc1113a) (ReplayFast.packedGroup 6 0x25a44be8a3701be001c0488bc909fa10a42dc83b719b222b42e088050b75037e0ef80d5178903664f789ed000e036457d88cf13de27b416b8049000e11645e0803b13ae05745e4847301be094c5e28b7900ce1b34214898481bf02ac00340dd800e019c5e240db93de11cc0ef84430975017e587805e81b321dc02f40d596f2121436640cf877a0c4a04dc09b178502c61288bcb04a6032436540a982be1fe204dc89d178202c42c48ad5046a026c587804900060ca433680cf0e7214c4214809b000602c411a808b05662f240068561179602a45e240cf856604e447585d30b5e2f2c0b982da816302c40c38bc88163058444e8bc115b2026c58780031c0a02c440a85d3155a16bc0488551096502c644e8bc101362f241ce8b0f09062bfa054c09b16f201240018329113a2f0433685310e72154421480b109422c3c3e8834511162f9c054404f826a013a064cb79178902fe4f18bca817b094c1d28bc480ef2f2c42e808500ee08e205dc9e30aa902c6337846f097102be1e78bc881570ca40f4409b813602ac4eb89cd17960adc00340ab813611cc05581c50a6202bc5e585d904a219bc2c6858f0b9a00ac024866f04a222745e0866d1c0a380c11882370a621ce4194815d0b261f9c0ba887d02fe05dc5e2835d05ea0bac468882705e502be04d89e3000e1ce4298842908e622745e08551130a13e45038589072a2e1a04dc0af000e071444e8bc11792182c1e78bc517020d6c02c856d033e026a057cbc5018e02ac15b8bcb16f202b204dcbc90926026c4a28588815b1b2c04981f6815702ac2b68bc881572f242ee848f0d7e2f2c44e8bc106860eb41ce858915aa02ac56382c90e9502ae5bc8bc481532f2c36288cd0752142a053cbc90ada123a051c57f0e05028600180c7005e0944194866f0122211c08789e70b2a0b54651409d90ba2d3a04bcba315f62afc2954095812a0174001409597861b04070835b10fa06fc3fa818e80c303fc030409397962de43ee408597962de40bc4079979621745bc89d70d95019e0418bc7018e020c5e3802f01220ca403380ef0b5e2f0c0ac8b7900f221843628085035a2f045878be6810b020c5e3806717860ca418f40798b5e1032033c083178e00bc5e18329012205645bc808f00ce01e4042835b0431023e12985af081902160d68bc1068a2c3c5f38c128107006c5e14079818202f414e401b90ba2de4024801b000602441548079068202143ee86cd13da27bc16b8763154a2a843cd407990ba012400d800300f220240418399033a01ea041c0590092006c03c8b7910ba0aa4001809100ce01cc10b8213183e0d9c0414085800601240ce807101de009457c8b01150e2afc5e081b30b3501ee4048b7900f5020e404885d16f216cc387807a80e702f4039407b8fba292454c407996f22174024801b000602445e0833902e201cc10f8059042e10140d9823d153901ce02480c105520a72024c02f0059006e305805910ba008c00f8b790092182c02c809100e619bc00d819d00f1006e33780910c16006c5e0407380e6024442e8b79055201ea024cbbf000e0dbc15487cf00261e3c0408bc10092087c2f682590e3225ba040c78b02a2084203cc85d02a201e203dc60b00b2006c5e0815100f302a410882c1073101ce048860b10ba2de43c982a9060e01cc00dc023003e006c19c81710362041c14e40738e662f02038c339037a0e62033c0eb00cd01be77a844d08da1d3a034c0c7049500ce1d88779023600cc1b8403b8076088c0fd406781e20a72031c6ad067d01867158bd30616068202fcbc106722afc3b587a680b715445e38137016205a460140458192092a01ccbc300060f5c5df853f08ee2f2450080df01b616444878bc10cb22f12016cbc900be000c02d814700062f0c305805f00b62f1c35f81c517822c3c3f18bbf11f609441e780070e960d6c3c788b500b20b24016860501ba0f4c01c85910bc6251402282b3076e259a02dc05f0006016c35f86bd00c5016e5e1805b000606c42f6805f079e001c24d858d0b1e0184031800906b61d9a031c05b00ce2f1202dcbc3177e1e2c5e0880900b616d402c80030c16017c003806305660f3c1e0806f03aa07144b980f500d101be5df878b034e2f12034c5711341018e4f282be80b7018c02f800300b61afc35e80671789016e03180031786017c5df878b11ce001c487858d0b1e01a43b68a69139a1a9c02d8aed00c22ee2034c00300c62f0c0d8805f121e163c5df8bc500e2181410f802a80cf2efc5e180970006182c3c588e7079e001c5c0899d108a0f9c43a82d7138220441b3894d0592268402c81cb0ae207f2031cbc100061f8c4048bbf0f16239c0038bc30c162f144ce81a7108a10bc1ad81c50fde1e6c02c8605161e086c03984d300720402030c4770285017e116800680af3efc2b18056805f00bc5e14033823200cc0e94057912e04541ab847c807b04dc01e844b17b901460178bc2809f031c312404d96961a340964047864e06ec39f8628808b25d41558af509a500e65e0871d0dad001e001800717962f241e7856d1786182c4568207178a2de401c8bc710ba01dc3a882a903ae007c0228039000e2f2c5e38bc516f2217403b800317922f0c30583cf115a15b410387510552075c02c8bbf0bda06c410f817103f225ba022c0451781))) (q (q (ReplayFast.packedGroup 6 0xac02580b900ce2f0a025c02b0096093c05c8bc68097094c01580b3049a113c5e280f10d9600ac0598bc501e20934040800304a6029404884730552066465f888b0b26012a059c02b01722f1a052c02b179202ca015c081000603ec19c802b014a2f2400780028057000c07d80910672004423f80410aa219bc237801b005502060408bc281731bec01740b380722f12052c0910cde08540774081835a2f1c0d781ab00061bec01783bd042a03ec001833901222f1c37d802f0cde03bc2a8801b002201040154077800602442a888730ac22c3c57f834115f625fc456842902222f145e3897f06822f2432c8733132e15b417085a909fe10040824073968a0dac735809b082101b605f8093178900be0178bc2806300bc5e140138766004a017cbc900b201b4018802f000604545e08809179202442a88a99161e020406d844b08520372036c093178900c6017811500da2f02017c02f000e19345e2402f80ee04545e0802f17920244305880900b215b40648bc5041a181c078845d00e6029415481c9006202cc1f440319792182c02c856d041a181c05281c9006102ce18680b301720a7a05dcbc9079e02ea03bc0910aa213f45e280f100ed04565e1811501262f1208ac11500ca02fc00384730122046408b8bc4823302fc00380910aa22f245e280f1007201dc3d6803d0851045e5e480f101060aa406f411588ba2f12055c47301562614553411397820ce40b681b6819f202419c8bc080ab2d74264889f00a903360208339002202442a8847f047d030e19c82230a9901fe12c807f01860224337801b04f90076011801c80fb19bc1764017819a005403e40118022005c0674111865200bc423405180a200b204bc097000502b607880ac807f00fc5e44025804a2f1a05bc02d016d027604e8bc081eb03c430140bd986202f2034c32900d103ce07880f2815711cc07a406781562f1a01cc00300ce2f2a019c3e50071004e0198013039900160168004821f004c2ec410d805e284a085c013106102be0578002820f00bc0ae40398072000a07ac39513e6281a030ce2b00c103ae3b480eb08aa03d41b841019be2012432b40fd9be201247158360805f00bc01640fb805e00b207bc02d1c56167416840f58232004c08640db81b62f2a013c0271795020e0418bca80f701ec5e540f3861e2f2a06ec0dd179503c65bc8bca80af004c02b40eb8026045a02ac01300a903a63d98bca81af004c06b40e397ce2f2a070c0130cc103564ac8bca819305445e540a980261be2050c485179501d64f68bca80e327bc5e5406593ae2f2a031cb531795016e5e5886713be1ada021ce6b178e2f046ed8809084214ea012c003008602aa009c0130006016c01289d70146004c001817302ba2f1c0318bc480b71544009805b17822c3c0128b5513ae1cdc2e98065004a004c5aa805b178227440018535072a028c4eb80910cde0254194815900e225fc5e4891f170901965e38ba300ca25f45588a8c80e32c3c5aa8071169e032202dc0130006016c5e3855100820282038c737138e2bec0ec8a5280b700944eb8063178900960098003014619bc048802503220ce45e4846f0152006c0cc80410056056403a4025979203540518013000619bc23780910152006c25c8bc1174625f44bd80250912036402d807101de321a038c01317822e8c4be897b0912000c0ce807081b30244337832902b2031c33940d58146004c001866f08de0244054801b09722f1c128832902b2031c4f485948153004c2a8800281032c3c54c8aa5032d01d65e38083178900ae07d8670803702a425c4013803601d45e18bc9178a004c01582a3056e1fd43c0885d024a0a34046866f08de024402d8cbe80572f241e780750ada2f0c02c80130056001c4f18bbf17920f3c00d856d178601643058bc510ba04941b7857d010216bc047849305d900ae147858f08de0354253401b97922f0c5e280131782051c00d8049178201d45e487f508fe12c200dc007121e0fb42c7801b005501d65e4858d00e903563058bc704a207141cd83490502253a05dc3b712cd028e017802c813b0ce40d885a118b5021605d8bca8073025435e803880e70ca42d4406396aa2de404e403b812215440908781111500d60e281c7035a2a645e0402793c62f2401a80d9004e2f145bc80070652024412980730046007c30581c5009200ec2d7829d06b6260a01dc035178a2de40038253009205743664035804e2f145e4808301b207140558006804f01240038091065203840138049000e03640e2815d065202144eb8bc1007610a40318bc90c1607140488473049a093c135803507d212e41d1838f01aa152c17482e50132028c1204085974e2f1404280aa81c30a9c14e8253178a2de415440a38ad62a3c05140df811e32fa06ac091179210a414d84b7071e0c6416c408f9792182c0d140278092001c0ae80910652023c01380071792275c06c8473178a03545e282ad038a01240ae832907c6222c5d380850155035606a8b79038a0ca42a883b70892111c453851905ca19d4154890d06961ae42d240d59792182c02c8966811f0a9c14e80c9011d009e0038049179227bc06c89ed08b2057401380df0b5e03545e240df800e02441948049053e094c26b82c90e9503664eb8bc901ba27bc4f68049000e057423980d912fe) (ReplayFast.packedGroup 6 0x340078001024a2f043058015009600ca00bc00d17860004305856d00b20834007800d000200545e18125139a2ee45df811313b500565e4856d002a003c00b8bc1001a00042f68bc30362001c02082dd17920f3c305802506722994586856d040e00641598bc50c5a294c4ea89d90ba60cb416b87d10e2620dc0f780d0802b00340008015002e2f243528bc3178206c43588007067200e42f6804105ba1f2c0fa83cf0faa2f6c305820700322f1423787c7003a174c5748ac9068611044364025802e001c5e08041001a00045e181b10bda0b7400a833900721f2c3ea8bdb12fe2f244b48aed0ba6007600680010d621a940518ad90cde00bc214825b0c76223a00bc00d178600040928bc8802b00345e18001179204940038bc10c8a2d2408983cf0b1a22e2006c46f178e003435f8bc3021616342c7828e801b2f243378bc71786000c04881070222154400b80b5004a25fc4b4801d002e2f1c0018bc31792003408380b5002a1c9200ec7a90282247c5c240178cde2f1c12880e10cde000c0488bc7021a1aa45e486b505c61544012897f12d200f4012896912fe2f1c5e48bc300060034051866f012204342a881110652094402181c7037e2a941de80170aa202443378bc301320074456829a802f005c49e8391071613bc4584043978e000c5e1825100cd00f655f876b082d00965e38251004a2f0a019c5ed024a00640194035814600442a8807e80672f241e7805280630d6c2ad402797923c2c0134029899e035a013cef5005100665e087a30139004e5e081b1000e02440208c790faa32fa007c095178e00040198bc880032f0c01e8055178a028c00c801b0002009c01a80ed1f9e0144399806b03361e444ec885b029e039c785800f1dea03f47158df1006232446ed8d6f17fa01845ae80ff1792016400188c100de113400c801b115a120c2b68967040638fc1d183b717c601cc44f80810416011473586591006010c6ad83670ede135430381db09ca01343938f5918c609b40094045927a1e3a01ac001161e25fc608402780022c3c013897f1821009e02280a3000600645e2803d000200d4034817106722f24028879110b601640278367080a03040488026809f200c3d5878e806b2f242228059007a259a000c05517920004027803517820114051847f000500d6227805900ed00060018bc100820ce401e8bc90032006c00082b1035618840b68039157e030c0078097076e0a6c478897f132e2d6c166803500b630da000cbc90032021c0018bc102e2017c000897d15f500065e080550006011419c803903e2000401e8bc513921bec03d4087876e2f2402a803d089e01644b3407b97920164051817100060ce43d58367080a0304048802680ef00645e483b7007a259a034c8ad0535016e00d80030a8e29ac52b40358ae200d43ce403d80aa2f2400d8003068200f4227843105622024408870117860fcc1f88620807b0d0401e806b178100f61a08bc9003201ac01e4055808a1fd40014051961e1ccc51b8c10809f000c40480cf17822e4401c4045803603a43c6401980322f04587880900062f0c60888f112f62f245e28733132e013c4e4880306ce04d404f80590b7d00c66ed86228033000c02083390032151c0224027853a30ac1534019801e000c07d83390c5a00c44908ef5013e04d40138e3f003211cc028805b179101467158d6f0d3a0b442c280311f0211b47e78bc31be22f2478589bb04c2113443f88410a8a2d1402a4019801e000c19c862d178a022c020801b00a204d404f8d6f0062294c52b897b12fa2f242b889c91786131402c85631be2042413088031bba3efc00c405b8ada1f1a013c00300820ce40258547008900665e180491242008400f801901fa38ac6488f0b113a37c40018d6f009e03b40258bfd1c7e39ac7e78f5901fe10440398545004d00f65e1800300820ce402d80590fea15b410187a3007a0a6c01c8171036607c43d383a3193e080202dc01b0d422f12007c01b00b62f240078c251781016e3508bc4801f003c024847f0005003e02d8003178600043fa81f1001e0a3202dc05b184a2f0202dc07b0006012400d805b08fe2f24157806907c2006c02d8bc30006034c47b807680b728c402d4081841604aa03dc2d712d22c3457d407797922a443fa8b8e80d3006c3c889d90a19009e77a846d1f0214245f1870508ca1a5c44f80c50866009a025c551067218b40458135022a028c066804b12f62f144be89c917922734020805114ae0414034842d101e2f0c2d98059013e0422028c55314d20412025c9cd177233042a9898c80732f040b88c74805f0f3c207892880573d1426a8086804f1cc4025401b803600ac013802f178d00d65e4844b18e500be5e0802f00f62f12013c003018e2f2400d8035017e037401340358072006c5e1803501e62f1201cc051178600e405e801b00062f14326806680a32f1400d8bc91786037401380b10006024c03340279786000c2a8801b00562f04587802701c601d4038817300a100e65e18bc90006154400d802b17822c3c5e2803900ee009c0b980e300ea01c40284077800602b45e240518156201443b8429154a10d200dcbc300562f0400d880900ed006e001805101222f1c128866f08de154400d80d9035101fe23f83bd00fe0a32025ca8501d500ae5e480810006)) (q (ReplayFast.packedGroup 5 0x1e00181050b2a031c0c5400580061544239800f09f1000e0018bc70082001a001c00500ba000a002cbc300862f1c04d8e6d07ba3f3c00380171f0235bc0168e2b01ee000c6ac8bbf06b600dc6ed8623000a32440ff8545099200940198f45001a2f24226803f06d23c2c77a8027113e00ac2978359145a0ecc005816b0ede2f1401e819f132200246f88a8315ae098c3c14009807e2f2402c80030c16001c00b80af07ba00245638461052a2bcc528403f81962f2402c80030c1602bc0218bc706b607142b6878f007d00de5e48043178e000c0168007002e02c401b86ad0d720c9c01985af015e182c02c82a512cd010e0038040800b38fc002400980120fba020c00900d900f600480f2807300240414035801201e2019c009010900c600480f080170024005402f80121b2a014c0090c990096004895e8047002455e40218012035200fc00901e9007600480a08033002403a4017801202fa00ac00900e10046004845c801f0024032400d80c600260048df1014638ac71f81671081002600a846f002219bc006800100120964044801c801300440068009178a1ccc0078987055a0054237866f0002164408780170022003c4f28009001a27843fd8bc50e66206c47083e6802f158426584cf01ae095424b80e4801f004400784e3001a00045b98bc2801f005c00a846f00222f14337800d0002035c129800f0f221dd40818560801f00340048bc50e6628dc00a800d000219bc23780d7002e00245e2873300222f0c0078571142e2f243058059041a03941568b6d072a268a007c017002a11bc0068009178a1ccc008800f14b600642a98291140e25344df4019801a000415687930fd602a200bc00d000219bc2378011099e035c2658bc31792196c05340099786003c00680011792182c08080a31c5603f41698c9100422f4c1c483db1e162f040d8889d1bba004400c8bc5002a3d147df8df11f021f542268017177e07841c08ef5004e00ac39880091cd603e444f852f06b228b46b78023001a2f0c00087d50032005400f807c8047060c0118e3f02d602dc1434009802200340008bc304a21afc0048030802f005c5e040239f7e04c413c8fcf00ad00860068001178600645f1808e803b00a42b04011802a00340008bc30cde11bc00380110122276c04680de8033008c010800d00022f0c5e4860b00b202ea00bc015001a00045e18781006900565e4800d178600040928bc1002a094435f835b008d0056007800d178600040928017178225a400a8019177e182c57b8059139a1e2c4fd8a6907762da4579897b12fa007400a82c90b62286a00ec40506ce20ec2d940199786) (ReplayFast.packedGroup 3 0x80231789000600180070012006c002800104a6308c0338bc2800b00145e28031005d0026001801b00020a8c5e140059786000c0008007001e006c0e2800504a6019a002c00f08e62f1401880050006001c007801b038a0004004888b00cd002600180070002003c00d8009038a019a004c003178a0ab4018800f000e006400e82a9003611cc01d400780022f1a002c00301221544154812080032f0c0018bc5002200c40178019002a01242398035000200a415480130ff61ccc0108399003e0ab404885510242209c00280070b7200e45e44007800e0414077888b0bfd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a40800400000004000400000000000001000a020000060000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a40800400000004000400000000000001000a020000060000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a40800400000004000400000000000001000a020000060000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 54, 77, 85, 87, 100, 158, 174, 206, 219, 226, 229, 231, 235, 250] 0x40008a40800400000004000400000000000001000a020000060000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
