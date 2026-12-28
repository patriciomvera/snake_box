import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15687c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c61cc35863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x17e2844f88f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12581a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822c4578ad) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23a473869)) (.fork (leaf 0x1722c454889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2644a893) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21e434865) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1662ac51883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235469895)) (.fork (leaf 0x19a2744680d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc2a835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63d479873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b22844c889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x15a29416825)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x63e)) (leaf 0x118a2f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1822844e899) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x1922a444809) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622b448831) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61cc31833) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1161ab) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16e27c4b893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1822e45a899) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3646b897)) (.fork (leaf 0x12223c46889) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x2023c470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1cc33857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c237c6789f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbe15c27847)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(finish h)⟩,(conC h 11 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e639c718a3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x18628c41803) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc48831) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762b45588b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15222414809)) (.fork (leaf 0x1822e45b899) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc71873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1762744d88b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239452865)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0x15a2744688b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d439865) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x1622b45288d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c6985b)) (.fork (leaf 0x13225c4a889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a232463889)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11b806))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1a22c448889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x5d03a)) (.fork (leaf 0x17e2dc53837) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ba36c2e85b)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [45, 46, 109, 110] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15787e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1be2844f81f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c234466891)) (.fork (leaf 0x14622c41803) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc54831) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e3346588b)) (.fork (leaf 0xde19c2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239454869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2744a893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x14620c11803)) (.fork (leaf 0x1722dc5a899) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b23544a855)) (.fork (leaf 0x19e27c4888f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d459895) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0xcd593242))) (.fork (.fork (leaf 0x109147) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1c22844e891) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x15623c45883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2d459893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3344684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c678af)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be36c6985b)) (.fork (leaf 0x16e27c4b817) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111b9) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e2bc538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c69857)) (.fork (leaf 0x14224446889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7)) (.fork (leaf 0x1722dc53837) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e29c4782f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2844e895) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd619431843) (leaf 0xba16c2a853)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 27 1 2 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x2b9)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da39471865)) (.fork (leaf 0x14227c4e891) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15224444809) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622b454831) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61dc39863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1101d9)) (.fork (leaf 0x16e2644b893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xda1341680d)) (.fork (leaf 0x1f22e45b899) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b43584d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ca2b452825) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c69857)) (.fork (leaf 0x11018f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023fc70881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc33857) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2c45782f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x17627c4d893) (leaf 0x131832))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea394628a5)) (.fork (leaf 0x14e29451883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x19a2744888d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762dc59893) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1d439835) (leaf 0x120890))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1da2c45688d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1422741081d)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1d22a453889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a625449883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e434839) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023846f8a1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xea1cc32863)) (.fork (leaf 0x1fa2f45689d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1887092ac)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1d436865) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718a3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043e841) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1d22e454889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1aa2644a893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x15e2444788b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d432855) (leaf 0x121812))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762cc4d83b) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744c821) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x13623445883) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x112a23)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1622b45582d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f22e45a899) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c69857)) (.fork (leaf 0x16224447889) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0x123896))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1422744d88d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b5)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ce38c51863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae35469893)) (.fork (leaf 0x112a23) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61d439863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3946686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3646b8d3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x129822))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ea2e45a895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21dc39857) (leaf 0x122894))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2c45788f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 2 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32849) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3b472865)) (.fork (leaf 0x1121a1) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e634c49853)) (.fork (leaf 0x19a2b44688b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d439835) (leaf 0xc8589310))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4748b1)) (.fork (leaf 0x1622b45282d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644b889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x1622a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x12e25449883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x7506a)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b859) (leaf 0x124898))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x116a2b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d45689d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e639471863)) (.fork (leaf 0x13e25c4781f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233448851)) (.fork (leaf 0x14624c41803) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822c457831) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c437831) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e2b45588b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235464859)) (.fork (leaf 0x16a2744c895) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12222408809)) (.fork (leaf 0x1722dc5a839) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19a31461845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea35462895)) (.fork (leaf 0x15e27c4788b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d42a835) (leaf 0xce595242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1622bc558a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1762744d893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x720dc1a833)) (.fork (leaf 0x1f62ec5583b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x202304588a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d2394628a5)) (.fork (leaf 0x1822844e821) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x10d197) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce33c63847)) (.fork (leaf 0xda1942682d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c4b857)) (.fork (leaf 0x16228448889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x5602c)) (.fork (leaf 0x17e2dc53897) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x17a2744a88d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbe16c2b853)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bd)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde1a433847) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ca38c62865)) (.fork (leaf 0x1c22844f89d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469853)) (.fork (leaf 0x15226444809) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c456831) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da344668c5)) (.fork (leaf 0xe618c29833) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x10f1ab) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x16e27c4c897) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45b839) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c53867)) (.fork (leaf 0x1171a5) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be3646b897)) (.fork (leaf 0x11318f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x2023f470881)) (.fork (leaf 0x16a2944a835) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e2ac5382f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba15426845)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21c434865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39452865)) (.fork (leaf 0x16629451883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1111d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc59833) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1cc32835) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1da2f45682d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b22644a889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2ec5583b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a62cc49883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e2344678c9)) (.fork (leaf 0x102a03) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x202384688a1)) (.fork (leaf 0x14227c4b88f) (leaf 0x133836))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee1cc33863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1568fc)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xca18c22825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce394718c3)) (.fork (leaf 0x14227c4781f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0x2022043f841) (leaf 0x12589a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622bc56891) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1d22c454889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c4c859)) (.fork (leaf 0x16a2644a893) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a432849) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c62ac51883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235469855)) (.fork (leaf 0x19a2b44680d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10f1fb)) (.fork (leaf 0x1e62dc59833) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be3446784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x130830))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xea1941a825)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee19c31827) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1c22844e899) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635469853)) (.fork (leaf 0x11e23445883) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c456831) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2c4568ab) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea1541a815)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1da1b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3646b857)) (.fork (leaf 0x14224447889) (leaf 0x12a824))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x20238460881)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2bc5582f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422744d895) (leaf 0x106605262))) (.fork (.fork (leaf 0xce19431843) (leaf 0xee19c2b847)) (.fork (leaf 0x1822f45d89d) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b3)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e639c71863)) (.fork (leaf 0x17e27c4781f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10ea1b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c457831) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x19222424809)) (.fork (leaf 0x1822e45b839) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722d452835) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d432835) (leaf 0x122814))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x10e1a1) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69893)) (.fork (leaf 0x19a2744688b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d439855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4768e9)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422644b889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232463889)) (.fork (leaf 0x10216d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x15229c52889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x340580a012223846010) (leaf 0x12b826))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x72064)) (.fork (leaf 0x17e2dc4b837) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x124818))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x20238440861)) (.fork (leaf 0x1822f45689d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1578fe)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca19422825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be27c4d897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e234466891)) (.fork (leaf 0x18622c41803) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1822c457891) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762bc568ab) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722d459835) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432835) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227448821) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0x19623c45883) (leaf 0x12789e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc658523e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f637c6d85b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1a224446889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x87)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422744a81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd619431823) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2ec5689d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bb)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea394718c5)) (.fork (leaf 0x1822844f89d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635469893)) (.fork (leaf 0x19224444809) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822c456891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e61dc39833) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345686d)) (.fork (leaf 0x10d1ab) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1111d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc4c839) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e324638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x11218f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2d452895) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc2b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x20230440841)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x15629451883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10f1d3)) (.fork (leaf 0x19a2b44888d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1cc32855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1da2b45282d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1722644a889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23a473869)) (.fork (leaf 0x1622a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a625c49883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023846c8a1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xde1ac33863)) (.fork (leaf 0x17a2b44e83d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x188f0a2ac)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1b432845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce39471863)) (.fork (leaf 0x17e2844f81f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233464851)) (.fork (leaf 0x12622c41803) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622bc56831) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239464869)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2744a893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1b435863) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2a4528a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3646a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1141fb)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d432835) (leaf 0x121892))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13e2744d88b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xde19c17827)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1822844e891) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15623445883) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2d4598a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11f80e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2b4558a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbe15c0f817)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae34c63857)) (.fork (leaf 0x1a224447889) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x85)) (.fork (leaf 0x1722dc53897) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc39857) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x17a2744d895) (leaf 0x107607262))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb215c2a853)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b7)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d2394718c5)) (.fork (leaf 0x14227c4e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b6354698c3)) (.fork (leaf 0x13224444809) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da374668cb)) (.fork (leaf 0xee1cc31833) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3945686d)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x10e195) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722dc54839) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21b435865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d44a835) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x1de2fc588af) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1762744d81b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32829) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da39452865)) (.fork (leaf 0x1141a1) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x15a2744888d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762dc598a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d439855) (leaf 0x120810))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1da2f4588ad) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b235c6a899)) (.fork (leaf 0x16625449883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x79072)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a859) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023846f8d9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xda1ac32863)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18c7112ae)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x18624c41803) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c457891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436831) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646a899)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1322240c809)) (.fork (leaf 0x1822e45b8a9) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1722d452895) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de37c678cb)) (.fork (leaf 0xea1942a835) (leaf 0xced96242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1622bc5582f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62744d893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239462865)) (.fork (leaf 0x1c22844e821) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2444688b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc758723e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2b45582d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b634c6585b)) (.fork (leaf 0x111197) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b42682d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1a228448889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x5702e)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee19c2b837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe619431843) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2ec5683d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2bf)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ca38c52865)) (.fork (leaf 0x14227c4e821) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x19226444809) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61cc31853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1181ed)) (.fork (leaf 0x1131ab) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45a8a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3646b857)) (.fork (leaf 0x11518f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x2023e470881)) (.fork (leaf 0x1ea2d44a835) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1dc39837) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xea1942a845)) (.fork (leaf 0x1822f45d8b5) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a432849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ca31452865)) (.fork (leaf 0x15629c51883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1141d3)) (.fork (leaf 0x15a2744680d) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ea1d439865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1722844c889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xda19416825)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d22a452889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17e2844f897) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x2023c440871)) (.fork (leaf 0x1822fc5d8af) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27142ea85f088c30b54219885f11d5117e5b7813b08fe0ce222ecb170eed115e16d87330c961912229cafb15b9113e5b7866b0de111161bb837305a5110e5548aab0883060c5b7443f80122cdc5528b0f16ad10f63cf84328873239c62088ea886f2b8c6278ade886b283c50882d0886723dc47882d4886327644f28b82885725d44bb82d4883f19ac5088644883b21545388a4488370c5c18a82ce883328345b94417860a0c041674415a02240821abc3571ce9104e1ab8e7288230d5c738440f86ae39ba206c3571cd90c861908d8c88170c846c5440986423622203c3211b0d10161908d84864f0c9c6bf4403864e35f2200c3271af50fc61938d7887df0c9c6bb4331866235821f6c3311abd0fae1988d5c87d30cc46ad43e7866235621f2c00b1aa10f8e1ad8cfc87c30d6c67d43df86b633e21edc35b19ed0f661998cda867f0cfc66543d7867e33221a8c35119790d761a88cba865732b41ae832b193d0ef61ae8c9a876b2d9c2ca43ad96d6155a1d4cb1310d6297a1cfc91912460f141c7438b96de1bec60786f886230c44167437b90a629c444143619d0e21b474443579cd20004735433983022dba09ecb690ce204f219accd300f23352198cd5505b6355a193cd730ce235d2191cd6317823592190cd8105c6360a05dc5d701762dc2089cd411a7e2ee468b40d981b234aa005c00b1a7634ac18e800b06b20d6c69d811319da33f4687800b06b60ccc69d81131a7a348c6928d171a1633ec1b08cea863b34045db8d02822734ac6718ba919c9002e1bd811306b633fc1ac8cf106ae338419f8cd106460c841938331066a0c74005901f203a3182005c00b18dd0c7618e8c7c866b0cd4643433186623252193c32719490c861908cb486470ce4661411386b60d64199833f06a2344c68a8d011a0633f46768cef19c633746658cbd07160cac1918c9d193e3264646811319150e2e65680dd194d0dee1ad83590666349c6948d1706be343c67e8cef06c3336c6698ba119a90d7e68b8d011762340a1aec35d19120b5c645435d864632321adccf305be33d21acc33306ae337a199c35906b60ccc1958323195e32c46548c9d193e3264646811119150d6e1a88cbe86b30cfc666435786ae0d4419c8cc086af0cfc6674351996e000c65c433f998a0b64663433986420ccc6594321864e0c84651432786620c9c6494331866a0cc46424335866a0ce480e901b18bd0ce60058c6c866b0c7463d433386420cac6504321864e0c84648432786620c9c641433186620ccc80d901918b90cce0058c6a86630c7463c432b86420c8c6474321864e0c846404327864e0cac80c901718b50cae0058c68864f0c7463b4323864231fc1918327202a404c62b432780163192191c31d18e50c861908323202e405462c43238016319a190cc75063b2da4638400b96ca318a004c009180a002a18dc0091806002a18cc0091802002a184c00917fe002a17ec00917e6002a003c00917b6002a002c0051726001a171c0051722001a16fc005171e001a001c005171a001a000c0011716000a16dc0011712000a16cc001170e000a16bc001170a000a16acb6b16ce2dfa169cb6916ca2df2168cb6716d62dea167cb6516d22de2166c00b16c60022165c00b16c20022164c00b16be0022163c00b16ba0022160c00b16b6002215cc00b16b2002215acb5500150ace5a8800a85632d3c00542ad9652002a154cab500150a8e4fb800a85432204003429f90fe001a14ec87b000d0a6643b8006852f21d4003429590e6001a149c871000d09be437800684d720fc00142699076000a12fc839000509664198002849f20b40054241904e002a111c8250015087e411800a84171a1400341ff8d06001a0fac681000d07ce33f800683e319f400341ef8cf6001a0f6c679000d07ae33b800683bf19d400341db8ce6001a0ecc6430005075e31f800283ab18f400141cd8c76000a0e5c639000506d62e18006835f170400341a58b7e001a0cfc5bd000d05fe2dd800682fb16e4003417b8b6e001a0bcc5b5000d058e2d9800682a716c400341518af6000a0a7c579000505362bb8002829715d400141498ae2001a0a3c56f000d05162b68006828715ac00341418ad2001a095c567000d049e2b28006824b158c00341238ac2001a08fc52b000504762948002822b149c00141138a4a000a088c5230005041e003852100090406003851f000903fe003851d000903de003851b000903ae00385190009039e00385170009039600185110001036e001850f0001033e001850d0001032e001850b0001032600185090001030e0018507000102ae00485050015026e0048503001502662478008812f1234004409587b60022049c3d9001102461698004811f0b44002408d85960012045c2a30001021614f800080f70a74000406d82a20012034c14d0009019e0a2800480cb0454000406382260002030c09b0009017e04c800480bb025c002405b8126001202cc08f0009015e0468004808f022c002404580ce0002020c05d000900a602d8004804f0164002402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x612014c7991705009653b8a7d1705008e01280230052053c1e280f9005a00c4261802f16da00cc00182d7001a03f440a84b30aa614645b98853109613ec2ab89e90b960ed416a85bd0ca60b4425f85a1049617a430a43b58c2e12dc2fb4283886622ba125c5c50b4215fc2528935071d09266e48dde845f38441178e1281fb00bc5b684b3008200bc0148025004600cc0a782d700620f142e180fd01f22db4235824b0296305414185b1076a1fac3fd8b7104921d0c212446b8066009401683c50986010401780290046053c16b85c301fa03e45b6846d098a13e440d87fb16e209243a18424876b01e407f8b6f098607bc1da853f09862db461a846b04e216cc301831b0aae172c4438b3116962aec269446b8aee155a1dac5ab0e761cfc39584fb08d60ed42cb85130d361a5a269c9e913750a0e3338b150b7616ba125cb6f16da092c0ef853f0c0e134c14185b084971fac3fd8b7104fe092a303cb150cce14fc294877b0e8216ba302c2c505d9180e5858b11099622bc443855681fb03f45b745c396de00940118029029e0f1407c802d006200bc5b680330b861fac3fd8b7104fe092a2ffc59d0ef917ae33685ae8b87130c2e1855681fb0a2407e45e796e21a2c3ed45e596ea0fcc23e85268bbb21ac55484ba8bb32dd41f985d788fe149a2e1c8870b9622bc2f986170865170612c8269115916fe40a85a10e82142a2decb6d0dfe1a2432386c48b772db4294820b0fd61fec3bf8b710e860922281cb0b0a0516e62c084a48b6b09245b844258b6e2dbc2da8b75084a11222dbcb150cce1ddc3bf85a1041616ba2dac47f16e916ce30d8715105d16c65b78189178e11022d7cb15086a16b65318c4114cd14fe29f8b6c898f075c26345ab96da077c29f877e8b531a3c2cac64d0c89149e2248b7489cf3f241848fca89a32ce45ab44b782a605f430a44a796e209e427342ad9e460de4792414f89a200bc012802d0066053c5d38b6d00620b5c04384b30986155c44388af11e62db428285270ad620645b88089094e1fcc3fd87f9049207141568663086605fc2c8877c894f0224293856b10322db426184bf0aae221c45784b709a6198c2198581094e2dca2c8cb0b1622132a25bc17f096d162e5d280f48afb2b7c61b8ae48a4f130c5b687eb0d1607bc293855787262fa41c744d1805e2db4259802f00520094011802d00662e9c0a7855716da11b45d2881916e2022426887fb04920714285457b9df23c2a2bccf6305fa3d92268c557004a008c0168033005200c40178b6d174e11b45d28003029e02245b88287098617bc25f8579110e22bc47884d10cde134a2b2cfeb0ac915e61c98be9071d15d642b8b728aaf00940168033005e2e9c5b684b9071e2fa41c9450d84fe03d2264c9e909630c3c1c74491915e23c426884b0829f0b5c0018025004600b40198041005200c40178ba716de12445b68575050611b45b782830ad62dd45b78283088211e4241852303122f1c221867109862db43f5856902fa181430084bb10ce218416a84c9098615a430285c90d1e1eec168814f05ee155c1c744c983de2a3454c8a9b099215a430e861b0ac614322bac025004600b40198041005200c40178ba7092216a407681890ce2021c2478b15048e1d0c3bb449196de03d40448ba504fe0a445b88575092115de5b885d5167a1f5a2bac4c316da1fac259873b162a123c3be81df02fe10cc457888705ee0e3a28bc5171fe9159628b8ff28a1b14342b2457194de29b45c1428390260a0c5b844578d1219ac22b456f961e2c1c5c1456d853a0a7c455456b96e2092c5e782468ad31fac2e485f284df09bc14988aa884b2dbc21284210309159e3c387808acb1fac2e485630be605f430d861d05aa2e0c4308b0714fa29a22b1cb39161e20445ab450d8ac62e0c2868a7f14cd158e2a28a5f14fe2c3c5c1456190b22dca0f7cb6d0d8607bc3604557910e26ea294c52916d9151e430829d0a8b298462a8a648a7f07d40f886be83bf077c5b6452b8b8a15fa294c1ff03e61afa293c5d5110e17cc457817d0865149639686448a132c7c284452396de121422045218e021c145c1451f955e112228ec8ed181e23aa28dc1bd095d14664568c451155145e7f783191fe114563378a5e83bf076c0ef86be8a231d1c3a282d08a1f10d456d450d960e29542658b83151a1c5c55b450b962a1426337877689af24b426b45078faa30dc3ed450591ea2a3445742ad89a61ddc156850396222e0a27dc7410e7e0b4227cc7eb0b9217c227bcbed072113d62e785f0872f27141cb44e796e2073c12344bd938a12f2248cb6d0fd61242263c1cb0d8111b626184c70fd611b226bc92b05a106260c48b6e896f22bc25b84be89a71e0461a877889a306940f882d4899f1bc461486f2899723cc47a8b828993106422544c796e2092c07a87fb098b17c460c85ee8987275c4e28392897f2db43608c290d7d12f64eb8303072112ee4728c4511c512e63f58462896f07c421944b395262dca258cb6d0d7e22bc0fa8432872f275c17b8396895b215c57a8a428957092c5b844a9983e129e32682d1110a212c4564247848e2dc2252c9330e82173c2bf449188c60e3c5f48392891f1cec58a8776891b24c4168448b863213ea243c65916e511b623180f5072617244eb85f088d7221442488ac88c7) (ReplayFast.packedGroup 6 0x101e203840906c23a42204c6851d3d101e7518eaa8803100420383611d1d101e3428e9c88033a8c75443f187e210041b08e8c88031a1474d43f19d463a9a1abc35707e214b472c43f18d2e399a1f4c41307d214b472b43e98d2e39921edc41107b614b472a43db8d2e398a1ebc40f07ae14b472943d78d2e39821dec3bd0812029c6b58400877b363c6ca435d86ba101c1f883e91ad10d766c78d92866b0f6c330833507ae0d741de869a8c87281c5b9463b9f7e2aac7e045859416193c39986448923069424845139322144a2aac2d9010215522bfc001111e219c420406f85b216142bf406b85b201bc03543cd879a267c1ca46078002190a301cb71167a0f622d7c2d90c75165e11481210c0e180a2cac2db0b2913465368a6f0b5e165a17ec2fd130e27fa004c00909a111b62e6846c899327cc264474b85b214aa252c2d90949158e004856286f700141bd441f85b6107a224c44916e91d261b48be306d50d9e1b68ba706cd05a62f98c130bf1059e5b68167177a05a2263c4c716d9162e2c580f888af284422b45078a0e2dc204ec2df01391bd637a8b6e8df71bec5b74743800e20ba37bc6f716dd1be637c8b6e8d931b245b6472380022102184c309156d1c7e5228b7286330c6459744ff800a220a18dc31b09fd1c763eb8b708e371f4c5b8443f93ce10fa152c001054915ce00185728d0f0bf44ff411785b6045a1eec2fd07b90b8e17186868e2f0b64035471585ae00aa0c2c18516dd0556171815482db05b45b6471382ce2db2387c16916d905ae0b58b6c88a311445ba444b88962dd2226c44d16e9191616d86448537001c14d470b948e2dca383ca4916e51b163628b6c8d7f1afc5b646c78d8e2db2360c6c116d91c165258b728e030c6c5a546fd80122d5a35dc7d916e1150e5208b72849b09345b8450185b215fa1f5c7db16e10f7e3ea8b7086a31f445b8431d8012140201fc03f0a862db2053c3eb014e35240898d3f1a82352c30f8d2b1a5e346c1a88d010176340a053c6bb07be34ac18e86bb014e0d4468e8d0507b6198419a83d706ba1a6c1de8c97172e326218ecd171a360c741a840a79a02029c68146f3836e1bc613d825080633c8c0188f248dd72dc43e98c2d0fad05960b28b6c86232c5439d83108dcb02dc05982ce8dbf1f9c2c985f48dbb2dbc09a83388ad314f42b446d9967a0e3a36bc289009a03c236acdc30e0e3712256c4ad16e51b4e00485008da3261c4c78b828d9b11445ba469b8d3632aa1efc3df1a6519fe33f8fe48d8719fc7f146bb87be34d219ac33519ad19863308ce68d6f06543898b6e8d6b1bcc5b742ef9dae0bbc76c418385b20c140c146ab9c221e3470946a79e4625e479246a38a8222ca34fc71103660b542f1c00505a514b672782871c99121e70f8e1117ae384a1f2ced711f23b621f0c38f175e0e621ecc5df0fa10ee623f844886bf11ac183839486b702e41284187830e2dba1acc2f707290cce1ce83b907310cc65b8825704990a462d3845c850f0a1c148880f16dd0a1e1438b70864f2dbc33784f886470b5c29641298252121c5b643218cce1e1c3bd40fb9236245c16840d981ea2e9c07d40d586ea0dc45c0400b86461a7c1908327067e35c419883e107b2002c199835906b6354469f8d531a020d7c06a8d031a82178c66a40d599b633bc06c8d011a7e035467140d999fa33ac67d8d111a46036469b43d987b2342c1f281131a3d0f861f2811307c2348c69c800b1aa51a7e6c78d98864736b46d5869f1b360c8c6ce469f867e35b4201840b07db363c6cb433f87da1a7c1ef8d39067e0f84692469f9a9e0f7c6998d2b1a9a35045dd8d3e87bf0cfc6908d1f06be0d461958d06867f0cac1ec8d0c86570f7c34f86a3067e0d4434d832a8d470cd466c469f8cc233a234dcca700aa32a234bce5b000e3972342ce95000a3a5a341cf5907aa3d5a340cb731f6e2a547da467f96e63f8457c8fde8cfb400418d900287c74024004900a87c30f6468883e30cc20d6467643d987c219f419a83d88cfb1984675467b8cde20143bf4679826206340c3467796de064402484408ceb384411f8e128ce713ec2358ada8cc3338c0448ce48cbb34fc6a0862b0c4a0b5232dc66f100a123a0c1c07100d5060644689c50a6622b2033cb6f0302019c0c14659938a14f444588ac8c8f2bdc3958ae28c870afc152464193a2272c5c1463f8f121e1c219463d8b1a1d8231dc9210b1215fa2e2c5c50b8e0b420a4c14905a918e631a87a1099518d63d187a5086518ce5b788150cd213e203fc07f05a50c4656d8c4b15c50c3618683108c5b2be45b946278d862db230ec61905a906ee0dc81bb059d18463f7826716d9182e22c84651701181e5d182068c0b2db4090818d02d5180e1148121041115560dd806a80ab155402a8b6e8bd30ffc1fe82ce8b87116c2338b808b7b241c48682d48b77290c5b945b384560b4a2d7c6270c522e0a2cbca7314de29b453882d50c42188c5c1451b9f3629d47ce4513931a26244c982d50e162e0a27cc6f116dd130e2258b74896f276c4f38b828967139428d44198832149a246c62d0c5e2e0a236c5890be111ae499848c884b222c168424b8ade29a2017cb710fd600ba0a7c47d0c0903f65b888070e761f5a019c7eb0fa500c64c1897f05a900be5b8868b0b92202c283402d978a))) (q (ReplayFast.packedGroup 6 0x16843bb41138656044c1ae498d80e620b24c4cdc30e3237124c3cdc3032a37121becf2306fa3c924c2cf811f21260e04380f093030fb4205495b96de0c9c337895a92ff370c3888dc492f737a46f846f996de198c37c81f50f0125e65b786630efe07d437c479b9c221e6c709484990921c8a4bac273095525c60df81c1059d239e4738c3f11d125a62a488e692cb370c3848dc492c339dc2b08e7892bb2c5c2d3829103d61df24adc1270df124ee407882310223d0c40984111275255e044836292931e144a44955981622ca4a8c7871105253632282d0929709fc07849498f162e0a4a3cf1b1e6124fe5b8827f048d24f642988b0927720647bb89351f0a24e67c98fa2870b0e1416949358d361a0c28b879d07da1594205492f8f120b52140c2811701248e344868d05a124766f88e04921b2dd423f852692171e242cf877c828f14e44578843028e30442fb49078b0e14020f9c5bb03e61c12297c52f064507b610581ed0efd241642b8143915a050c45a49038a7218642fb48fd91a22dd247dc53d152622b2472c5a30a01235e4e9853d0b261fd42f848d1890a149a467c66f0b4e2c7c3bb48818fd62202421c147028617ca109cb731076210a056c213042e0ce2054c0a9015a0b3a453c7e510ca1f72451caab089922864de89c90ae1227e555848511c522765b987071076050444dc1450d7d225e16888750645220e333877e91031a2c3ee487f955611f447147958c86112a3c7c4330f2a1e3a43ec35118561c7243dc59d0c2e185243ccb6f15520c9a43bc5330645184630882570e3921d634a869305a121ce268883b0a6e05a2438c3c5014a0e6a437c27904a12196348868f05a1217e29a832290bb04dc08b485b8236045a414c6e5105121665b98b0510ae1c7a426c68f0b29211e2c786170be9159e3338566908b0b54219886111d9210e5b987050e0e214c32a82d4853b1c1c14e85ba9083280c50282d0907f212c391483d8b3a1e24419c781184e1df2279ca031065067627284f315b5065e0cb819d088920ee5388a7305a920e632183f316e62bdc56e4837909615fa41ac28704f21c7201dcb6d032200ec0b3402d96de00b42204833909e15fa418c2ab05490fee16182a483a71304038834283a3074c0e882ce84db06340c8844484bb0974136871c87f30fec1fc82ce905f05b4416c18d03220b4a415c0b910530f141cd482784ce095c07e48259412282c168478f89961e3c219426b94122194391425f84d6097c52f4823855a3cc2410cb710d161f9435d481f96e21a542f083508d7b1af435786ba881f3dcc7a7840e8f4f3ca479d479f9dfe3c623ccceff1e251e4e76e8ef086c30d84763478d9d663b1a342ceb31d9914b629686848f07385c71647739c2e38ca3b5c6811c011d9e6f68e008eb737b4703467f8cfe377a1f3c3e71b751d366d08dba8e6b0f9c6da46979b4236d2206c40d0f323c02206c3f10f263bca1f8c3d70f1a3b7a1ebc3610d2e3b221b0c36107ae0fc42068e7e86c30d8475a43d78e6a0f5c3c18e448e6b1ccc3b98e2e8e671a7c3b58e188d3f1a043b38e028d031a043ad8dee8d0319fc3a68de08cff10143998dca880b0f9c2028db687cf0fbc1f38da280570b5c027802a8cfb1c240d5869e8a4b1a4c50282db0cd6193c292452b925a161c16c87350b4614aa2f5c0cf019217aa2dcc2d90b3216e22d4c2db14161d142d4455f93ea157a2aecab10ab91566592893c89fb2d142ac447389fa11ca195c32b0f4d0d761958d2f06ba1a046a343ef86560fbc33e8d3089cf139c33f469b8d361e7a40ecf971f51206e7cc8fa690333e5c7d348179ef23e2a409cf791f1120467a38412901f3c8479b48039e3e3cda400cf211e691ffe78f8f348fef3be478647ef9da63b9a3f6ced51dcd1f867698ee88fb73b5477447d988123afa1abce3906ad1f5e71d83568fab383c71147d39c1a388a3d9ce0f1c491eb66f38df88017002c6eb47a9801637523d3cd2f07dd0cae3d3832b1a111e9e6828d1c87c73fe41f1440b9fee0f8a201cff91ff90fb67fb8ffc814f029c6df43bd814e36f2005c0a70016370219fc3bd1b49029e3d383ed0816100c053833f1add1e9e1de8da88f470ef46d343e39ff60f8a28bcfed0a2d19fe7ee867e8f3f3f6c33f46c39fb21b0a3cecfd70d85139e7d984e68d373ec427346839f5e1a6a330cfad0cc1104e7aa841288233d4c20845799ea215e43418f5c8af315e47b447999dde1e4e76d878d9d8a1a5e1b08eb088133a1420444079d06101a200ce8108011a1673e83f086c3103434b86851cf60d8474546858d0a3a6234bcea31d490d5e725835687d339241f443db9c8e0f6a296ce4307ad10363c1840d0d2e39042968e508d2f1a5c72f47839c561dce70a876b9bfe1d9e6f5875b9bba1d366e387339b6610161f38d9e87df35141ae43e78d021ccc20283ef1ace350c1f347339b1e3642340cd2d0cfb341468c433599320cd220acc9706690f8e20a83e30cfa401a1f1c3e3201d105620a86810cfa4012340c3e32019139e2738fc70d023ef2273c4e71fa11a6e34d8fc50d023eea34dc4e71f9d19863308fc30d023ee2330c4e71f99104e20986831ec1104e2bc8f6c882310443418f5e882315e47b5440f881e1a0c7ad440f8af23d9a204c409081e0d84749440f8d0a3a82204cea31d59) (q (ReplayFast.packedGroup 6 0x277e4e98b66925709fc54048498142277a042c885109101ee042807b06520db22ebc5d716e909ae495826a970b2bd45008adc906f280c41b441d883a2dca5a5c04d169506c649881b090bb0fdc42e45838e52160c2cc850090fb21f45b849178e5a192c347864489e7245c279474d8e661d325bfc2f906dd2df65898ae496f702e41ca4b7995f62b825bbcb1715c12dae1fa83f7059d2da63988adc96cf164c5b04b658a7222ca5b1c5e905492d8642b8b0512a52d7e2ea8b5d900a1cec4404b5b9e8610425acc55309f12d565aa8b7280a3014438a446f88de0c6a5abc0bf059d2d5641d86550e3d2d4e32786448def1c0c37b4b51809e03e237dc145024a1bea5a7c3c9073502c605880b5059d2d3642b88fa8f471e8c4094b4b814227725a4c4050cfe09244c38dae80b3011c02c8204968f3cb4286ca4f1e7e15e21efc7eb07bd0186029850c80bb0174030820480bf016c02f8204968b17d460385f6932f1c0c4cb4b439a82041469f4b418c3a1852517ca2f0d050f7e1ef8c330e351e9e76b8be51db1103e3d3840e884b22342124b3f959e2dba59bcb710ffa1f8c38e46bb96e20d4460d86ba965f1df4611877a920f1ca42d28906964f173c2c38729164d2cb66fe86ab1c0a386a515cb6d0a7a28aa33cc67916dd16ce11485b296570c0c594c4c1095d11762d2874108b924a6492892905a12c9e49485a50a012c965b98af71461121e71084871bfa3812591ca01163b20ec5334b118fea2baa57cc0b50e292bc61fa83fa8d1b154434683238a620c8a576c9910f360b52575c9c50a7a17ca38bc0830e2d2b565268f84959f121419c47e98fd22a3c3804abf97ba0d1a55dc0f1175a03ca55ccb710bc22a72019cb7110ca00ca54ec0cb01862a745b84ab7900e1dda54dca9b16e52ad643682c5156729a46128a629563021c1b44aaf96e62bd45008a9a953f1f9c2c985f0953b1f94432871a94fb29f45b74a9b8e3e307c3824a998e762c545734a958112021c32d4a8d87a229541b18a898112196a543c8690e452a165b7804904ee0622504caf715cd17764f185dc836328240d84a8396de06145cd81868363222c41f41ad835a06c406a4a8196e20a1c39d887c94ff2aa41d449eb96e60b4441289ea904320845b84a7d80920a2419c44b98a7a12e253dca0116262b9a52dca0114b529e6375871d050e0622410c805104129de04380f285570d1c1a5807105560b3a02bc0f500ae03c252dcb1309ae2b9a52cc3e51dc1295e58a8ada8367275c17b83988357370c6e281ab03660b4a52ac3d1140f021c1b1461d8c2e1872034c20100d20812287cb150a1d176e2ed86910a9e217a1a0c34117ce0d0a4ffc2fb09820d0a49dc0b901760faa49ac9cf13aa2e0a31dcb710baa2cf437544158c7627fc5038ee51dee3b8449d433f882a36c45b78b6d1b3a261c19f8db91b99204631d89348f4727fc408440f940e27fc20746618c7619822bcc9ff0af11cce20a87a28a5b2584296440192c2100219ac415066a1ccc719440792c2101a3ecc9610fb10ef620a83bc94a7105419f43e7866a10541f340a7882a029a206c33512c210542068f1287af10544b0833507ad0d8619a841512c20d823b5c415066a1daa34fc415066a1a7a1f8c335082a25841f88ef08e6b0cd420a873494a30cd420a87331c5919fe20a83350cfd101620a833508090fbe20a833507dd044e20a833502251a0620a83350d02381a3d6c00b0f591a6e31d869a89cf18ec27346838c761a0a40bca07102d204e5038812882327fc208441393fe3d242094a4f940e3dd2526ca071eed13ae2e685d105a10f2e4ea8700851b13ac23d83cb051a0c7209cc139022d292e167830d05860d8a020c165008205aa524c2d5107621845324a479556149a424c8671091291648f892105a1290e23f81370671290658a899b95ea266a364cb6d0d92307c3134a3f8aa62aa44714a3d9c2208f47094a3b8e762c5c56d4359874e0d6251bcb150cde1dfa30fcd410c3e34fa4c7cefb055a263a51ac83b140216b23e8cb710e762dc407e880718561f42518ca0110761c1a517c51b1f4528ae3fa86c093ef3e6c4fb8f9c944b0cd420a8405049219fc36a8db0943f112c5fd844c943b224450dc9e31375286609d8186942b3abc75b4a138ef230bc3bb432b900e1ce419544f7910a2224168439389ee0e4a4fec3c105ee0d8a3d4c48516e9002e20a87a9142636bc50689fd0015284e1de800a941b261c6cd4a079ede190c7b844159ac604a46b24335866a150420a49ff9e9a275c7a549fd867e029a4fdc6d51b3927e656b8acb14bd27de5448a8705a9024e04a809306d127d615e837306cd0a5e14b8a6693e70e9c1cd49eb909616ea4f2c2c507820db24efc04f13bb00d438a49d98c3214e448189d1982217ca4e5c8b3116a15044db81648e9716843a549c996e2271e13f856a936f2a545b948ad96da2a4c32b84be853322bc14c88ac9363150438a49ad806e1c52267c4cf16dd07ae0f586b4852f0a5c52f49a787820f824d2c86106f524f6219893d05a9267e5b786ff0cc60e2a49dcef51e123c6c49d499d88660b5442988b49337280456f4999962a25424aac955116909e65b88279048d265e37f82d4932b3e447cf41a39b86068c6e249919c221e5c709498f9e0617fe78b8f2c86bb10cc31f85fe8657) (ReplayFast.packedGroup 6 0x27042f8405d8b4a01721adc27f06b5322e133825707d531662ea8c58991327c44f085709777139c3618bba990f071c6384c8581ee04046394c83896e26ea640c2df105931fe07580ff18e531f62c4874a98f72dcc07580ff0caa28c263ccb7310aa306a391c84f10ce1c8a384c7090e220b5209cc11b027131de338818898eb384411c8e1298e720ec53485ad10c2199c16a4c718236045a630c83b0cca29920fac6670b5907ae0fa81ea8087318416a40238046010a637c3610f2530b65868b82854b21b41524c198a9e21da394c7290e9530164ad82d492eb2dc412a89749777145c2b289808f3b1e742b24b4984ce095c38d4a25985a3062243cc2d180a2d221abcbbb090e0d5a20acbbb090e10524b0cc2d180a2892408c48710211e4e5dd8792866b301461683348fef2eec3fb457b977615ea1f3cc0507cd10365dd8c05185a25842064361980a30b41b0476b980a30b43b5469f980a30b434f4735980a1cd2528cc05185a294233fcc05185a19fa202cc050809044e6028112849330b41244681985a301434047ad985a1eb2005cc2d0016379c6fd4517890e145a2b2c4870ac931b65dd8ef498d730b46f24c69985a378a633cbbb1ded3196130818f02d5318e2a085f098c321844228c0d11d1239e21988e698bf13ac483463990d629a221ec639087a132a021c0430e2931762f8846301760e3a62dc5c90c3a17ea62cc3c9071d2ed61c88bb50731315e1e480b9071d233e3328a73119d24be3c3892e98a300dc0154c4f806e02dc0154c49817602e438e4c47806e2fa2622c6e5071d310e2ea87dc87e30f1425843d7985a2eec60283d70f261e9c1f84c41845e37f261fce1d1bd21d9a61ec64f16cd30e611a8b808ee71dcc1ed4b6995ee2da261ac62d10ae1c121e7c3cf063930c648c8b788f4f1e9c76144879fce2c847f441999c16121a0cbc19703320352617c5f5181217e211ec0bb0792155a11cc23d04720b4a616cdd9038a376a39ecb7508d2112a0e2c1c50e7a2dc25ffc9d317fd30a660388aa984b2b547c9488f911e22441684c1f888a0d1260dcb7314e21c123c1c7830a591a362e988910d192eae5b98a7115350a7e1b58bab06d90a4e149829f1565306660286d516da06ac5a18b4885432dc413d80b9048d0a5614a82a1156530564eb839498270594094871e982326dc2264c0f85a224a43914c0b863e0e3a603c9c513ae0e621f7c3ef180b340405d8d0297bf37cc7028bde9807293c7674c01874e1cbe05283948e5b1cb439782d08c3f2ff45ba43ef87de044c30f8d2a97ff14cc4594bfd88d2113244ac893112a17c2467ca651886299a1eec1290b750bd640a88ce82132dc412b8b71038616d201fc10905ea0f7201ec03f007a22ca252c08909492fee2a88bfa940f13bc5034bfb8ba621da5fcc37700fa1d225fbcb710fce1baa5facb710e621baa5f9c3db1c3638c2036c06d05a52fc617d83e897cf0a1c51b436586c62f9c1b24b9b931e14321f4c44513ea0da403e82d287b725841ed435792c21ecc70583571c3e1f6471a87ef07d215ec52787ff1d9e1e8c77188191dee2e6c408452d92c214b25f7c96107d11f5e4b087d697db25841ab43d792c20f5a1b0c96106c10fc64b083f08b97172c4e289ba85f30be45f5c2b705492fa605b804d0e2926361a58347055e2632334c6690b09082e04e829d04160b52278c4e109e22b8a5f2c3a305ee0e6a437c25710dd114e48c845297c72cf44938ada80d7072418b808300d525ee70f84870d5625ea37bcb6f0a961bda37cc6f9182e25e25f0cdc30e423712480ced712023b625efc22f1c352f565ba868b17aa112a5eec9b70a851c0e52f8c5114c11bd62a587030de92f6e00282d497b3081c101826700f217c25ebcb7508d2130a344c0c9019e1a243268669176d2f562348b6c8b2b282c2ca4bd3967a2a625e6c22d044e2e025e5c671176d2f1e76b85bd1db1194632887870dfe0b8a5e2c66d0c892f0e1898ada9783021c1e2836285fb188c17e49619c7e099c71e40a792c2029c5df8db8814f029c6e84bbf9b8637146d88bcb1b5d2eee77683131dd52ee62e88876976f20944a64bb196e6195c42b8baf8a862eb662885ba9753201405c8b70974f095c05c86f2974b051416a4ba38c5a2bd41a34ba19556149a249c62d09262b8a09cc1b907ee04e25cfcb6d007e098c0b6409d96e61c7c61d870680bf064c0c78b8080bb1624280405985a616cc03a805f00ba016404e4b9b9e0e3e8c78d8f931e622d6c56a4b999b3a1d345b68dcd1b9e261c6d78696972f2c842708a5e971b2dbc2a98b8c90df06dc4374b938b921f72353cf2d1e5e1a9c787879897232db437f86530d8d2e3e42588fa971b2dbc40a83269717163c30b85f69713081c104cba3041106865b880b9139106660cc81a108890d261a48ba306952e1e266831a8fab2dc42da8bb304991ece3ea87b31c22384c7048bd71bf92d9e5b98af70b7529364df8919137505f62f9817d0be1205e0e182509027004400a830d057e0f041b144138826205a200c41310250f6e1ed8400877b0ef46e84961814e374a40bca4d102d15e65268f86881315e47948f40880f101c4b084091d812d5e2038ebc949f101c75d45798af2293a208cf4508211fee05e8b5684cf099c3fd8b6c96ab03ac5aa4a81838a295a518ca3116e5)))) (q (q (ReplayFast.packedGroup 6 0x1e4e6878b750f260ffc1fe8cc29a6b0ffc1fe8d349a7306f4595410d821a35023c9cd150f2515462a88bb89a6f21b44358bc09a6b2dc43fd81089a370f1455847939a1e1e4c1d384fe834f069c169479396de2aac5b687930cde2bd45008b1514ce2ecc4028a990cb61cec5998b39146e13440bc8b230a72256c3e48d1a8f272dd468784e10f26330c0e38b2a89a7177c2694d339e5a104208dc11b02e205aa253cb710ff6129a698ca8b14da1c12697c78d082134b64c8865c9a531f8c2fa4d27814a2d3a692cb571d9d348e79784109a43152c474471787fe17a420d8716864f0c9c5b7494d90ea2532322c87505a204a43224c17982e1e02687cd0f1a3f2bd45e94d1d9632294268dc7b102d11f5e6fe8de91b5e367468b83ef0d2e1f5c5b7448d9a82123469f4181936e11a40c049778b1e25dc4a94d199916080268ac4c105f612ca688cb4904012e5e5908d11172d1f5e51287670fad344e2bd8c6b12713446436877701120daa687cbb316d92ac62728ab08b770b44420864f0b752ece5b88109176633ba686c29505a90c9e43a82d10aa22014193484f909e2a1a31cc725125e1d82192c325065e0da2205cb130c710fb61f6840a9a1719bc6724ccd834a18f2642cc85199934265b887310fce18ea683cb710e4a20141f54d05806e17a266ec1c304ae02c466e4b2d965a326a681c9d30a662a7a3ebc783132228f43eb8d019a8234fc32e810b000a31d267fc1130d2d33f67678cfb9dc631aa663c30319730e8c5da4ca7998e329c70d8249000a32e267cceaf18312f4e5008bd299cb2c7c435870298cf37a46f8875b198d30e678e8f3098331a141f28cb48a5b37a434f8783188214b202ec5cd00b926367088e130cea30e23ebcd9d16da1e0c296879b0cfb19f46e144b1878212c21d9c3b3131913ee06d80c309f506ce4e281b28b8f22242e38c188d13039439f8688880f1f5c2034bed97da101a3ecc7d70fb1145e5f687d88807145c20143ed8a2e0fb23fbcc670fed32f66338f0898d7319c78343bd877a31aa053c0a718d52fbe71b8bee98d3373c6344cb38baa0c3c6594c5981763162632ccbd16e10f661ec8b708e47280c391423d8baa08f25fdcc6516d922364468bfa986b26dc61a4c3f88d226dc2ba851896ab190c22849cd81fe2d52394cce516e118d6502863485fb161c394409f939a0bf2035c09f00d50be615382f88bb722242ed4a4394862dba426c737140a19b44264bdf97be30fa67bc3031801169639c85a5100a142267ac66d156f169c55b490992121a1a5cac4d10d0e15c2528c4d11076163c617455580e21552296ca510a592c663f887e30ae11cbe58f880517291bf658c86fc89ff0c3c397442b9c361dca1edc42b107613fc16a4335866a0f6a379c0b90de51c9e33687270ef533ce2cb84c100b133c608e82d099df2dc412b81c3049924e63ff8f1b0f463cc45ad8f8d16e63dec28d893899db10ac4ef4ceb84921d6a674cce916e12eee34186611775159656a8f811f263e447d18f9f0d061592674c1cf054113fe431885509fd339e58f85a7102a2e563378a128bff17fc208470f82d62e54387433f867e31a25cccb9918d133962e488071979338e40286ba99c31aac70d43d796de36c44c383d693033e043418f9109ce3e7c28b898081db0f1407683628d8735040858d3e8acb139c33085170d86100c2b283e299bf0f4418b4c51816a314266ec27f04a1043e42888f11165043669f810d021d1d8e49787650ec60a5a66dc83d12a20b52650c3e5194133660a281250d69335e0b681290b753356538886114d1334e1e28ab099a30a240784ccf810e0a2455d4ccd820e03dc0808a488e5f0f1439743d9900e0f6265bc5791f2532ce05d83c5071d0eb602a83ac84ab095412846358e4e18d2512cd171b3a32dc1248005144905060a085f098db36745b68b6f1b62261c6594a5994b231b2665cecb19693326139897104a102be05d80af06a1331e61f822f1c35331617b80d50e91105676183e508290db617b80d506d9330e37283f0998338d45f74cbf9f3629d47ce4cbd8e4a1f9c38e4cbb9b9a31a265cc97f15d932de68b8d9d16da092424389650cb932be25a84ae862f0c5c657467d8cfa371265acee118d901be2cc806e99671a5c1244cb1838e07241674caf81060d8a656c1af12a52ef61e286e5071d1e1e3338a730caa1e1c171420384062ef41024cab849237ca654c2490ecd01fe222807e994f30fc70d8249147a06aa4c0c9810cc232963618564994731d40028aec8e13370c6e281ab05be1c22650cf0f1c1225ec71a8bef149e381470d87ed1d9e38c477183db18ce3adc3fb84159d96105261fcdf3187d327e002865c993b0f6c6f98e31187f37f45968e05187d01fe1b68369057601fa64dce3107b5043e0878b80993302cc04180f09273206456a893910210d6e12b81c306b5271e5b880b9138d325e4368362992b14e4457499f96de20144cf480d9f3629d47ce4793862a2bc237ac6f516dd1e367828f17055a3cb231ac66d16a510f631a843c86c30d841eb879305de3aba3a5c78d0f251bf640686fc89f713ec3a54a8183862a0213dc27b0172091a1d5c30f075621c2649c0b907e124fe5b880b9127d324613882530499017639c805c990b309c6424141828217d2647c1c50e7616d412b8b70991b) (q (ReplayFast.packedGroup 6 0x12b64db84ac940f0b0c5034ac790ea338a528c53d15261b2a4c9c3a71a4d2576403895c92ef274c4bb417b96e6280459e8993062605ec1e28c00932735a461b8993162a2b7a4c9cb3d02f60e9c27f494596e603ac5398d6f146918865ba84790633116c226417b967a05ec05d83c50aad05ee61b817b063229045b943199ad20c6459e8b3916662b3456389210626247c1e28b6f13a62dcc42b838f128a2dcc16d86e50e3e264c5b984d10c41264e2f98539107618824a2c2d10a6625142f8471f96ea0fd42eb46218e0a1c7c4db81cb089a2aac533431993a62dcc42b8b391666039c2c78319167a02ec17b83c5071d0c6665685f5159a2b1c0d28621035e188c6988d1d0631254e1898bb482f7274c5b988571ad230dc5648ad314a225dc2c78cad12a61efc4c981b502f6216c3be4a5195922b446b48b6f167a2ce459985d91966274c5ba8b6d1ae626dc61f8c790a7229426b9cb7508960ff41ff8cc29ae323dc5b24a5196e6215c5288a3505aa35be0ed871e995b163c65685f49adb17ac1684d5382c620ca668c0f70a72316a040c08119a11c3e3878b6c82eb05d46a94d6995ea2dca633cbe9059d310602682ce97c7274c23647918f221e3a41fceaf0e95166e2c78d688357166c28041a390ce20fa0cdcdc31b8a06ac5b686d516de068c0cd460f8112183c0784a578e76295a414c2f710512b0e5898be2957b0644025802c954723d455188e88ee72af456185ac866b0fbc3998db919761a5c1248c671bd21a7c19a8c410ee535ae29d86c897632ec45b94d6993a614f42f74d6795ea359a0cec5110339359e4128adc8da7275c5da44df886a2f121e3c3c709be1b4a11dc287047535960508714934f2dcc6b289a711fd2e4e403873b172535966b283ff07fa2dcc6618d1f9232347a6b2c4850a4d358e147831c9ac30ffc3c64d5d905a062a6aac849059d2abe4c48be105a90a064328d5484e309c414046dd85121b72427ca03109d269e6ae8c37134e0c4c5208b72934f2ce45998b3d134e1fac62c8bb513ae2dcc4398857155d269e59e89a69abb357459e4d5f8ce21c0a6aec4b1016602dc2f4878c969b274c5a64bb1960a2ec2229c731167a114a5d8cb7315262ec21e7c4ed079d356e3988afb15d935664e9853d0a312e4e3f58b9297bb2dcc549864d141612b25bbc73b16ed066e0cd82d296f31cc45bc4bad975a2f7222fc28908bd0c6618c8b82847719c43738338846f08ec11b82d29aaf04bc1124d558c9a1b026a7ca0d197530ce7d58682968b04c40c5487390e613442c78b448ef31de4619877a9a070bb444388f9116933f65b9865314e61c2a67ac42511f5322e0e281c307d5311626e8b808e5b1f94396871a811f023404782ec8f1b121429345659e1e1e34411850d08221592621c3c91889309e02983c911f20bb2042ca0f01092bb65708c5515b924063f385d50e3523fe50083108fc33b0c3f787e11dae3b644808ecf11fe293c5768bdf9c362fba4cdc12105a519165348c2714c905de0bb8b748c732c7c67a4095949e33f2049c095172e024a223c0eb0caa18e220ac5390c3217ca18fc5d11a050a963fe877e852f169c3be417782ee2aac5b6829708fe346c20a8447136e11a45b98857054a05dc68d8918854b350c18f8a4505b619b466182a513f110560bb8d1b1232112c1fe83ff19850e861d083b7072905de5ba8aab1a9e2db414b847f162a266c1898b7314020c440bb8447136e11a442b83c50db2350c52282db0cda1b94152870282ef353c14b8b731ef6266c0bb899b12320c4c1e283e082ef2db44c38d9d1a2e0fbc3a68cbb1bfa294c0538df71c1225ec00587b308fe28045558485190a2c5463f865d0622146c7d589131e1e246479c891f12420c4c7618f8d0e763f4c1f281770e761f343db87c3188505de7138cc1080e1fbc0bb83a3176905de7578a4f073e3b3c05d841519362f7c636848702ee201433788751a56322c2e3864502d5354e0b980f493372c546a7873b13362dca6a8c5390be530c659e8c309a9f271c14b4d4d9dc61fda6a2c7830d5614b2650c52d0ed61aac3c144159d5e0f9475b8ee30fee1052556c539187d109e7618dfd1d5e328214bc427052e1cea213c297038a2db45b882570fa90a5e5b98b6f084e2ab46a28805052e352e5008d46852f351414b8b6f0d2a1a4c5224d4996de19bc4ad81ed8eee07b43bf4d45852e35123a5cec307ca1d2a6a3cb1516de19bc2858a3712b607b60bc81ec9a8b2dc405c839e994f1e6c51e867c884f0a5c4898ca70e760c4c5b78805078a109a6a1c9d30a66146269ec2871752091a653c29716e202e41cf491d9bd237f4634891d194d15ae143856a9a771cec56f440392a60bdc2014957878a02941ca42979a36255c39d8a4116e507b6533829703da0b524abcb6d16e2346c5b98a410172323a213c4290a16109c4ab4c43878a02e41c786d918851f5e69587d69a432bb40018c7488070de43a443e388060f8a269cb3d09a5341e5b887e70baa341a68dc79316e51c4638886b49a1f10cc690479396ea343c3c983ff07fa330a42dc30f1a351e4e5ba87931a1e216c23f8aab03422db44e9844b187e14e44db885707e202ec57a8a01162a2a643828c7316662ce42c78d1d12a60a8c69d43db88660f6a69dc8f3013d216e18783c507c1046e5b6811b10b5) (ReplayFast.packedGroup 6 0x13dc2a84231846e08cc11b8231133508ce4cd823305a5320629c854105aa320466b4c0b8792302c05980b70bd2362424285269b132dbc1898c5707922b645698c0b016602dc2f48acb0bca149c5558d89037a2b645698acb0626315c1e485e5181602cc05b85e90a4e2aac6c484e5165536265b8865b0cde054412f8ac680e701cc6c44dc1987622ba6dfc65717493616498893316e221946c24d3195ee2dca615cb6d08d206340b34bad98561afa525c4ef1495262e5b7804d08bd00f65b6803d116a26dc0b2456d93160b520ffc2fb088a0dba0bcc77f02f21dda0a4c1ff115615b40a4439f81720e7a5b4ca0116d122b654b8bac911b2db429e88ac8bbb105c1d1888c878f030c2128d3084fb09f424083c686bb0154027804d0bba2dba021c83d12a20d740214b9d96de061c5ce818886fb2dd41ff844a806300c4001837c9b7b1c144db844c8b9727a444385ca9b770a1c40284aa9b6f26dc55584509b6b20945b44db3921610ca37cc929150d14265b785090b3e2c7c33786f912b60b5441d886314d5307e2ea89c680d301a460f4d7d89c20bec4fa4d7985f62b7260bc91f1acd2d3e4128af7182d178654985e0943b30ec45949c781760f142ab499b88f2120c5c0496991ee10e23e2c35b0f8a284450784ea8f8b1f143e78b151786175405d83c5071d23be58a8ae2912323dc4b4481190da12ea407cf031e3a203c3d188191af22042446c0b9169d21fe17b8d8a8ccb2aac11d45e193362dca2e9c66714d5106628681af855a3cb20cfca0116e5045608a819f0bc2271a0cfc88d16dd045650e89e316ea22444358b13023a04540d7841916e629cc3338a6a822b287408e892713c622442f089c50ba626e45b883c5017221ac47788f111ee045458982d5033e167c4b941af90d6238c589848510fe2dbc332870316e5067e0d7819f0bee358617b89f2943b17845b88aa916de02e44e445d3924e278c4e288910ba626ea2f0c927167a17844e28a1c9a631a4442f462796da14f43134be3964213843814627910e17545b687eb17c621944e9817d03de189c219816910a222da5d2cb6d10ca1b024d2c433134a0b5240bc257102d2c0640285e682d305a40be8ba48e03274c5808a8f0fe21c02688cb7508fe0fcc228444f96de154c554844e99930a7c1b58089100e123a2b1caa50ac531164f48a4c93e3161c617456393e2158a50ccb6f08fe2862604cc0911692f2605d83c507290c761e1831c977b1354622496192c2121c5b6430d861a2ef243bc88910ed2b3629e87eb0bf5127e219843881530ffc1fe80a9093e0e9c1e2839a912f0b442a6889685d30f5417484ba94a7099c3f385b49453032451443bd877a370c0538a531b3a366c5e48dc4926f0bfc49b4471936e11c2389c71316d907560ea8d108b7716ec5b9425384a633224e5c95513950e161f9838489bf032426f467f8cfe2b32563cac716e133460758cd092a724644a94d0f81d6343a3c6c78d16e9111e0838446957b221c1c747919afa2dca160c2c10f21117e22f8b6e94072af45b741a39406068a543ca03150d31366b08b74920324045b845518d2a15425fecbfd16e92a9e6988b728dfb2a9c37e4c1795c6313456e441f8d26107a55fcc170efd245618a8abe8c1f0a1c3074085923e021202ec91500b90f364eb83cc86fb0df4791407580ea25ea00bc01b002e066a6d6c021003a066a694c2af06e60d2230dc61b1a51067659e846b033936ae222829e947f325c51f4da9899612dc21c4581962a19ca0d5c581035535be5b98a731ade299a324c6490139369e5b98a0115ee084a6d2ca9115de36925beca0116f901b60c3802700d936963fc87008e5b2dc4432872c9b47158428c4ce38252193c103465f8cbe19244a640598b2e0162514c66b19c628a45334b8788ce2e1a6d0c8f70ae533c60eb8cf09b3f0e941ce805e870b138c69c437d9e4a0df41c24d998e622bdc5714d97809611026cacb6f04fe19da6c9cb6d0c9628aa6c8cb6f059e319c02681590b61363e4ec82d49813302445845bd85aa16f464a4027830e009c19c4d8d8fce17cc2fa85390b1a20ea6c5c0751b130ddc1a34d8796e6195c57b829c9b0b2dc459e873115721cb25bbcb3d124e28ee5bb8c531475360e3988af715bd36065ba83ff08912d8e5b182ce9aff190c2244d3b962a34ea6bec65715ee1c1a6bdc075040525264a48725106535e67d18f9315aa2d6c609c2ad1e61106e1338b191825005600a8011083613941b14a97952e2dca6bbc9b7089535d6143827f16e21cec35d4a8790962a1a696cca11a5a1e0a6b9c72b162a10da6abcaa90e05107e3a2841e959b2b3464d4c419e5e1432504c731141108a61148d5694f3310453c4d11825207346884d5d96de11fc4fa867717f535560358d5497f72dbc41682d302622a0a5b3c13b051208924cdc65716cd15fe21a82d108d615fa389c03b13362fea069c12f1ab9034606880d30e2505ae094865702d529ee57b8a7a9ad31cc416888250c9e253253dc92714f51f7e5b887df0ffa1c72693c809087d34764168a829a172dbc2428abc99c719ac4a64a4d910e293236ecb6f090a014c36e4a5589ca295255fc3fd0c0d25ee55f834486d337c4705897a80fb007400b807d088a0da2670caa91a1532ce05d838e959b0fbc3998db9197637cc3408ce10669))) (q (q (ReplayFast.packedGroup 6 0xbae4eb839084e7015417584ba84ab09cc12a43d588ea11ec5c0433f81ce14e40a488ab02561ad2185c9d910c501d6222807505a50b065908d48825f04bc5b742b78fc61fc45c1424d849a23ba125c571049507ce5b989d310ae211c20a81f305a9074661e8b72802b00540e8426390d2303a124cb6d0a621b220f3ca011411074e18581d281271f6c3f687a71d9d00e62708bf0801b2db400682c116e6003401c8d2b02262e64049874518da221c6bb81bd0491024e0498d17014a0fc2049cb6d001a00e46958113173235dc6ce8745090e350469f86c30c4a18ac0f38da68073098c049833f0e8a31b41f78d1716de0f540068dff056e00e43f381c3100e07142bb40398386389c64d81bd1bfa27a46f48df11c0a386c01c801b03ce221c44843d581260cfc3a28c6d07de345c05283f084c7024c5b7800d0c2900e65b6826318ea00e44174093838e00340de80931bfe130c40a85c90fce322a049c1c31c4e326c04981c3102a0f540e28602812716fc0e283d5102a37a417a8dfd0cde36745b6830f078a15345ba83e119ae0fc45da85271a2e037c1f78b990e9a37c448e8e050d2e386c6d78e111c2619d42258483046a2dcc2e18a05012515360e18b710b92330c00082d10a9a21da1eac1c316e236745b683d51a2e0fbc3a6891d0d2e36bc30a85bf10ea000443385df13d2330a1eac1c316e20f546aa800110ea16fa1eac3d50bbe219c43a85be8b432aa45c644c38fce07140de88150cde00345b6860909860f444db8b730366070c35185a10b0e1e0466887530eb21adc49746a396e61a5443a88410002212c6aa8e03198518263f385c90d4627a430483d5185e161c661800110e91ade4298bae8d47154c2e488150bbe219c43088750b42159c5a043d587aa27a418783e08c2b2dd42428526802b0f4404382bf0029177e2a98aa909750ade555852681230adc5f5809106cd16661f786968993169c4f78614898b1f9c2c98b05088d0ed606680d885832dd4234844a805323d447982c100521e3a1aec9c5110e03a2124c9c501d237f40e18e271936386c7028df11bd23422074c9910f3600d2050c30f178100d62198c95133900365b68e07001a2dbc19f874518da0fbc5a58d1680572dcc4298a710e150036703800d00220194372400d9bfe127424b8e07001a00d4050864316da202c2ef8b7507e62dcc011802b0e2a277468b854107de2e640748541138a2aa42a989e9110e0ed407788f7117a318421940ef9b821a8a074c9c50bbe2aa42a989e9110e224425d81e710ce14943f388970b0e1312050c05501de03a4264804f06ba0d8c5548810805700dc4d6802b01de03a4264835d157a28fa01ace070022019437283f0801b2dcc5ba8d9d1a56044c5cc8745144a381c0508b6d006a37fc32183f310922aa40068daf0d2e09246e18dc5002e25944bf870d0d6e079c6b280550cde0fc452485d5100a14940e28101125e070c0de867b10662c3458d8599111e36a459a8bf6801b2db45128e07006a0044006806518cd318e6b888f70a723702512cd2b1b3a2db40898b990e8a345c2438d411a7e18943158dff0d86079c2928643093a381c51286971b5e2dd41f987e705ae382416884eb0b0e318c6958113173236745b687451a2e121c3618d3f1a8218ac0f38e0705ae37fc292864300ca18945ba83f31c120b442c387e70226367451286971b5e004400684630a82319a704c83b1552219c3224c63976a2fa44eb8c629c0f32c41fe8b7483cf37a40e181bd1be2389c6fe8e051936328c70d41e383c6079c0b24e03938a17545b98bf70e162cd459d8e0189a236326ffc1c316e120be5b68e11147a07744174dfb9b7232ea64eccc10386389a385c70b16e51d160e181bd1c4e327232fc0c9019e03943a2865e9bf32aac2934ac394022b0a6f7c30f1a6d122e5c08a75091515967878efb1e063c746098401131e104456a881b0ac9323e05c8c8e975f2ebc5b9424d838a1cec12644d3910e134a671ce091c3d332e3618ca28ca3198c32841ad9d860f9466541a786e606b40d342098252082467146558caa29225c9c865172537b62f48d149b570bdc6d5497b85f613044bd4deb882a0b52689ceaf149e344a6f3c9c11bcb164c2fd4de38fe22ccc1e54de1907629aa6efc61d1809344e7bd8ec307ca3b3c3f78d12973b2c54323456f8ade2e0c5748ae68843190c555842114d12ca641d864492d31384594412f825e06345ce48639b4e185c60242958a9225a2149c863052a0a4c1bd4c058fce373a360c6c116d92986555848514c22dbc43188751809377609588ec99ab280466a4ddb96ea11f4293448996de014c5b7813709120ce2518cb6d0a7a1afa0edcb7314e603fc0758b13140228d420581db1b6e28c2237c4cd08dd37660ca871916d91be616884250df10e0679183811e49375e3298a5098431d1456146ef80aa2aac37783388e171c14610870a8d97195c3654dd58c862b0a6e9c9b70425344e7718d1289272c842494dd1888a25ea013cb6f088a009c0248483032e06225accb5916dd373e2c68c2e9b9b163416a4dcb96da2194515ca930cae28aa6e4cb431312327c0cd4dc78b0e17c2472c92d11c9365e5b781911b2d2ade39d8ab69b270f040d94d8996da1a3c6c946c18a7a1b02441c7971105335e5558526846f2a4c2a1423385a2) (ReplayFast.packedGroup 6 0x32f2049cb570125188e5ab8ed08c37293c04945e19c3a2fba2c7ce1d19350ef61de8df680170ef400540a7814e37d22c2c0a71bed15d6053800a8aa325843ad451f92c21d9a26fc9611be50fbe1f7874c890f0fbc399411382261d3214fc29f090d12d64568b72821303fc4a2401380260422259c72716e9069e2728dee8137026c0d343278e721cdc19344ad8baa2f2212ec25d16e1125659e8b5e817f17a405f4475942219aa1c1ca0507050c6618c8b7488a31a8c5b7444f959e2dba00ec01d16dd0bfe49382fe8413193c104441b96061fa21fdc265170d0fe62f08b72878f036c60b40c981920f1a1e1c73f09bd039e0738d0e860b02cc18242b98c520ae2139caab04e50ede4908740803300645b743a19416197a1c8c0b700450ba655582e8834722140d143319222213a186c8890aa10b6e4458925150d09c64438a1a84bb174454e4207940234ea0f8cb6d0fca36fa0eaca011ae5072e1e28cce82fb24b448341758c86112a08dc7b3023505ce6608bec823711d45f6410f82261cca068cdfd0d56338a066c725019e1a3c32584de817f190c5ce8b72817b1b145b640af8272292a02fc05f16de2b645698921123e0e7c563405f923226b41e2831300be139424c83990a4e0cdc0bb405f815e071c02f40af9226274c02f84a112320c4c1f886e50122176405e405f96ea246402f878f015e26b45658ad71896248448f831302e60b6c52282db017e13dc27589d30a6630fc1ff83c51a221144555810f014a255c066817501a1043e29983ff0236043c4e8417392322dd44a989d712260c4c66183fd01222dd41fe871f0179043e133817c817f11a41be40bd96e6215c1898919078a2dd4659878f135a2b2c56b8ad915a6312c5238d6f19aa112c6bb84ad187e15d46408a45039a2d22057cc9316e102a60448b2e80bf017c52280bd135a1e3c5658ad715a624646258921123e2dd40578969017e02a422540bf9a22158c4d38b73017e2dd416b837d0e7a0ff418640bf89ee274c3808533040e215c3c0810f128a0b52057c57516e9017e189891915a62b6456b8acb0f1e02f402f80af100e19b40bc877f16ea312c05f81cb0942112a05fc4ad136e07c463c89d3155a0b52057c8070cda1dfc5ba89a704ba02fc0ea84ad08ce116c09481cd16e602bc2c283510742070c40b817304e107565ba80a90895017e05e89ad0f1e2b5c48c8c4b1242247c18981d500be02fa0eac78f017a201c4d38ad715b22b4c41381bd039612b40e686f306a1072e5b98ad3017a2b5c05f87010ac6269c4d68c4b1a22081c0e584950895072e5b980bd0ac6269c3c78acb15ae2b4c62581d501ee10740e58a3483ab2dcc1c184330e02274c30e86df05aa240c20a807912821f8c0ea809d19122e52103cb7310ae2a9c4e9858f108e2e2c30d85410da2106c4f0862280bf2dd45b9856310ae02a41f08aa7089635dc25983b70786119c61a83dd096a29bc02f8391000e190205fcb6f0d2602fa0b9c4b5047e081a084c3f907f502fe5b7880b089d02f65ba878f13ba02f405f89ad15ae112c5b884ad0252274c61f854104ae070c198816d02e6149a05fc2db16e20ff43fd8108817b27743c78ad715b22dbc5ba8553017a0fcc504851f0c6502f60848b6f15522dc405e80bf0bd2282440a844f039e0a1c1984a09839a12b4225481596de20546a349dd96ea1e3c52285751a6a112a4e8cb7310ae2ffc6b784328aeb11a44db85751a8526b63c789ad15b22b4c48c8921123e324c4d38032935b2dc405c81088f1f1e3c05c891906260f141c7478f96da2b645698921123e2dc44d380328ea31354657469f8d3e3512311c8f30c461a1a182c3050aa902061e480808e4f11a4226466b8cd629fa387c7270ea22f122f1c23b16dd0206029808080bf02a418784b30f1e12d45b6805f173e30fc387417f96861b0c2f1865c82a7054c0bf877c934f02ec2ea83f0932310cc50e803492ff09840b6403d92aa00f21acc3c506b1046e08d86cc8d4f1e7c35347b58f6a05ea4b4cb6f15520c9a0ffc02103fd1d0e17b8d288b431fcc3a1412d8b422dba08cc913162e15f208bc119025a0ffc08b4965817202ec283491d9e1e263a0d7cefb0f3e06ba484c2f7079923be5b98af71402369c16a8c3b1399238e6ee88e291a32dc42e487d0915714f40be483d8e4a201c41e4569980e15a244bc8871262068a448cb6f00be2a0a42cc66f1aad212626083f3095d20be3c1801717c2328a408c8d116e91fb64968a3a8fb72dc401789a716dd1d063a08c7c8f1f176c5ee82d08f03274c6b847599b6e1c123a2cb131b051c36549893c8d8b2eb4362464990960b42266c43308722aa42a58844854b00a415284ca870729cc324437f87060dfc02f431b899a09941d2831a8d6f0fcc35b46f78b1a12e200ec0530a450066010801d003211fc5fd46f587fe31c21efcb710baa0f7a364c5d5153d114e2298c5518611ade0e186748bef27442fb46b596e6193c42c46a38dea308c37b4697879202e4181839a85730b2c16482b9059a24d4484467585f625a2304cb6f00a62cfa2efc3ff07fa1b922a6c3fd188507fe00d82bb03fd0c6623b83188a6311ac2874297962e0a5a261ca0116e50bfe17f8373053d121e1b5836701122c843bb447b96de36bc36a8dfa88eb0da466043918b862e0422880970e1d)) (q (ReplayFast.packedGroup 6 0x7ec4e588c5117623045f189bb109227e2023c079050e0154039804700b630bc30083c501e5031e00380c716e62bdc0918a0102de1584157882d05be20ec454870482df09b41a440c796ea1bb41438055031219c423480070a82044406386ad02cd031e5b98af7018e11ac5e94007800e34c45b98a011ae504166cc8ae112662092003cb75000e06940b784c10209069626081a4839b0eb42af86a0820727142ea828700aa118c2fd86010206028c06c41a58fce03044e283430ac2221c31f88b2820b09b4003821f0baa1bb414387e700aa0d1c1a583b300f20abc2f885f9105a26f40928601034a041406c8631017218dc480855d023a0eb20b7c4690f2a1bb45b98055050e0624338800708822aac2d883ab043e17543f388090eca1d8c5338125114217ca0b5c765125e218438140c7940a2d4a003c16b0fce001c4e2824d023a221c5b98af716d211ac0e683830c7a2642060c9c50baa0a1c02a807908c617ec06080c70c0203620b5c7e702de09b4260816b068d05be5b980070baa1bb414387e700aa06242d88441155605ac4438671138a27fc2b088b31176230438189bb159505ae03c807708c5001e5ba824d0dda0a1c02a846916e622b439e86431a5213041fd8d8b105a1104241847903a615840b5800701aa0d1c038816e800f17543f380070e261abc3f48baf0e161d7c40488a109a217ea0b5cd291b1620b40b5888d03ee0d1a0e9c46913fe074c0b7c1fb03ee05bc2f448ad94022bdc6b9488d905a1aa40b5871304ca03520b7c03702dd205e07580ff020f041c477424d850e093440b8900849b17545a48b7315ee28041264817850e02e440b47f7934e3f4a269c9c508d6134a135c88504d51f4649382688e7f280439f88fe8d4736bc5b786a30e6a1fda3acc1031bcd08be1178bf28e9737a43bf46858afa289c559458b96da2a4c5c889971ad60b5207cc58b151203e2332ca9501e1197e75786851832197c407436f888a0bdc1b745ef9686066a2e9c7e713e115960688de906d110be5ba84850a4d018605c806085071f9c6f24237846e2dca0b1c5ef02c62cba139c68b133d003e0078b7284e3003c5b9418391560a0a041c083030509a64e28270834713446024137805220ca007c00f115a0004661400f918e068c134825910ce04dc00788df11823024549827316d9003e09b888d07fe231c0d1826904b2003c43388e91b6e3022007c867141e22fc47988f515b209a4569800f017224245c7835b16d9003e5b889a7166e2dc4007800104e62db45c7887d13aa10bc404824a84e70ffc0e38b2b0dea19c45f1425f9012319209bc3ff118e068c134825910ce04dc47b88e311d636dc3ac4137801e283c4338001026e2aa42178514826f219c09b827307fe149a09bc3c51b62002c44683ff1f56231c1f28eaf0346017c07280cb09ae0ab477d8f0f15b209a412c8ac515a62c544568f390a36283c4338ec3000204dc0d188c7078a1f445b6888d15b22c5412f85650ce204d40bc8287100e33ba2b2c1a3118e0f143e88b6d07fe321a09bcd2b19ee043c68b8db90eb616143d985d301fe0b7c080879b0cba04dc1348259162a283c43380cb01ca2a4c5c78c0913ae273c4ea88f506be02e405d8b7110fa2cdc4958809148615c4125866514c504de5b68d9d130e137c340819917be1f6430d8c030af633ec3ff8565001e11fc27881371afa34722b2cf8d06b634547138dfd0cfe328475b874b18323dec2b24759824622c22e9c83b0eb2174c422491182f228d212fc3ff034609645628a0f1076097c3ac47d184d22b4c06580e50fa22e3c4eb80b906bd241e1438807048d097e00781a3162a000421783ff04be19c464347d196e2269c3e848c7998e22b643381b0911b2dbc4568b71111a2c54337873b100a0e145b78a0f1552219c535888501ce05e441d8b72915b22b44258b72915b032c06d80e50afe324a446cb6f10ce283c5548515962a1452445c07904051df658a88588d4f0e8c41441af8d4e06ba135c84b04d514d629a8b708ef71df459785e30ef500ee5b6846900751cde5b88b6f12d21cdc56346419a9a1e9c320447b87de11ec6ce484f99fe32a2423c22b1af51a8e6d786a2904333ec32f87a78f4e3b2a40ac25704a1202e05b8b508fef32ac4fd84de8fd32dcc32b8b0315222eba3d6c77d04761de2360cb6d15261b02334c6930cd11e9646a88c711691c9e5908bc0829b05340a5872687df0fbc65d8c69177e16623d0cb71017209fc123478f8e4a20823c0cb7310a62eaa3bfcceb17e6163c399c22f0e651d9e5b7805304fe019a3adccbb141a044a00dc3c100360aec6d5474d9952283428f4741851229da39fcaf500be2a6239cc8751a0d18265b7827f0c1114d63f585e683e307c45b8442f85f613846588848830f2db4549818687bf138c0de8848862f1fd444641f190ca0f7a09bc137085e0c5c16741878a6a07c2098c857137e22d2024cb6f030e1104098804908891cce6fe8ca88de71bcc5ba4727900a1dda379c46908951b7e29e89c5115d1b167028bde8227044c65d8c69177e33fa351c10f1b7231a423d8d9d19fd046e3d6811a82e715d42c287b301a205ca343c47d14c115be500856e8cd7039451441b58f4206940da87a5170612dc34343e7821e0f9a32fcee518d5192e7728cbc8c833b943fb46339dc6) (ReplayFast.packedGroup 6 0x24e0128007012503166e384f681272db429e83c50fce06cc5b9816d0d1e0bdc6008c5d0b0e13da012c21f000e015414383c519323ce437687e701261efc3dd82b10f86389c0128fd3166603144c380e51b3a05ec77d82f7180204d405b80f305ee0f143f3808b0016301c0464135800e0f141c7400b96e6280428d8f8d1d5e1bb46d8800b1a56043c6dc875b077a1ecc28b8cff19560664660861b0af6345c1568f7b1f5605ac5b98a011f562dd4376828700aa1d0409a86dd018e1bbc689883b08163c3a045cb731402146c7c68eaf0dda36c40058d2b021e36e43ad83bd0f66145c67f8cab0332330430d857b1a2e0bdc7bd8055078a3eac3f386e5036602340b58b73078a1d040638da711de20ec6088d7711e221841bd84210116258c393416b9bfa2cb43fe8b151d6e188c32f8ca11a8234fc31784d1018e06d463940f396ea2dac2eb40e596e62bdc00383c50fce195c5498a5105ee049c6008da7199a3012062c0930fce1eec0b68b72804b024c5688ac116662dcc02a82870dda001c1e28c9916ea03945b685d9043e05ac3fe8eaf1b62002c695810f1b721d6c1de87b30f86389c28b89871b3a33fc65581991982186c77d857b055a031468b851b1ef63e3418782b10f7e3eac79c83e501e602dc2f4802509ca34e2012cdfd165a3adc311882110021e8c40c86151d863b2c65a8f031e3a304c5ad8ad51f263e8c34184e707da32943308f9f1f223e04286891d035e21ac0ed883f1942350469f865d0c5e0092079c007078a1bb43f38055072a03cc4eb808c82d7024c37680e50fce05ea062c0c509fd039637680930f76015414387e716e6195c549816d14a2049c0ca85d908820624555867102d62b0431e8da6804b00940fb409381262dcc58a816e81271bb410f81f9000e088c05c8055050e0f1464c8b75012617643f3871b016e17a4126811d014a06cc6fc808d075a156c27e85590d3a1a640ec81d701ca033c5b98af7075224dc54c424d823a2dcc4e9804710ae2c141d684fd0d3a1a6406780e51aee16ea111c00707e103ce14389830c1e03cc58a8a010312110c3b186710ef1024e5b689871a5636c40878db90eb6367467f8cab050e0f1405d85d10b9a1f043dc89831c4e0f945b98f7b049a36c400583bd0f663abc0cc87d919822cb40498eb70c46190435580bb1f563ce42ec84b11f1a3b0c3fb851b0c6a109c76584eb066232d4111424d904a2c5432342238c6603020fcc1f916e62c540b741f9843e14f40038055050e0f143f3830f07c232cc64981b311ae17c403c81f916e5087e00383c505ee0e8c1cc420b85ee32e20fec9211ab507ee21a8310800f221c00340c19df6203a003c007167a2dcc58a816e800f201c00387e701821eec0b68b7283df07bc0c1416d82da2db20fbc1b50c8903665ba88e111ba12146bf8644818303640038b6d0fce01545b986570a7a2a4c36080c10d7e1ef411185d5138a2dcc20d8a930a7a195c14387e7101207dc5d788b715fe132a0fcc8fb03ef14f42b0884b0066161c2f880c513fd07a61d1882a83a71dd43b88702836b015455588db154208ec6168a62834b2dd41f983b882e324a413441118b0e129455d85f081e30d341a980f081b327042c9800716da175406c8601159903662ea800716da0a1c02a88d70a7a044405280d882db195c3604007910e001a081c4e11ab9001e59e8807000e114c5ba816d0baa001c4e080470b26040c5b988570e0205c45b98b050b261f9c48d80fb0c9e1d84420841d125d05c64dd8b61056a1ff426288c118122a2c25b86d10ad9040e3f3811d0a66040c480416d850e01540824111938217543f387590d91011e0928046820b0f146238c990bd21cf2023c1230505001e17b8007074e275c1c68389008e1f9c2ea808d00aa201c079c28700ae260c06c860f105a001458a832105aa031e3128c04818b03141da4047800e1f9c2ea89d7074e02341c6838900aa1bb414385b108822aac0c486710986011c3f385d513ae0e9c046838d07121bb4143805508822aac0c486710b62260c300854f16e630bc57b816c808f2c543b18046811b04946a8405b95261b7a023c60f0ef1001e0038b3c807b048c2fc400780aa1bb400381110a82048c063853d00b6011c046826d0c5a27142ea8aed08d624c44998a1115c60acc5b9841b0c9e0d2404e856109a236342dd88a5113207e40fe803c811b18b44e282870fce11042d88189155619c4576846b14222b8c1598b730836193c079816c808f016c00381110baa1f9c023817104da20b41a5808d16e62bdc0828b2116260d9a0b8c6ed050e01540c486710b621104555805b000e14f44e281230a8204443f38b7308362bdc5008b69020a11ac159864f01e605b20b7ca011b3103ce0b38761136e10f4105870714da06d202dc4c10fce1754079805b02e209b40038541008e0d1c1a5882d054e2dd403881e90dea319a079c4c101e62dd20b6cb730b1a161c41d88410caa0272079c6ed050e01540c486710b62016c55580070a7a048c2a0811109062dcc0b58af70fce03cc03c8761025207dc0b640f38fce0d041a3856106ea0dc407981670ec2170c094897e81e716342c38841139a2922039cca51f561982023c377008e0d1a02dcb750982175406386ed050e01542208b7304da178c4e283470696158444381f703d2))))) (q (q (q (ReplayFast.packedGroup 6 0x270c20d41058f0620fa079c47f031503663f28a930d95031610e8221067102364878cec80d72db46cd8989109d011e2ec803d807a011c2ea80bb07e100f602a80470b9202ec01e87310b9a174421a8241162a07ec0ec808509d6033404687b4808f036401e81d90fce011c58a872516e62ec40b78a0100d503060fe81fa80d702340bd404781b22dd401e89d3008e01ac606883d16e62ec42628b6d05aa10cc43080c1007a03640358b7313a6011c41e883b018a131416a886108660dec27b894305f90306141826880d7076406c8b75007a274c02385930fce2dcc5d88b0516da0b7c07986e101820d0403585e9049903ce1e2830f0e4a07643f3893b07d62af401e8bb116da03645b984c5078a2dd44e9804700aa09fc05c894b020a0442060c11d0dc2073406040d9807a07643f38731010a03642a7855301e62db40bd810f0e39036601e873103b21f9c02a82410396312449d88d701b1043e05c886e81e71cc401e89d30b262b342fe85af019a0b4206cc6e102f503165b98a050d6903065b986e1069a281434c403d807a17544e3408d8dd22aa42a581ec807b036417b803d074e2dcc57b8a011ae6255a01ec03d0a922dcc4318af7140230ec4e682af04460b5202bca0109ae1d1201ec2f7007a0e9c438403d81e634ac087803d1b3a044c2c280d1018a261c06c873103b226646fe83431d861f9c7d583e51fa63bec7c68d170682015c05c893b1c4e15dc370817319823ce46d887ef19fe15ec6558b2d1a4a33ec5b98f7b0a362bdc50080c1069a32d407b8ecb0cba07e202bc1d901e60d04062873113320f143f3855700aa27142bb808d04fe252c16a805701120014188848e83f3328475c411180ae0224151403d818a03cc39881d90fce04441a081f9127600f20fcc73113320d04219853d078a1f9c0fc86af0aae0bdc4e288870aee07a445740c581b203cc58a873103b2266417b8b6d02220d045b98af71402031421b820a82230364066853d078a1f9c0ec873105ee01541d38c01014a27142bb8b3d04fe1f74088811d06be143a0fcc3c50fce1cc417b86d90fb903ce1e287e703b21cc402a81f9199e1d0449d80c70dc203cc5b98af7140200f41a681b3011903ce02a83c5199e1d0406387e716da2dcc57b8a011526195c0798212869b2dcc08e83ad107613f404e869d0c9e1a6201ecb7315ee04743f3868f0d521abc592803d13d50d0e1e287e703b22dd417b8055090a364c4c98c11011a369c1a080c70e810a9e1e0855680872c5402141cf8a7a1af42e08864825733c43bb40d981b217544e340d9839e2dcc06c8549107a04ac16a8a010447321401589b7114504ae0ec81cf01b21c94306856681b31f9c5b983c501b20d0c06c87e7039e1c940ec812b07d61b8408e8b7313320f141d684fd0d3a088c3f3872503b204ac2bb422399ee0d0421982d51076214c11188d3190a2802111cc0915261a642f540d98fce073c39281d902561c745b98b7513320f1466383ab17ca06cc44389ab04460d0405980b7011a03642f48a47108904ae0ec81cf0e4a2dcc4cc8055078a0bec05c827f03d22af44a58057011220cc3c480c5054604ac60a8c628547076439288330c7e1e2402a892f000a214c430837b105a3024153844315162a3c3bb8c851636190c4a488fd054621121a1c12b19ee06cc046412b938a221c09543418e4a1e246a98c04807b161c01e4311905a0a9a0e7c731039e2dd410fcd1507fe0ff466141cf839e190c68a41cf938a0c440ec821f039e2cf2198c15918cd073e3f3871d106a073c05c8814843f2dcc10f8af686232dd402a8241016602dc2f48d14861733ac1174241878a07e2095c241187604aa10fcb730fce2db429e8a930cae1e0410f80f31b9a316a175c9c505d503163f38b6d0a7a2a4c32b80f305aa1c34015864301890b7e5a58be9016e150425e85f0856b10bc626854c820f03ac08342b3944628b460442b1963e2542157c1011bbd0a9e02a86710dd20622141caab090a23b2134cc1117fa00d2095c12b16c909060958c9484472cd459d89c50baa380210fc0eb01fe084a0fcc289130506d649781b483ef11ac57b8bd283b71cc459e8a7a81a7034c16941d98e4a001a040c6e501020b3a0dac63d05a906be3f38b3315e60f2a0d1c9cf11e622ba0b5c9d7074e060a062cb6d0a7a1f9c443844b176a26dc4eb83a71b12031209ac5d5167a1f42049c2410125049662c8124824f262432e400b9d6e002a092c6d30be1048e6558dc909bd047e3368ce4807b049401e40f3824e048c35f40e58c2634aa049ca6d14de134449a841a800f184c003408b98220c2a012ca6d126a3632005c6231041001e0038f390dda0a1c3f38055078a326410f8025023e024c4c3813502d602dc05281af0f760ac40d980f3011a002c012811f0fce001c5ba8055026a05ac05283c5035e06cc0468287193202dc07982b10bd2234c4658d7716e62b445648b331b4e068c534400b9fa62ccc0728d9d02f63bec05c8e27014a0f14005808a835f001c012811f00aa2dcc09a816b014a02e43f3871b035e047c1e286ed0fce17640d988d311962214046841b075a13f434e816d0d3207640eb8a5f14ca0acc70041af962a05ba0b6c53d1b8e1cb20b5c007078a155a09ac3c5050e02ec2e687bf0f72260c30783f109ee2c5421a870f15c5) (q (ReplayFast.packedGroup 6 0x11c05c83c5071d05160a28b3d03f22dca0a2cb75008e024c1ff83fd19ba2db2097c5d506be2a4c29e86f71622084c347814501b1024e049804707460bdc415409382ea04bc5b98a931402361c57b8c7b16e604bc5498af70e62195c3f281b511ee024c44386de82eb243402380b9025e2dcc01e82f7019a0d7c1e2838e825f04bc1e2804701720bdc1c7416d817212c2097cb73008e2cf40fc835b16d9043e6ca824c800f24cc59e888f0baa1cc4499893108d6229c00386910645041e145831c82072184478837a8087297402140959d5e3b0c1f2809481bb1ec443a817a808f0bdc02383c5014a27ca05fceb70359024e052835881170f4c6b14049966a043a023c04705ee2dd404583c508fe1b6405980b716d6149a023c2f701262dcc02480470b9a12b40648dca808f024c024873104ba011c17b83c501162dcc32b8af716ea11fc3f380c10fbe040c16c80db0b0e1d84223878b0f1203741ca80b7017e1b344db8107198e07e2083c58701b62dcc32b87e70a7a05b42e98a31126a0514154893d112a08da081c73116ea024c495878f04ba011c17b83c501162dcc396800101920e543728489001e07e206ec9d702d903264eb83a3110a2e3a024c0930f1e1cc412e804705ee0f140458bf916e62bdc3f38b75009202ec2e684ad104a275c1d184f107e235746da8287039e35d2024c25d05ee0f145fc8af708fe24ac38d80491aba1ab43a484f10c862094366858702b617c42d889d701ba0e52049cb75011611fc04980b3016e2dac293409385ee024c1e286d88127011c04980bb16e60fc40fc409385ee0f140458bf916ea2db45b987310fce1bac38e828702063574590816e8117011c105808a80ff0bdc1e08d0b025e01fa045c03d0e621f9c0648b7303f2280457b8b391666022c066853d07f2195c54987811096027463d81b509d613442e985f710ca0b44449852e811703245b98fab0a363dec7e98093055a3bec58a86ab1d5e00f47c680471e72345c24385750fce389c7878b6d1b3a261c1f7858502ea172415788070116041c5e385071d8610cc1ab8cab0b3236c433786cf035e28d20bacd17090e36741f7858516da261c7d58b730a363dec1568efb0d563abc7c68f390aea3c3c69583e502ea0d5c761823d078a34ac7578d17090e15d46ce83ef0b0a1ecc28b8b6d130e3eac5ba8b7315ee28042428d9300a630441118c7b0cba137c0cc8cc10c3615ec0fb800b165a19fc3a08db1018e1df44668268835f14e40d7417587de2c5465584df0b32350469f83391b6218940ba41af8c3215ca064c03d134e03045b98a0115ee0324066853d07f2195c549884b013a06bc26885d30bee21944f5889310bd03265b9851b1ef6269c5ba80931d5e3e340238d17090e15d43f38e271e1e2db46ce898707de16143d98517039603f4157880715a6041c7d5850705fa2f1c0458ec304e221d46d885990191072e7138eaf1a2e121c2ba8d9d07de16143d9851716da261c5b9851b1ef6269c5ba804701260bdc58a8f8d1e1e34ac7d582b51d860f9406484050b3234fc19c8db1018e05d2045cb75090a364c04541758cde28d2064c2ad1df63ce465581991982186c2bd87ff0f4620646018cfb1e363cc45ad8ad51f263e8c34184e707da32943308f9f1f223e04286898f196a3b2c75b821f1659030659c825e81271f9c57d831f012603045b98bb1040e05ec2928a448127274c57d8593162a1f9c4d3805f11ae05045b98a010e7e215c26289df02f632b46864047808e2cf40fc8b72808f34241988093019217540238b73109a0d7c3f389ab136a268c1d18439108612e42c9858d107601e45b986570ebe27fc2b08a9b096a05d2064c093066212e42c38b731526221c4e286f70baa1f9c02380c902da210441b886704b226a44758cfd0865024e59e8b7516da024c234837d0e7a0ff435340938e5236c45b68b750fce0f143988577050e040c7c685d5008e1cc43f385771a560ab4787833107ca3b0c68b84871b72072c2c28b6d130e36742cc8cab033215d43d98e271982101c3f78eaf180635343ff8887138a2c546938b731ef6146c5008c630e7e3eac77d8cfb1e363cc4200881903ce1dc451a85ad012630120f3cb730e7e3bec58a81e7110e2714631851b1ef63abc1f28ec30baa345c7878dfd165a3adc7658cb5131e104456a8f931f461a0c27383e3194a19847cf8f911f0210243cc89a9107e10e465088f11a7e031c477410385f62fe408143319a1217541988383167a1cc46c28ab9167a1cc4287858709710e0e1988b73109a011c1af8b75090a360422483fd0d4d0d7e2ea84b9138a03242c3864919e90cc61988b3d03f22dca198cb6d16ea17543f38725167a15dc07e8287003a0f440298485193210bc626844d07fa0cc20c5c98917c2062a157c5c901fe0aba1a9cf0f10460d0c78d434d9e1e0ab43ff43438c661e9c32543399a8218ac69f40838166020a190c3c516f508767618d2504390c4631585f6809309b438e828700910c1e1838d7885bf3ae47658a5885470f94637424d85ee0f141f442419c261e5c708422194021d1210ec3e519f50466412811883fb246457641f9962a05ba0fbcf7b1e1e0ab449c41cd9b3a16620e5cd4f07dd00ae2938c110c8600aa0c5cbdb033505ce42681f6823b0ac4307832082231ec43d789ba821f) (ReplayFast.packedGroup 6 0x225c3378b1506ae1602161c42906c90a665b78b730156037c2ea89c5110e08d45b682570532082618688970a2228045548135138a221c63188050efa19bc58a886d078a2a5459181ed06ca16e40db819d042221d41048bb68533037c05586b7167a2dbc5b98887061a201424a873b16da2e9c50088970cde2c5452b867302f226a41d084cc846b1fac345853d152622ac0c18299132e375a06fc20b16de345c2438de9014e0ac41e9836916e602ac06f82ad1e723bec7618eaf07ca33843ec87ef1e1e15ec3ff82c3017208d2161ce27198202544a382c316722ccc61b8268858733847d582c284d32dbc7d58a011f1a20143be866f162a219c2d6826909a22db41d483c5134e219c5b78aa9034e0d5c6a4826710ea053461743a98a360d7c7bd42c38a3628047c688050e761df43378b150d76219c345869309d60f145b6861105860d5e43682f715522a540d3829f06ca28dc0f683730936000c222823902422e22161c3a91ef508d61e2855683372804554873b0efa2c5452b8ae310ce09c411984eb02a22d7432d8ba716d9037e10582c301be0fcc33a81c7033508be7bd835e8337138417b83c519862ed403d8af081bf11042218daf1a2e2dcc05580df0e762dbc402868b07c1037e6ce859905860bdc1e28bf9088208dc5b782ad1e1e3bec2438de9014e0f4c1b482b11d5e1f6476183e50fde15ec3ff8fab1e7237c46fe8e0508a6389c6608095128e2d6c209822f017e3c0c78b8b4706ae103c3cc883f0fae155c05b80b301be2dac3a4837106ea0dcc0cd8ca90f063844709823507aa149a221c13908850d5e7c1831b0a360c741ab4453878a02e42ab444181561cec5b7880516da1a2c1f0c7eb078a24ec2ab42c384162dbc5b980ab05ee11041e283e109de04e416143e196de2dcc055826b061a144440283e0888713bc17b83c50587021c2ab8bb50dca0b0c578832916fd0eb65a383ac88830c34135851116da1fac345853d15261b0432684eb0466135c0d5858b10a614644eb8bb487c3169443a8442875b32dc28d83ac84d320143f5868909d6179a055c0ab04d22dc21bec31d06f90c2e1f0822f061627ec12642a39d860a8a055c0ab16e903a628d8314815703a45b881b701550cc65b6868d0a7a2a4c44389c5097e194c25485cf030503a61988b7101d2095c05c84ab050a2dbc6dd8975191e08dc1e28441110e2dcc4e28c631552280458a866f0a1607b4044845288b70d745498d9c88a7096422d8cc486632dc45b98b6f0882249c4f180e904ae221c05c8c8f0faa36ec500886b150210fc51b851d166200a2074cdfd0882221c5b989c518c63dec77d8d17090e37a405383d306d238a4660809502360e342bd8b711be236bc5b78b6d1b361b54549853d0d1a1a245c785990efe32a436f80e905320fec16880bf0f060b544fb8f03107e194c331879f097e0c4413387f30ff23eac2c88a350662117405c8dba86633c3c1a682ad0d6e1e64697840106460c547c082a906360cc2223c86701ce3782221cb6f15522804284444196e202e41e28556887b0bdc19044278cba147a1fdc68907f5107613384be8813219c204441196e2095c2da4409886a101e5548514845f08bc1f043fb8b720b421fcc77f17e61cd41fbc6c318e90fae5b7854b0e210f9e6f4878319961a7a1f1c2ad07690f866fe8e0517e6329c3bf43d3890e11ea198cfa306620fb2087c27f0cf2043a1d4cf0f055a0ea21e7cec31d5e300c05f8eb7069a0d4c1af43a98ffe0ea21e5cf1718720f1e699840106b10ece1d983ee878732a42f7874c877b0f9431943a98f460ea21dcc82d168a0b4a1c4c2ad100230e4200838886fb0aa41be43b5900230e41af43b3941a37ea0e5c113141a072a0b8c5d502e10eb640e8356875717340be43a9928e0e221c6cec307ca1fba1c4c81916b60aa41c1cc2506fb0f8c1bdcfa306610d7e3d18b5b06b32064612835785523e8c1f683318d060a2a191cf2d08110c762bc881a863715e47ca431595aa206a188cf1d1e650c1e78d880285fb15d43e942b18aea1eca154cfd30d350a2e7e9879c84f701e4280427393ae268c1ca416b874605aa138c0cf0cd5098e13182d081bb219406e426985ee07a2083c4ed020d03060608b70830f2c045b841238226048a061c481079d008606181868037008400d40ab84f62dc2009c3150025026e055809a83cf079c340425f84e62dba12cca1f16e9045e0e38116849b079c2a8423788ce0c6a111c1c70de9087e06583c683ef033c1e141e787de137a0e7c8070b92024a08ecb1f0239072e1f38cba817f3abc05f41af93de12ea0d6c9ef11d505ce4438bb4828b2c7c1588db2825f1cc45a740b196da14ec44d40a388ea08ca049c5490c32132203bcdfd0d561b12023c5390621001e0498b7500ee0fdc02383f50162001c1e28556800f028c5ba809300ee0fcc3988b7315ee190c59e84370baa20e44998931000e229c3b7891681470f145ba804716da024c03b83f707ea02c417b8bf90aae1f9c0238b750f8a024c03b827f0e622dcc57b8643167a13c441c8d5d126624c443a830d1ad21b9c3ee4077808e01dc17b80b9078a0e3a03bcb73028a04bc03b809316ea011c0518af70c8635cc0b984a105ae1c5a097cb730e622cf40238145007a024c3218af7025e0c1c0f4417581720a9a0a2c14505ee))) (q (ReplayFast.packedGroup 6 0x41e2418106831732445b841278e8e24b456d406b9a2e09345a18de91a2e366c1f78df116da1dfc0358126811711fc274808a80d704040c5401f803e04043cd806b08550e3e17b83c5071d01ae6cd8d1700d6109a093cde91a2e366c1f78df116da0934093877e878718641e143d59266172a1e1c5491b410eee4098c4287133bec7818389076a2cf479c42738c3a1c74617827302a637aa141c887071d04de4f7886b0b4e04dc141439b82a630ba067c5db167a134c0678b9285330e6c39a412d877604b200fcd9b1a2e16646f483ef1be238145b68d2b0532005c5f0818b1946007c1e1842a8533345c2cc8de907de37c4702829887133bec7818801071203da1e3cb6d0fd614f42f881ef03062194333853f02961de21c4c1351e720e221d4c0b90aad07be5b6853d03dd0cd66958d17090e37a4053836919c60cd40e5839b8482327a126cde91b360fbc6f88b6d049a10145f98a3d072737a43bf8bf30f36062a1a8cc251f4631044c04335890e37a4053836919c60fdc0e5429999520a62089cde91a56044c6f88dfd1c0a345c24380a706d22f7c2f083a90a3d00166f48d2b022637c47028d17066a2fcc2c7800518ea1b0c28f40a99bd202a21a2c2fb00e902a667580a8866b044c6f88d171c0a2fcc2c78241084d0bfe15d82fe85df2cf41e48556853334ac68b842b07520cd212fc73b16de20146a3421f814e0ac20fdc3d505d9066e2b08079129e0d120b4c0b902630f242ab412d873a0e6a08cc3c90dca155a07ccb71167a1cec4028a57103e0d44349846a81ef3c3c7818353078d037e46c88cd137502ae6a6864105de2852017c1b7005d01766f48d170b3232a407b402f84ae1bc2014c0ab16de0a645ba84530052244c02e8135005e037c1f98b73033a0c0c06d40df96de0a6401480ab00ba0c3408c8b7281b7149c5da83371a3502a65ef87330bc100be1868409014500a60558299005e2dd422989d316de00a40548b730d6e03e2054cb7516de1cec4028b73033a2db45d386b704d100a60558299005e0c3c5ba845313a62dbc06f868b16e603e41f980290d26003c275402980522cf402f8527176a0cdc68d402986f61a2c39d86eb166e2dd41f9885715ea2db4187805f13a6112c6bb80db187e293444385ed13ce04c420180290b220e1405440df8e762dbc402812d16de201439d86bb167a0c3c5ba805f134e14d45b980df07e6036a06fc0df04d104b65b689a70a6903e639d88050efa2c5433789a7001e1cfc0d38179146a21d43d885890281036e2938bb5066e346a017c29901b62db40558453005e1fac4e9853d08da097c5b7868b061a1cec402866f010a07ec21a838b129a1f3c0b486b310a21462017c29916de201406d8b6d0d161fac055845312ca274c29e846d0e76097c186802f078a2aa4337887912b6021421a838b00aa253407c86b30a32214416a86250b35036e5b9812d16de0a64186873b01560f1406d86930f961f34522821f03360e4c6b340db81560a640968ba7078a2dcc39d8b6f100a09a421480cf01b6118a214c0ab053204b45b98b6f100a1cec5ba8ba704d210a41bd830d104a2dbc402873b04d20f1442b8af515522c54337873f05ee2a545538979071605e459c87490a262692231c5cd072716bc044839284d32dbc5548d4a825b02ac5b78299061a2dcc13483b7025a1a4c43a8a4509ee1c8a096c12d04d32dcc5b78299061a1cec05582690d262914520437b96661c02134c4531d5e3b0c68b84871bd2029c1e983691c4e33046018b6f1be236bc0558b73033a36742cc830b017e3adc1a983e505621f643f78d4d069a0a6439d88051f561aec59e8f3916b6104c134846306f509a614c8b6f100a1cec35d8b3d1e722ccc59c84531d5e3b0c68b84871bd2029c1e983691c4e330460180bf1d6e0d4c1f282b10fb21fbc6a6834d04d1118e79c84531a2e2dbc6f483d31be236bc6ce8599061602fc7878b75055a2d1c78b8f05107e110c3eb411995ea0462229c0ab05322dcc68f820a861734ac3bf830b1a8234fc5a186250cf911064f686fc88070f14201439395ea0c344e98857046629142c4840281bf2dd404383c509ca0c3c5b78ba701be0c146f68325016e0e4a16fc2df1e0510fe7618d25077a082c05f442993a614e461f8258878f3c5c1e3440f96de152c2b58b6f155219bc26744079552280446743e78cde0f8626885ac87ab21b420343a98672332a1d0c58919190dee7bd80e99f020c6c07482a907da28bc145436587da0c6c1bd4299853207a45b8429981562c545b98af5033a28045b68b7104ae2ecc12587d5038a10da07bcd2d01ee0f9a125cb71078a02e42ab419d90ae2a4c6ac40ab81562dd206fc897061a144431d87f10fc6221c4e28a0115522cf42ea843f0d761a4c235819d137634dc4ed824b16322a8c36d8544815702ac06f8b3d0baa2dcc5b78805092a1cec5b6861106ca02ac06f8b6f053212545b6846904b10d963be8ce106ca28043378b15078a0d5a1b2cb6f0efa219c58a8a0115521cec59e82c3086e24cc13889688587280452b41e985ee07a214cc0ab01be2cf44e285d5026a221c5b78299078a2dcc11a8b6d061a201439d836516e6037c05582990e762cf45b7830d100a1aec3498135078a0e841f984e10a4e2a5416143a19402225c2c043658d7618443be86931402) (q (ReplayFast.packedGroup 6 0x319c2a0815d17b1042e181810907ca3b0c68b84871bd2087c757835b1c4e145c3f780a707660da46608c031a9a261c6f88dfd1c0a09cc05f8eb706860c1c79c8b75046e34ac7d58b730a363e343108bb50a4e291c7bd839d090631fc64287a3131a197440c87350e9a1e0c41f8f0506221e642068efb033a3672084c2b516e901a643a825e80372dcc28d8f8d1d5e0184102801b021201a41ad8e27130e2dd41118b2b1a2a0a040868db11bd2345c24383b31be237f470282731d6e0cd46608ec3180602fc1a982ad1e1e0f9410f87d90c3635343ff8f3916b6104c40c84dd09aa042c181818900be2d3406d41899f56146c7c68b9b196e3e8c5dd83f71f023dea086c73b1642135426e83c5140208dc18188050cde21645548b9706ae0dc4130899b0b861b32085c2ad1e1e0a041f28eaf1a2e121c6f4821f1a2a37f419a87d906b6389c660861b1d86300c6a687ff16ea3ce411b83031a563eac5b9851b1f1a05cc310839d021a26347bd81cb0f4637c440c8e0517e63adc05f835316b630947d18bbb07ee3e045cd805f033a036a034cb750446345439d8b2b164213741e28b731402269c11b830309822dbc014866f100a335c0b48c0b176a149c29a81ed172e11dc06d800301aa0ca4196826100d104265ba801b04460f141818c0700c2006c1028b7503460a045b98ce110d6035c63182ad07ca345c2438de9043e3abc1ad8e270a2e042c6fe83351982186c7618c031a9a261c6d883b31be23814139843f100202fc79c89a7060613046958fab0a363e3459583550312367402e883f1e0a30e45ad841310323dec6128fa317760fdc7c08b470f3e3bec02f8af50211088e1ff83fd198504265898a010a363e347bd8c251f462eec1fb8f81168e1e7c77d885712ee04241ed41898a7a1fac47d819b0be1035e5ba83c5046e0c0c0b98abd0c420e7405980b70bd22cac523852709ba13545f18bbd1b3e19c41308277150a062411180d70dca0a6c17c823085032dd415385df085d068e5b98a0116de00a415380b3016e0a642f4865b19ae25bc28a401b855a2dcc5008205134e2dd40308d2b1f56146c7c68eaf1a2e121c6f4821f138a2cf409a8f0f0036261c1ad810b1c4e37f428b873b1a3e2c5459b83351df6330430d857b0ffe221c6318d270346221c5b989c518c6347c77d8d17090e37a410f8eaf06b6389c28b8dfd066a330430d857b0ffe2c5439d8987134e34ac7d5851b1f1a1ea402982811ef630446d8835d076637c470282731d6e002c4a3840110320e6c4e287eb08062baa1cdcd9d00ba33e47818f171a6630947d18bbb07ee3e04191879907ae350469f8625146a199c01a41a3812a251c1908db1076637c47028273017e3c0c78b8d33082620641cd8897110e271429e8a9303e214146d281a3126615ba1cdcd9d00ba20fc3cc8323196e3e8c5dd83f71f023dea00dcb7300c2081409a89c516ea2dbc014873b110e318c00d8280864320143378aa903d90a065548a01162a19bc402817918e5006e5d3801b05320a0431d4299860a37b2140c267072233ca139cd2b1bd2345c1fc877f05322fca0c8c6ff0ca61a2c52841858c2e0e6a0c0cb6f05b6169443a866f163e17544e287b70f8e05e40c2883b05aa1a1c429829316aa060442041858a721bec2f9404b8322012c0c2426f87ba0802102cbb300c1050e5b98003120624140a180790ac201a20a9cb6d0fd62714549853d050233d2094cb7102d2272401440fd96da2a4c28c84a910962e92030cb6d040a1fac5b98b7500c20e144d380fd0252275c68a83fd07fe20a2094ca0116da2a4c29e88ab0be6105428c883b10a6187432981df0ee6227207ecb7500c203f4014810b860a021c1e28ded016e1b5a07ec20516ea01844d38b7306062db43f58a930a7a0f2460385f10be601e41e48305098213940438ded03fe02dc36b880b16de042c2d9812880c32dd4181820516e6018407e820500c22dd41818b7302a60fcc33a4153900e1cec5b687eb152614f458a85ab04dd03f607e83f30ce903f65b685db100e172439d87eb152614f42db8a01109a2c5400782d10b7e0cac3388321078a03f45608ad30f0213ec139815301c2038c16a81890e420f0a137cb151402201c2e4873b0fd62a4c29e83c11b2615a445584150c3a20ec3c0826f14c62b0455986710c1221f2030cb75040a01841f9867482270a0427540618e763eac5ba83031ef6269c58a8061001e2dcc5b68a93078e3ce46cd8113033a3bec04a8eaf1d86300c68b84871bd2087c05383ef06d21f6430d83e51a9a146c7c68d2b1bfa1fac15688010642389c0c380051b6202fc7818c39080220645ad8c251f462eec1fb8f81168e10763cf883f00ba37241a843c7938a221c1e34321878a02e414183c713ae27141904061934e2dcc1818b6d0fd614f41e48c07115617cc5ba83030792301c4d3873b0fd62a4c29e841d0606315c24a8b6f0c1219c4030441d830e2dbc2428c4d00a6100c6618da31229100e3f5873b030e2dbc58a8a01167a15dc6d2880904760f821fbcf8d0a3626521a8cde91b3637f428f8b6d105e14b2102cb7503422db45b78b7100521a5c1818c5701720bac5b986b7162a19bc4438c630d1a03241fd8a3480c30f4435b80610c562c5451a412997b20814094841c86233c5c1888d2306a1093613387eb0fa9) (ReplayFast.packedGroup 6 0x19d2012c15d02c6006c3928b7300a2001c5b78805030219bc5548b3915a22b245998a3707ce299c3c58785004906065ba83f30ce905760b185d5138d011e0b1801b0e4a2dcc5ba87e700a217940ae8b1f0792011c5b785a5023a201433781db0aae0b6c0c0873882bb006c0288b730bca058c11e87250fce001c6c98b6f100a19bc1a08ac116722b445648b33146e057429c81410bee1d3c268809c83b724ec05980b710ea17a44348ba10e05011e181823d03b60f2460387e7090a3134029852700560ff43728119008e26d4143814706820b520edcb1f0e4a1f9c4038ce716de12141e4802b180e105466d41d781ba10920b1cbb300362dcc08e87a116dd03fe2688c2e80a303fc0288b6d02c6269c5ae4163803603fc5b7816300a2001c0b98b72839721940c4c87705a103360be80cd10ca0b4427b8bb882e709ac6e54163800e17340be414384d60c3433484d718be08ca028c143003603fc028816309c22dd4187884882c72dd40078b73061e2bdc2928a010466058c2728d370ef9058e32d81511531050e5b9801b01fe2dbc0b18143000e2c4c43589a706b6280439887e70e3a1f7c06081d30ee22a845318a6f126a106c1f08d8c82c7050c5ba83f309c634e20a1c01b102e2dcc00d80ff16de001c0b189a702fa0c0c0a1817309ee275c31a81d70bd6106c6728d8d154a13420a1c01b02c6014407f8b6f16ea003c6d88007007a269c0b88d2b1d860f947578d17090e0ecc2c282b101a21f643f7873f1df615ec28d873102fa3eac7c68dfd026a3ce44c38f7b06b6389c0198cc11b3a02542cc807119561e8c5968819017e3c0c04f8b5b184a3e8c5dd83f71f02030c41f8ca11a8234fc19c8625028505c64d3817d10d61cc43f382af13de068c0b8863909ed058e2ec8b6e81ff33a40c4801b0e5603fc4cc82871752091a07fc0ff162a014400d893f0e5606245b8830f17662db43fa853d01720f1414181db0396058a0edcb71017219bc5548433099a0f344aa8547081e0b520e5c9d7138a10f207fcb7507e619d2075cb6d01fe03ac51a8a9303bd068e47884330c3a373a0c4c93f16dd05c614a88eb1076153c6b6416d90760b54210802a82870b54230895f020503d678782ad0bfd020668b83d30d4632ac6a08d3f1686189433e405181ea0a845b98b75047a006c3f383c900a203d4181811d0e622fd409b827d01721a5c12a83a503b60c6406a885a80a32dd45b7848501ea0c0c00d805116ea2dcc07a830316de121400d8143189a020447e8c110c860ff425387fb055e0bac4ec821315ed02065b78b7501ea050c242801b16e20abc60885270c8605b2028c2890dba24fc0038c11003a113429383fd18861b9404082d700a205c40ac8d8882db2dcc6c989d915ee084a0a1c0bb0b9209e207acb750606006c07a866f00361cac1e481371a1202e460385e514a62dcc57b8a01162a2b9c4d989af0286051c0ae41638b1a1e240b141478a72051c4218a1c82bb2dcc6d38b23155630420a1c78902f219ec69e413798ae32cc5fb40f596de24fc07a8006823b0c5c5b640f586062dbc242842f189a00ac1fe80f5163e1ca42d387fb120e284c338860881eb04241e4893f00a61b944e287e7047a1c94023828704fe1c7206ec58709e9031e5158b6c808f1c9407a811d018e011c16a40c38f3e106204fc2ad187101c615688008037006c5ba83f30ce901862a080ee80370184038820500362dd4049cb7313a6215c2e48a0115ea0dec0078563076e1cfc58a80dd0b8e0b4433685eb03ee29c45368a6f144607cc28c87e3056e14e42658c89013e28d2044c85715fa29bc6de406180e22dcc57a8a0116ea215c102801b0b920184260830301122dcc1028d1f00e1022604484851822306c1ee81f304ce080419e83c1073102265ba8303066608dc260805f16e628044e98b6f01122dbc5ba809307fe0ff408c40939a2a024a044c3c102da0e643ed833d066e080c3c9852709320224192822d044e083406183191701024e39d82f480e32dd4049822316ea0184038820500360c0c2e48b3d026a209c1e282991562165c1c8844480e32dd4030820500e200a4049801b16e6088c1ad89e9110e0a5440385c9162a1cec0078b3d0c0624441ea866719e221ec24f410d94e607d2025c04b16dd01c603082050036024c3218b751b2612640448b6f090a11345b98c110e762c541e0880707fa0ffc18184c10b920a041ad86e500e22cf43018883104e04341418142821b225c488888713d20f544ce8cf110f504165b7873b100e2adc14b8671047e0572044c73b162a0f0440384c10b922dcc17a865b146e02242ce89fd03fe2ad441d8003120608e444540939a2a024a06bcb19185d024e77d8eaf16e60184102801b16562c840c48d17090e37a405385271556280463f8cd5078a0c0c30e85691b3a0fbc1b4821f0fb237f46f88e050fc215ec5ba80291ef635dc4c382ad1f56146c7c6835b1c4e330404a8801020a158c0148aab0e76201c5b98a0116562c842e48b7510d63384205809301ae20ec09b87f103090416787810d128e36c4200859910321d2c65480bf1e063c5c6998c251f462eec1fb8f81168e0c8c79c879906ba04120c4c52715561cec4038a01085e364c5b7825f0b7e19bc43a8a6703da35dc425833e82bb1214029844f051e2242038c20300e2)))) (q (q (ReplayFast.packedGroup 6 0xa3c5c04001938e0bdc1e2812900021a2c3f58191152601b405c88050a0d03f61e4847d016501b629e8395050605aa000cd17090e2dbc6d883b30b0a0ac475781ed1c4e145c0948001000e37a41b48cc10c36006c0ce8efb0af601b404a80fd02c22dba07ecfab0a363e341568f0f128e1ffc79c835f1ef501b65b7806d03da04a43f5873b02ae03f45008b15021a057e5b78485152614f46c9844d0306056c46a88cd1abe2a0a0abc053090a0bdc05d85cd0ba212b417780c905a221940fb406d80023c3c68b848716de36c41d9858505623abc0f68e270a2e04a40038de906d2330430d819d1df615ec15687ff1e72006c0ab8095128e3eac28d815f003604a40f68e2700023c3c5b780071a2e121c6d883b31bd237c40ce81571e720ab42c2836919823bec04a894716b60ac475785170c3615ec3ff84130a363eac6cd8599078a0bdc5fc8f3900da37f47028393017e2e6c18e82a907da0a2c3418fa306363e047bd415f9f1a0d7c7bd4157878a04a43f5801f01fa280458a810d1b26044e549853d0a3217cc455818310a6235446682d514d228b405840fd83e62dba00fc7eb0a7a02ec2e685d1072e03f2000c01b025207b4135884d09d607d45998b3914020f145b787eb0a7a05840008aab081613440d985f280032dbc000819d025207b400f826b109a13ac0b08f8d078a055c0898efb1c4e345c2438db1076616142b28cc1012a3abc7618c031bfa261c7d582ad01b2057c7bd4161878a11fc059c5570a4e02cc05b8b6a82bf3bec68b8487076616141588eaf0a2e3b0c1f287ef0af604a400d8de91be238141398eb7017e0e247cd8a751f39055e5b7801f003604a40f682f704d61fac0838157109a13ac0fa8b391666018c55580d9046e2ed431088a3073a05840af8bcd1711007e00d812903da00047d58b170e76067417b82ad04d6389c5b78a931e720624500884d10d6048c00f8001033a3bec0f68e271a2e121c5b78db10766161400d8129031237a41b48cc1012a366c2cc8a9304d60bdc39d8b171402213443581231a5601ac05f82b11d5e145c76183e50fde15ec75b851b18063eac156806d1f1a0e247bd401f803e3e340c2c47f078a155c05980b716d6149a036c08716de0a241e2847f027613bc5b38229045629f403682bd06dd048e275853d0bb6074a00fcdfd1b3636c468b85991a56048c702819d1df6121c5b783b30b0a0ac475785171d860f943f7857b0aca330404a8071003e02fc781809f16b6104c20e83ac82272c5c094873b15261fac29e85c9100e073c4ae818505aa214c0d98518800307b40948001003604a40f6826b162e2dbc54987eb0a7a044c59c8b33047a07cc6c980eb0be622ac01a8a0110d6134446a864483a727bc16884d70b46239413d8adf12e618b41bc819b068e275c28c41cb824e00ca031c86b140214f42058ce503a629b453784d10ed2141c2f986a50b4224d2000c84d16de12140e581d9000210bc226811902b6018c54141d996de12143f584eb089a056c00e8a83050e19c4283845d10c9072e5b78289090a00740ad844c832b09ac5008a930fd614f45d2864d09d6072c27b88e111920acc20540d98cae1cec1358b6f0fd614f40be886501b2141c0ca81d9150621dc5e541ff8e761fb412e8b4e82af2dbc23f8289131628640ad815710ba105c36683f516d61b942aa41f78d7608ec2d441138fda1fac08981f58e761fb401941f38792155c05980b716d61e320f6c0b9071d06261d58172803f37a46958db1003e2dba094c12903122db45b981ed049a0cc20f6c1a116dd075e549884b0cb105c66298ae0825305c45b880b9025107565b98e05000a116c5f941a7936e228a0c4cb7104ae1f520b8c2a102e206240d38b6d03aa14f43fa872b138a2dc44dc85f101721d5c5f3824683ab05c44e281a716da1fd429e80dd0312006c395868d08ae14c20d3cb71017210420c4c7a116dd060640c8f03055203d41c1417196e202e41e2855682c72bdc0ea415d96ea0bdc4f2837506e2170c12c41479ef62dcc7c6851b079d03fe3f388d702f503465b78725163e1e1c4a88dd9050e0072012c86b14c5006e00d8025102d03364e2853903ae051a028c7250f12167c02987ac808f2c9c39289c516e6307459d8b351c021f9c0a38141084a193c31a866d013a1eec3aa8abe804b006c0b187e700a22dcc0238b3915a22b24599826b134e03340688b75004a0c0c1ef40d1814621ac2c380ff1565033600d805102c62dd40238b3d16722b445998b73134e033418180d10bb22dba068cbb5148e275c700840a819b0ffc1fe86e507e102861578d8e808f00945b98b750036058c3f38051000e2dbc02380a10a4a2ce45688ac91666269c00782330b0e30bc26881a715650286012838516e9011e00d8b7302c6001c5b7830f004a13940288d9318b22ce45688ac91666380455a80a0804b2dcc00d81630fce01447d5804702ba00940c08ce116de00f40be817304d603344c381711b3a05ec6958efb01a218d40c440d19f1a2dcc28d8b3d1e723dec1f28ec31d5e37f468b84870d560bf46708b6f1b620ecc2c280d10fb21fbc2bd8599195601dc04a80710f4620645998b39163e1c943dd87cd1216389c59680bf1e06027c5ad8c251f462eec1fb8f81018620fc65083390cba369c081897d151612320c0cb7507e6) (q (ReplayFast.packedGroup 6 0x2ba4156857b02661ffc4c38fab002e389c59b81f11982132c6ce8095087216644a380551ef61d2c20080bf1e063c5c07a83150276023c1918f8d0f32117c41f8dfd00ba34ac07283d90c1a04aa016cb6f0252000400d802d0e62001c6ea8810805b2dbc68b84871b620ecc2c282b10252000400d8b3d1d5e37a45b98df106d2146c50087d90e762ddc58a8d1f14ae10dc7878bc31df624c4499862d055a04cc4c38237002e389c0f88cc11b3a186c2cc857b0e960d3475b800b128e00b45b98129003600045bb8d17090e2dbc6d883b31bd2280458a873b086e2cf452b8931126604cc00b8e271be2261c0f88d9d0b321d2c11b83c10c5a26bc5e184850baa209c02c810316de014c1e08485058a022c0a781391b2e012c21680ec82073e346fe8129100e006c5bb8d17090e2dbc6d883b30b0a0da47138cc11d5e347c77d82b10fb2186c2bd834d0e762cf45008b15086e295c49889330266261c28d89c518c63dec48881030ce207b2016cd2b02a63e340aa823716de041c01641559bfa017460c8f0301ea104c40c808f967a146c7d5808e82a72dbc02983c1090a0b14045814f0272365c02582f304ee10b41b6413980322fe45b7848507d20b4c21684d905e2224202cc2ff14060162099cb6d02a614f43f58a9314722e92090ce271a2e07543a588d10399040e7578eb7055a389c787801b0252175459e8d1711a231146ce8efb0b323eac0058ca9128e1e0c2008c190301039e162847f184e221c36f40878a72256c66c87c90bed00761a182ad071100060008b72802f02e413f825704a1000600d8129031e00740438a01162a00043f3800703f22dbc59c86690cde1df418683e710ce35a427589f080030f1400d80870a363e3417b81290e76007468b8487000236741f7858505623abc6f483690fb2005c76183e503ce1fbc7138cc11806353407388050cde1df4436829f01560cbc5da40e7803a005c1f28ec31d5e345c24380011b3a0fbc2c282b11bd20da43ec87ef16da00a40f38e271982300c6a68987010e006c6f88f391b6216643bf8fab028d02ae7d58f0f055a1ffc79c8efb012a251c5ad841306b23dea00bceaf1a2e000400d808702520074090801702520484402801b14020bdc39d800116da12140558efb15ea215c520891f124208f45da8c1110ea040a055c087024219bc00d8b15140216b45398a710cba00045b68987025205d44028eaf1a2e121c6ce83ef0b0a0ac46f483690fb2389c660861b1be20ab400e857b01ce002c3a584051a56172433783c5162a280402985ad14e229cc24281fb1b2630443be8553119a236443d85bc802f3c3c15684871b3a0fbc2c282b11bd20da43ec81751c4e330430d8b6d05ee2c541e28df10cde36bc2cc80171d6e188c05587ff1f562a54402851b1f1a1cec79c8bb51ef60d7c4a3800b1df6290448f8921067a0cec19288750406084413440179bd21d2c00b830a8243006c50082f7025200045b7848502422bd442b88ff02f62ed46088267067a0cec1374121803a3c3c1568eaf1a2e121c0008d9d07de16141588de906d21f640ba8e271982186c6f88db10b322db45b789870e963adc31180ab0ffe006c043851b1f1a3bec4108947015d040e19e833b07ba3462073cf0f0ffe251c07340179402005c6d6844519920aec55a8a710e11039e28d8f8d015f3eac79c822e810f04a400083c5003a0bdc0b0801b01fa2db4043800716de19a4186880515ee1f9c39d8a9513322aa4103865b146e1d240a8875306f20b4427b810310ce039c0da4087810608dc1e282f717f213bc09c8087051a281c05789f519a61b9401182d30b6604cc090822504ea03540d4843b02a9058607e81610051079e1e283a883271edc0bd418f95de2a3c6f1416b863a3eac1548f7b1f020d9209dcf810636146c1be401d831e338400d8129031e280439d82f71f1a2c5c0008d9d16da2dbc6d8819315ee05bc1108b39166625ac4b3813b0fce2dbc6c98c59003a014c242842f1822380402880d10ef605b4383874f028104ee086801b025208844ac81030cba3abc4c38d170b320fbc65584870b0a0664355806d1d86300c0338efb012a0ac43ec861b0af60ab47d5851b027634ac0f38eaf02d6389c5f98eb7017e0e247bd41939d5e345c24380011b3a0fbc2c282b11b6216645b68b6f130e32ac0cc87d9003604a40c78067055a3bec7d5851b1f1a02a40b5861b1c4e15ec3a58eb70c46002c0c98d17090e00046ce83ef0b0a36c42cc8b6d16de261c655819901523abc00d8129031e019c77d816b1c4e1d2c0058eb705621f6430d857b046e37a41568fab05ee146c7c68b171e7200741998dfd19523dec1da8f03020a30620c9c0bf07123dea082c78300ba38440828d2a831f04a407e818f02860584014418f82c22dba09dc3c50b92205c0d980a0803b0bdc5b781070512021c1e286dd003a2ed408c826d1b3e0afc26d8b7e81a70c1409d828916d6319c026815901e503162928056811f0aa47bd8382805b2dbc02983c9090a342c1448847005a031422780d3031e064c338820f011e0dfc2d6834b073a122a0f6c04b194506460be8b1714020434672840b0cda134427b8c0511cd05ae05c827f102903fe48980ff16f101b66608077174e389a033cb1314022bd4489857c80632dbc7918f25070200c41c3806704ee) (ReplayFast.packedGroup 6 0x21442b89d3148224844a68a23078a2a5428c83630a72086c190401780be2dcc5008eaf1a2e121c6f4821f014e00240ce8d9d07de0da43ec8df116da00b45ba83e51e720034787800116de36c44c385990152186c00b8b7300120674016805f16ea2dbc500818f10ae274c00081c5090a1cfc58a8b3902f610bc60887e3011212846a187a50996290452288b50cda233438140179d86300c6a6873f162a064c713874b002e06f425080930215005e7d581468013345c2438de9043e3abc000800d005a2dcc02f80171c4e145c1e282f71df60f9428d8f8d014e28040048ec30fde15ec00f8a9515521df4642886d06c60dac10d849b06e637f46908ce3198202aa00fc02d001200a402f8b73140200040068b75078a0bdc7878db1162a007c0de81c70392126c25083f10dca2ed403e80b7012201ec5b1886d0162042c4168a4701c2038c63b8a5e803f00341568f0f00123bec000802d16e6017c00b8e271a2e121c6f480a7005236c41d98369198202544a383e51d86087c75785170fde15ec3ff851b1f1a3ce47d5835f1ef5005e122838e8013017c5b98a01005a063c00683c505ee00040e28b1500d6005c1868a9515521df4337880510da219c46688bd11b216b4004836306d61344159821b06f2107c4a6832109d6053415c80d6802f00341568f0f1df6345c2438de9043e3abc5b9805f02ea389c28b80a716de36c41d983691982186c2bd87ff1be2280458a810d003e261c00b8b6f00be2dcc5008b15021a00040168b75003e05d40e287eb02ae057a00bcd9d0b321d2c0058947002d01ae1e282f7038e126c250806a803f00b45b9805f078a2db400f87eb1b26044a035ccc3176a01ec3034063889e085403f405f96ea017c01483c508fe02ca016c02d034200a2016cb7105ee315a006c02d001a04d200dc109093a10ba006c00d16e6338400d8b7507e6017c2eb802880bf03f45ba400d96ea018c035886b0002006c0de8b1f16e6146c7c68eaf16de345c2438db1076637a40538369193a3b0c601821f015e389c28b861b07ca35346fe8f39005a0c0c5da80b1130e3dec006801b005a01ac1818bb516e6275c3f5853d109a032427585f3152614644358b1f00020714250818f0986291c0868a690206289c26888891672296a006cd9d001a166405f8ca9077a01c43d18819001a02fc7bd862106062ed41d2839d1f56146c7c68f390942149c241898d0f0620fc782809f16b630947d18bbb07ee3e040618efb00be036a058c9d700022dcc5b6853d0fd62a4c42680c90a3213ac45585f310a62db454984a1140203ac16a80b1145a37e4322410393ae14f43f580c909d6060a035cb6f0bb2006a031c0010036071c018cb6f02320ff4217401b96e600c4014801b19c22dd423f83c50165006e5ba803107ca3b0c68b84871bd2087c75780af1c4e145c3f780a7005a00a46d883b306d233046018d4d16e6040c0338efb012a3eac28d8f8d00d6261c6f88f39020a02bc7138d17090e37a4053802d006200a46d883b306d233045b9810300ce3bec04a8a011f56146c7c6806b130e0f94761821f1d5e145c3f78c031a9a37c41358f3900020714549884d00c614f44358b170bb60bdc00d4063820e00b400081c516e609ac0578b170206280442684eb03962ce43f5806b031e085c0318aab1146056c54141079bfa381413980bf1e060f8c7bd41059b3a16643a580bf1e060f8c7bd40d38372034a081c031005211fc1e280b280d700c41f28ec31a2e121c6f4821f1d5e02bc71385170fde029c01680291b620ecc1b48cc1180635345b98001038a2db46cd819d0b323eac0358031005206145ba406b9f1a146c0818d2b00d63adc05f801d1ef500c65b9803116ea03f4670403196e600b4057826b020e2dd4091800116de121402980ad025236741e48067046e2c5c500810d1f56146c7c68e27085e18842ab806500623dec05b8105082e0cca082cb6f090a000402980ad1bfa261c68b84871bd2087c7578517014e36c41d983691982186c77d857b1be22c5c01685990e9632a475b800b0c460e240828cf8825321340ec4123962e28040868b6d032a1fac2e68d930225041e5b781f316e9034e5ba85d70e3e034c12c40a39626280414983c904d6028c554886b080e173449681ab081610cc16a86850afa04645108539060230a2081c86b162628041358b6d0a7a1fac54982f702461a3c2638594815f00040168245071d00b601681a10051022e0b88ada805b00045b98b7101160704057802c81db2dd423e83f50a4d02be6708b75110e0f245b880b9138a376c5b5804f15f226c407788f9029d022e045816916e1022e0d08028805b06845b7401b8b8a074a00bcf8d0a3602ba000cb7516e604a4000801b167a07e4045802d003604a40008b3d0e7620140768029061a005c35d869308d60b0a076c02d000204a400d873b167a022c2ea880516ee280452b80f9126224cc5d3801701da21d413440ed85ee08dc05c812d04aa205418c8285170213640ae40e58ffe0f2a045c129005a00045b687eb0661016668b80a917be1cd41208d0080972dbc14484ef1ab900b668b848716de36c41d98585056204a400085d500362cf4757802d1d860f9444381351e1e001c6f48b731be20da40c7851b1402225c3ec87ef0e762c5468f8a571a4e10dc77d89331352))) (q (q (ReplayFast.packedGroup 6 0x342200ac4b11b2602ec02280b7026e17a400a8cd7100a19bc1a080871aee369a006c00b03860002005cb730016058c004400b9a2e121c00683d30b0a0ac4757800116de007407e801f1c4e145c500851b1f1a00243f3818f023a36bc79c8af71df6071411e8bf71f562ce40118f0f055a0bdc1e081b31c022a547bd809d0cae1d746ce8125028216642a0800b001200041578dd303c5002e69580810332330430d857b0ffe0d7c4a3800b002e2cb2011c001003e0714004823d17ee2ce450087e7031e2bdc11080c5062614cc09283c90eba301c700809c803f0914153401d82d22dc2006c0090002071424281a1031e001c58b80fd044207e45008313167208f4608842f102e019402983c9014602b460380511c0200d446a840a80132dcc00680090002071400e800d0012347c5b9401d96e2070c48c8a40801b2dd4004802d167a17545b98887138a318c00081c5003a08d45b688050c2200e400e802d100a007c1868b7300122cf40c785d5110e00a44e28001038a0104004801f110e00b400685d5138a00045b9801d078a0bdc5fc823516da00a41228243038206fc23f82590e3e175c4b88c67004601340ac83b901e6108c4fa4041966e1aec34986e30d9e11ac4dd89db0bb2022c281859115160c246048a17144e2b7201cc20914022c5407c81bd06410076016801f005200240008b73001a0ab477d83e51d863c3c68b84871bd2087c0538eaf1b620ecc6f883690fb21fbc2bd87ff1f56016c4c380391f1a146c5008b15021a012c6ce8599015202544a380411bd2007c014802d00b6261c00081b71bfa36c468b803916e628047d58f8d162a04340258d9d0b3232a424383b31be2381400481c3048a3abc76180a706d202a460188970a363bec1f2821f0fb21fbc2bd82f7046e1884096804f090626342158eb7017e00747bd404f9bd2007c0148d17090e36c41d98df1000206dc6fe8e05005a090c0e189871f563bec1f28ec31d5e087c05383690fb21fbc2bd800d055a2dcc0048887138a318c78786771822328c4ce8f7b17be040404a865d01ca3c0c05f842b1952166439a8d9d019e34aa020ce270e9602fc78180f51e2e104c40c808f037a37f4020883f0f320c8c65b8fa317760fdc7bd8f80809700242ea8887138a2dcc29e87eb1526060a01cc00d055a3c3c77d801f001236c40148de91a2e121c1d98df1005a016c4c38b3d0baa0bdc1e28bf9009637f402f8121017e3c0c78b8001038a389c5b9847f003200e402e8041107e1e641918eaf1d86029c1b48cc118063adc1a983e5043e1f643f7857b0ffe03d42098cbf009d01760eb80328083007c014898700122cf42ea8b73110e27146318de90002345c6ce859900ba32a46958783104e38441ae8ca303ba26dc020405f805a007c014800100b606fc0e0824300b311fc38f8d91089900e66f4801f0052345c2438db1076637c4702800d130e0024443802d167a17544e283c5055a3c3c77d83e51d863abc10f80a706d21f643f7857b0ffe2dcc0c78c630002071449983d50b7226ec69589f713b601647bd8095128e100402f8e2702422cdc05f8f0301ea3c5c02783230f3220fc02e8d9d0a7a141449585030cee00e4045405f838a070c0878b210115016e00f802900122cf45b9818f0baa221c4e28c6316da14f43f584b91526075c02d892b15d607bc0c18529092221940ef86531266052c05e89bb049e1c6445f88b90a8a28642c88778809f007c01485d902d500b600f81a10051007e004805f167a17545b9801f138a003400081c5110e318c17b802d110e0f445ba89c5048a2f3c0e08209058a11f4293804f16d500b637587e300c22cf42ea81c50dd61f8c1868887031e2dd44e282c508fa201435d802d0d2611ac045811101be2c845858591096e06c44fe8a8b158e22bc2f684a480c328040358aa9038a2a541868887031e27140de81b900c62c845878b071782204c26582e70dca06ec030871480d72c54190406394022cf421b808b04e211aa02fcb7116e6002400f80b9000206dc5e789c5038a221c631805f0012221c5b88b7316ea02e400083d1138a0b1423e80ed009e25c202fcb150cde36ec488404f809e2be44d882ed11f203ba00fcb7516de2dcc00f8009123200040e2848503422cf40168b84803f007c5ba402d8942149a00fcd17090e37a40538b6f1b620ecc1b4802d1c4e33046f8801f1b3a16645b689870e963abc75b86231df60024000800d043e1f6430d857b16e6017c6fe8ca9046e389c7d58b6f090a0ab478787ff1d5e10bc60884a11ef60d743c18c1900c60bdc0a940639f1a146c07b405f96de014c1448062803f007c0048001038a00b459e85d5138a2dcc0eb80331266221c02d88c3137500b65ba801f00022dbc0e081bf005a130c12180530a4600341368b73090a3044304867100122cf40c785d507a227140e282f7089a056463382bf0e3e0a7c1b38d030f562024590849303360f842fa402d96de121400f8001037e30443b3824300a6148c30481b70012113404c8b6d05ee20ac07383a5027a11c4239813e803f06845b740178372086c1dd400996e6002442b89d3005a017c0068001038a063c50080170e7e2c543378805167216b41f08a6f003e06f4250832102f20a946bb85390a9605242b9401f8efa21b43378a01162a16b40e282f7061a) (ReplayFast.packedGroup 6 0x13045ba800108b2182c01fc0d5077e0ebc01f8d290081011639e8000802f2dd40228b6d07fe00bc00083fd002d01165b6873d000100c663a898d075e34a2017c03916de00bc0188494805f00bc5b9403196e207a4000402f96da2ecc58a803116ea2db45d98b6f15520fcc337864314be219c193886d100a00e417d8499151a012401489111a1202e4017404380722dcc68f893f16e600e40258b6f155219bc5b9803909e6270402185d5064e2014022868d109a1fac345888101f625a41c58b35167601bc2368873132e1ae435888550a862bd2022cb7516da0bec35b8a01008d010e5b9803916ea2ecc5b686b7140213cc126804316de1a3402283fa80972dc468f404996ea00045b6846916de2014554866f12b60fac43a816705b23412023cb6f100a00e42798aa9064e2dd40008c85008e00a430f8bd718a20b9452a85e905b2337c43a82c0808f17545b784f31382164c3f38525098a05044b482d51236160a022cb6f155232143378997163a292441d8b290ca6194417180290eca23740f5404396de2aa429b8451081e248c05d83a080830aac08b834480632dbc0008d1517aa19d466b8a0104bd0096012832307da261401840398416000201acec305bd00c67cf807280230b1c1668010805b0ec4132846e8057121c1d983d2804b3e8c27340239f4630ca010c57b060d007e1b082a2803b032c010401b86ee026a00cc11b0719005e6238083059d00565748b0915c9004e3a18074802310c44de89ba801b2dd4234825880172db45b7801900760b4a004c7f50a7a271406e40018012205c0008013037a0044005800d00120c340628b728017004c00081bd16e63dec006800916de005c01e8f8d00160044110892d02e6261c589816f16720c4c0338efb1f56280428d81351e72345c2438db107661614158886b00260f9476180011d5e06dc71385170fde15ec00d80151a5600746ce859919560664036809507c63c0c05f867f1a8234fc19c862502d90076008800d026a2ed44eb818f1402002454987911c020f146594015801600444358009001a1f9c2e481a3035a06bc0d38014803700340c78a0100222c4c09a886b0012149c52382e914d2301c6598e00802f2dbc004800d0022088449681730026034c000401580122dcc57b8011001a172429584f70c9e074414e88930141004e00680110026005440280090fce00040e28017110e22142d2887512760fc200bc00d0016004400a8805001200040e2872f10d605144b6851c802b00240088013001a269c0058135000212845b78b73031e00540608017002617645b74017807a291c0c8401590d609142ab890d0a4e00f41744013801a0044009800902862dca009cb750026004400685d10b9a00245b9826b025e13ac3e4863480273abc0058ec31a2e121c5b78db1076616142b28009002636742cc8b6d130e32ac03b8c03002a389c59680bf1d6e0d0c0068011162e03fc77d8f03013e0f943558dfd05fa1f643f78d4d00e204d479c8b5b08263eac0be8b731ef603a4061883f0f0620341f188171f1a2dbc5b689871b3a36c46fe8011001a002c0048001038a345c00c817f0ed634ac4038639039e0a4427b8042802b003460f8b75001a00240088b6f16e600543e6801700020034121801316da2dbc0df81c100b1005e01e863510ee015a00ac00900222dcc58b84c30c8d004e0098009002200340c48b7280272dcc004800d16de002c5ba818f0022004c09a81e6802707fc59c8013026a271a009c0d9155611fc01e819080230024006800700222dbc08e8b728023005400081bd002a00344d380010012001c5b78aa9061a1f9c0e288050cde2c540098009001a00540038b6f0002128c00b8d090021004e00d8587185e33644888b7280230f1427081c719862ed4008807b0025005e00a81c30001005600b8009001a001c5b782f700022dcc1e2801d002e0024006800716de0054684844316e9007610c821b192e1df200bc009001a001c5b7800b061a00040e2865b100a19bc58a8179002e2dca00dcb6f155210d42048068802f2c543378aa915ee2804292820702a235a427b8446802b002400680070002090c12280150f9a07e45b9401596de19bc4028aa916b20f1427c80550cc900360008b7103862dcc12581630011002e00b80150016002400687e70b26274c0008b7316ea08f40a081bd038e1794262808d003a00c200bc00b002a00340338b72802b000400b81bd002e002c004800d002a0c3c62c88d70b26274c3f3814107820e640038b6f100a0d045b984c505aa00ac19b8176802f0034005800915f6001c5b7831f16e619a45228206802b00240068015000e2dbc6844015801a000412282a70012002c0068001038a2dcc58281c3167a07f2006cb710002070c0058009000207145b88b1515f6067c1cf8ade80172dd40068b710016005c000801b0bca00545b981bd003b00243f38001038a16944028b1f0cde076c098401b8016005c000801b16dd005e0068015002e2dc40048d07164e1a543498875125210945438b72802f2dbc0298009090a002c2f2802b0002149c321800d16e22dcc02485d5138a00543f381c5163e02b402880d105aa14e406680470bee19b438e8b370c5220242b88024802b00240068b71001600040e2800705f62dbc1e88015001a00245b8800716de)) (q (ReplayFast.packedGroup 5 0x3408a8510801b2dcc16d8002800b0014014800116e2095c3ea8c4f037e1772005c92716f9002600481e9000100261e280b9061e27ca003c001198e000c09a8b70800b00041058b73000a001c0018ce1001a0002002c00516de003c0018b27000e2dd45b7800108d234445b9800b0006278c0038b7116de00240008b7510d6227c5fe400f8386001c05c827f1029002e27b88a3023d001e00381e90001001e5b9800716e100260d2803c800f2db4063868f16da000c004801d0df100160b18b7280072dd4000800516e2000c0038b3d16e60b0c499893103e22db4234873b0e6e00ec5638a01162a2b8c577862d0e7e2f0c69385d5074608dc4d0887f00261d0c0058605031a30ac13382610a8217cc2f883e100f219c45d18a8306e20dd44cd400784160002002c1e90001000e00b8b750002071c00183fd0d4d000e0008b75002e006c0e18039037a00b4225846508b21cf46cd8e271a2e121c5b880071bd2029c2ea81c50fd6061c6d8802b0aca330401382ad05f63bec6fe8b730a363dec7878b1514022cf44688a47034a18542248d2b000a32147c6810d1d86087400c800f0906197401089470b720d442008c73155e00d440c80031e2e03d40188c25003e008c3cc8024805b009c17d801b002e2f440e48b7500022db401d8469005a17a401b8c2b1ba207940f08164805b000439e8b6c804f005c5ba8001038e009c1fe86a6804f005c0e18b7100722dcc01384f3008a112c54b8626804f005c5ba8001038e009c1fe86a6804f2db439e800080372dd401c8017000207240e18b710baa2dbc40281c50a6a2db423482fb005a009c24b85e9096600dc0f181670052025c24082e506ce006c06a40278002070c5b885d5038a2dbc40285350de62db200bcb75002e0ff41ff86a70001003e2ea8b750e762cf40078032802f2dcc02184c114020bec3a884af1a2a19d400b802f162a00e45ba8001007e1754426873b167a349c2258a47089212140078041008613045ba802f0072005c01f80010e761124242800f0896119459e87eb0baa0bec25784dd0ce2009c02381e90001011e019887d05b224cc3b6827b12f60d3c0cb883114f1010638185ad10da29bc5368831008e175459e892b09ba0bec000804105ae013405a8af905a20b8416e832b01e20d22020c00116ea119402080b904a5011e0198b37126622846d288871905009e338804316ea00bc01c8017007e000439d8449090a003c22584650baa2cf44958495022e009c4bd804703d20002023c03310fa24cc3b6827a807f130417d84af09ba1d445ba800116e2272405a818b0faa096c020845508f200fc4cd404185f6) (ReplayFast.packedGroup 3 0x2c000820b000a2dbc0d0800300262dca002c00516e207a4000400580020e8c17b8005167a2ed2002cb731402000c58980170882002449380050baa001c0068115111e00545b68aef0afe003c3f5868b14661484008400980020bdc1d18bb4800f001c0044015800e005200bc007024d0036003800c80272ddc003c00706060e9c43840118d8e092451c8262801f0b241658010801b2844610400b814a0f146b0400585ee00141d3887080132cf40054005800604d40d08004800f00240034005800a000c5b9800d000a2dcc0018009191e2b0a006c0071586))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800000a00000800000200000000400001008a004000020040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800000a00000800000200000000400001008a004000020040080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800000a00000800000200000000400001008a004000020040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 74, 85, 87, 91, 100, 122, 157, 183, 205, 207, 231, 234, 243] 0x804800000a00000800000200000000400001008a004000020040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
