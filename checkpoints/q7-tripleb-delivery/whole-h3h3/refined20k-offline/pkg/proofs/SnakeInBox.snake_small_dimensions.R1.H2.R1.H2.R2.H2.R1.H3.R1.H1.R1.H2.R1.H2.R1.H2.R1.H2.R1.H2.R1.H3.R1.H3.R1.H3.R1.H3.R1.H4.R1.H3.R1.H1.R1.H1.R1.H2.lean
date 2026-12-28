import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x87)) (.fork (leaf 0x1c62cc51883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1b23542c855)) (.fork (leaf 0x1622bc568a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762744d81b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xd95ab248)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61ec3b873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbe15c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3946686d)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x116a2b)) (.fork (leaf 0x13224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba354668c5)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e25c4781f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe3dc037e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc357f23c)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee35c5b897)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdf5b724c)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2c45682d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd1d9c336)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2744688b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb255d2b8)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023fc7e881)) (.fork (leaf 0x14227c4c821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xe95cb252)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbf57723a)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda14426845) (leaf 0x17a2b44e88d)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdc5b1360)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xce595242)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623445883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be36c6b8d3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xe6dc6250)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c434831) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2744c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc6d8623e)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622bc568ab)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12781e)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5582f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd5da4246)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da39462865)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x139842))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb6565234)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e470881)) (.fork (leaf 0x1822844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xed5d3254)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239c638a7)) (.fork (leaf 0x11718f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbd5732e4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023c440871)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdb5af24a)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61cc31833) (leaf 0x130830))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1161ed)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121812)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023846c8a1)) (.fork (leaf 0x19226444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba36c668cb)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1288a0)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc4d82302)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x104a07) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da394568a5)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe05b924c)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x1622bc558a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x123896)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb4561234)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xeb5cf252)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 13 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b23544a855)) (.fork (leaf 0xda1942682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1111a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc157b2f4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a859) (leaf 0x134838))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ba3544e895)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdd5b3364)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b45282d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4688b1)) (.fork (leaf 0x10d197) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x122894)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e639471863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f89d) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe7dc8250)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4781f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x124898)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11518d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb8569236)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x20238460881)) (.fork (leaf 0x1c22844e821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xeedd63aa)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43582d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x4f01e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3a473867)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125643274))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xde1ac33863)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12581a)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61dc39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcb58f240)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023846f8d9)) (.fork (leaf 0x19224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be27c4781f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc3d802fe)) (leaf 0x10e1b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1be36c4f89b)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdfdb824c)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2f45682d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea39471865)) (.fork (leaf 0x15a2744888d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb355f2bc)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844f891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xea5cd252)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2402803004003004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee39c63867)) (.fork (leaf 0x16224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc05792f0)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x17e2bc4f88f)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x145683504))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdcdb2362)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x15a2ac4682d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e27c4b817) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcf597242)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0x19623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1d239c728e3)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4e891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe75c7250)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc758730c)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe25bd24e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63746d8cb)) (.fork (leaf 0xea1cc32835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11b806)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c470881)) (.fork (leaf 0x14227448821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xee5d5254)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7506a)) (.fork (leaf 0x1ca29451825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11d80a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f44087d)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdbdb035e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc29833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc558a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcd593242)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe65c5250)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x11f88e)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de39c578a7)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe0dba24c)) (leaf 0x1131c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda19426845)) (.fork (leaf 0x17e2c4578a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2744680d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb5563234)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x12a8a4)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e88c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e434839) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x17e2dc4f897)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12689c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2c45682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644b889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd159b244)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb155b2b4)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844f899) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x129822)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 9 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61dc39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca13422843) (leaf 0xea1541a815)) (.fork (leaf 0x1d22c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x120890)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1101df)) (.fork (leaf 0x18624c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe35bf37c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6589b)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd85a9248)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15e2444788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12b8a6)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x4e01c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e27c4780f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbbd702de)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20238440861)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xd9dac248)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be35c63857)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcad8e240)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1181df)) (.fork (leaf 0x15224444809) (leaf 0x13683c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394668c5)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe45c124e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x17a2ec4e89b)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdf5b736c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105603262))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2b45282d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422644a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd259d338)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea394718a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x138840))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb2d5e2ba)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844f891) (leaf 0x14a864))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xe9dcc252)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23746d89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ba3344e88d)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdcdb224a)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xe618c29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae12423843) (leaf 0xda19416825)) (.fork (leaf 0x17a2b45582d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xced96242)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce39471863)) (.fork (leaf 0x19623445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227c4e899) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe6dc638a)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda1341680d)) (.fork (leaf 0x1722a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc758723e)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043c841) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12789e)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1101d9)) (.fork (leaf 0xea1cc32855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea39452865)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6d66234)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844e891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeddd4254)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x72064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c63867)) (.fork (leaf 0x12223c46889) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbdd742e6)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x2023e440879)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdbdb024a)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1181ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x121892)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1b235c6a8d3)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021c437869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11f80e)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43d85d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3945a8a5)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe05b9370)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba15426845)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd45a1246)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3a472865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb4d62234)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f470881)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12a824)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1171a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e80c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e434859) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3545a895)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744a81d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12681c)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13225c4a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb0d5a2b2)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4e821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe7dc838e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c4b857)) (.fork (leaf 0xea1cc31853) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2540e815)) (.fork (leaf 0x1722c454889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120810)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x14624c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1be2844f81f) (leaf 0x14685c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe35bf24e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ea1d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd7da8248)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11718d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb8d6a236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12b826)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1b435865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6704e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x11318f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbcd722e2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc39857) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf61cc35863)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17627c4d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12589a)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61cc31853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1121ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023846f8a1)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c6b8c7)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x128820)) (leaf 0x10d1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc4581300)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1f61ec3986b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f636c5d89b)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdfdb836e)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x123816)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xeadce252)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21b43282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x640a813024043084)) (.fork (leaf 0x10f1a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43b869) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2d44e895)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdd5b324a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1941a825)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4768b1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x122814)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1962ac45883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023f4768bd)) (.fork (leaf 0x1822844f89d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe75c738c)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61d439853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc7d8830e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x112a23)) (.fork (leaf 0x1be2844f88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe2dbe24e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ea1d439865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x124818)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb7d68236)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c460881)) (.fork (leaf 0x1822844e821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xee5d53a8)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x79072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de39c71867)) (.fork (leaf 0x16224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11d88a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc4087f)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdc5b124a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x103145) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xcdd94242)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623445883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148860))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c437831) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba1340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa25449815) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc658523e)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14585a))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe0dba372)) (leaf 0x1181c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439855) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45788f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e634c59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3b472865)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb5d64234)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023e478881)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xecdd2254)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13625c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e42c839) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1be35c4f897)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422744681d) (leaf 0x144858))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdedb624c)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x131832))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b44682d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644b889) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd1d9c244)) (leaf 0x1171bd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da394718c5)) (.fork (leaf 0x15a2744688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb1d5c2b6)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee35c69857)) (.fork (leaf 0xf61dc39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394668ad)) (.fork (leaf 0x10f195) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc9d8c240)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1141df)) (.fork (leaf 0x18628c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023e4748d9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe3dc024e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f636c698cb)) (.fork (leaf 0xea1942a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613425843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xd8daa248)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a844))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x7)) (.fork (leaf 0x16629451883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6a203c27f0515100633e8aad0ced0ea61c783a9141626641ea43e381fe040414843d58f3a24a447c43c788b20f1617c82f7051508c6504881f0462208a1bfc37f07871fb444343bf859a0b4c14843bb9ce23a0207bc0f719f90ee607b8cfa876703dc67c43b181ee33da1d7c0f719e90bce1798c14875b0bcc60943ab85e630421c3c2f3181d0e161798c0c85f70bec603438385f630121c0c2fb18050db617d8c0086d70bec5ff42fd85fa2fa21b4c2fd17cd0d9e17e8be486c70bf45f1436185fa2f821a8c00b17b10d3e1888b80869b0c445bf434b86222df21a4c31116f50cde1818b5e86130c245a7433186122d32185c30b16810c561858b3e85ff2cc418a82ff16450cbe18a8b1e865728043d4432993fa1852191ca010a090c864fe84f2849b27ec126414d93fe0532125c24b0f42282a18fc27b07f90c76214831b8c4219ea18cca070842098415f43138bc6179450d430d81ea2812183cd131a2a098e1318a0681ef33c40008cf2807b2814078803d01ed0c165ab8b59060314e450442fd97ba0ab45ef42fb97f618b45fe42f597d629545f642f398120ba460540e397922f1c5cd8a4c81bf2ec406f8bb28017002c5e18bb1176604c4005830f06222f0c0718b7117022e4c005831106062f0c0718bc517522eac5cd8b8f16fe0c645b74131970a292c5c340e397662ec45b38a4316d1002e18d80e306222e0c1878b75061a2d941848b5502620bd417d82fd06020bcc0058e7f1cfa2b92005c00b15e50bce1798b0086030c1458542fd86022c6217dc2fd16510bd617a8b3882630c1c5a340e386220c3c181830906162e5c5cc8b85170e2e045b88b7316ce2da45b08b4f1682038c17f82fb16422c8c58e8b1102622c3a071cb3116562cb4071831286370c441878303175a2ebc5cd831717262e045b9831996be2d5c51d8b58862f2e6c5c28a49170d0c5618a8b0d053e2c3a18ac2fb16210c4e2de8a0486232ddc1728b78861f0c0c1868b6286070c3c188830305fe0bec5998b35165a2c845918b1d162204bc587431186162d0a187c30916a10c36186830b060e2d12186c30916a50c2e59d800316790c265a482a516950c1e17a8303166d0bd617e82f5164d0bf618082fd162d0c06182830116110c1618283071cfa39ec571430780162bc2182c2f315fd0c0e17a82ff16490bd617e82f516290bf618082fd160d0c0618083031cf639e4570430380162bba180c2f315f90bfe17a82fb16250bd617e82f516090bf617e82ff1cf239dc56f42ff80162bb217ec2f315f50bee17a8b0305f60bf473a8e7315b50bf60058ae885f70bcc57b42f585ea0bec73b8e7515b90bee0058aea85eb2be4179c9ff15e9002e4fd8ae680130024547800a85e30024546800a85df0024545800a85db0024544800a85d70024541800a800f0024534800a800b0014515800685d30014514800685cb00145138006800700145128006800300045118002855b00045108002854b000450f8002853f000450e8002853728044fe8a16852327fc4fd8a14851b27f45008a12851727ec4ff8a108513002c4fc800884ef002c4fb800884eb002c4fa800884e7002c4f9800884e3002c4f8800884df002c4f7800884db002c4f5800884d7002c4f3800884d3002c4f2800884cf275c005426593aa002a12cc9d3001509264de800a848f256400542459192002a120c8c7001508fe462800a84771ef400342378f76001a118c7b9000d08be3db8006845b1ed400342298f66001a113c7b1000d08963c58002843f1e1c001421d8f0a000a10ac781001508463bf800a841f1df400541fb8ef6002a0fcc63f000d07de31e800683eb18ec00341e58c72001a0efc637000d077631a800683b318cc00341c98c02000a0e2c56d000d070e2b58006837f15a400341818ace001a0bfc565000d05f62b1800682ef158400341758abe001a0b7c55d000d058e2ad800682c3147c001415f8a3a000a0aec519000d056e28b800682b3145400341578a26001a0aac511000d054e287800682a3143400341498a16001a0a3c4d70005051626a8002827b134c001413389a2000a098c4cf000504be26680028257001c26580048253001c2648004824f001c2638004824b001c26280048247001c26180048243001c2608004823f000c25f8000823b000c25e80008237000c25d80008233000c25c8000822b000c25b8000820f000c25a800081cf12bc00440dd893a002206bc42f00110356216800881a70e1c00440d1870a0022067c3810011033613a8004816b09cc00240b384e20012054c26f0009029e1368004814b09ac00240a384d20012050c2650009027e1168000813b089c004409b82c6001204cc1610009020e0af800480ff0574002407d82b2001203dc153000901de0a8800480eb04ac000406b81520012034c0a70009019e052800480c7028c00240618142001202fc09f0009017604e800480b70264002405980d6000202bc069000101560338000809b018c002404780b60012020c059000900f602b8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2832301c2ad0c0508ae003822a85830b0450343fd87fa2832366c8fb14151b2e47e8a0a8d9323fc50546c785e22762164c2c9140d1b0e15f8a068d8325d450740098012277a31dc971141d173e47a8a0a8b9725dc50745c792e6283a079c0f3140903c60788a0488b7116c507458d8b962812258c2a50a410d9e2e78a048697171c502430b801212c2058c36701622f440718bc717922f4c2ed8bb3176e2e841858b850b022e1a098cb850b1a2e1a058c63b06962ecc5d8813106962ec431d80b106162e8c5c483490bce0c1419883150c1a0cbc58d8a31163904c65cd8ba102620c2a058cb8501622e1a354ccc5042e330a350c737156a1cea336c283050a0a2a2c9ca0f13561ad42c946658e9614dc2d7466391022b24443465f98921a24625439387260a2a329c681063518fe431886b143518363068b2e86970d2c5dd44f589ea391231ec4f51c8518ee1a58bbc860b0c145ad45e78bce2daa31cc039009a0aa231bc13f0136075231acd5f05aa3582319cc990e1e326a318cd9f10aa3682317c883043a14e230ec2a7014a0aa230dc287110518563b684ff0cf9184e34b81a7053616d600282908b2b335c3b88cd489b3329c64c8a67193513064328a1a88531db439a43518b161cd21a6c429140d0cde1578a2f05550c5e2178886862321444268a1a861f154c2e3430d8982283a181c62b0ce5013e0278a0685fb050c109818485f7140c162c2c5140d0bd6505838f08120eda179c29f09b10b863fc87f5051903ee502830d148203ea06fcd5f05c2358206dc885159a2202005c2f50c260bcc17d830917f20bf41a6833700160c0c187831117b22f1c5ed8b85062e036c5c38bc916b2165206dcb5f16e6037c5c38b8517922f1c5b38b6901b616d450240df97022dbc5bf8b951752037c5df4337866e2e3c1a880e317490d361a880e3069a2ea45e0800b17b5184e0b68c2285eb30d4619861305ea3092309c30917ea0e0c1d6836982da3082184c3690c260d2c5e08309069a2eaa309cbd706962eec5d88bb317aa2f245278bc686970c245d38ba5062e0c2e17f8b8a86130bfc19b8b9085ff0d2c309861506120c2c30682fe8c2b0c145ae46138bce2db2306c60d140a2cb42818b2a8c1b2cac0298b2c8c03338c0038ce48bff34840028d228bfb34bc1438d308bf737141bc8dc68bf3385420e8e1689eb13d472084771c7d13d627a8a0e8be339841788e62869f39a40048e6a869b0cdc5ca834f0bce0c3c5b84337869a17c418283368be3179c5b7416d982e30640b68a0c8bd7282444c45e98c561da4380420b9932082c64d45e796ce025c5b445e5978e2f242fa85ef053511e6315876908f1178626f85aa8b9b096c14182328b931e7441345bd8c4219e2298c5310dcd0f4e6fe83d31bfd16ee50588fb158a23f22dcc81d1411169e0d48a188b47023414845a19b3e36844368a088b3f069c0c14593941e25c456789788b0f016c02e81d08ae301ac03381d0863f2834210831e88ef11dc23dc47b1415117e22f8a0e8adb281c1df8291008a11ba051c33b01460d022b5ca0706ee15a602582be88f7261c23d8a0e82df28142e4816f0acf175414d4565835606b414545638806103c50c4561941a104c0b483f48abf059c09d8195031515760f5855b8276075a1e6ca0b08160e441db43cb87960f341484555874e0e941454545940e0de4164453f8fca1fac14d4287941a0a1c503453d9412208c562882482df28142e4816f0b8d14ee1df82a88a73207c504452991ee282a292c1ed0521148e2f885f31435147e4958927124a24a414d85eb0bda286a28ecdfd125a37fa28cc42b067a145e434886f053514564448aa71115144e3488a1a8a23074451b81d4881b103450643fb941a0fec53c83f480a7014c503450f8bee17e450d450d8a5616aa239c80f08e5129e3a884a68a171acc35885058f820a3227cc80d0f82220a245c751091513d671f8e4113162822279c67b152a19e2245c6450ae61db424542c38586281a278cc4f18c913be64c81f1193503e607c8a0489af191439f44d5941a0e6c21083f289a7209c504447f871e11fa211ca0d0736108c1f944978eea153435d84968913267c24443d787ae2862268c6090c050c76213831c87e70fcc50644cf82c605f42e544cd9c520bb471540f5940a28fc07a4097812e155450244cb9af6362a264cdcf05d63742262ce4b0989131e1cd8458894f129c2b9864508f9127624e8e54898b127472944c3924e249450d437986f2281a260c46314c6116225fc5cb152a173225ec17f053512ee2b885208973183c14d44b7835e117a25ac6ab0c0512464d98490896715fc4e48886895f19143b184ab8d0619ea250c6830d0e286a1e7cdfd079e37fa24fc85d1435127672782ef1ca1126e35f86bd051912662228970892f26ac248c62b0df5122e39c8abf0e7d12264d38a1a83cb06fc0f2829a890319cc558867488ff283c0d7847e88d31d44234442d885a282223fc47508c111f63b6873888f31ad44d586fa88e72034146446f940e0b1c53982c2858f0b1c503446d8d6a283a22ec45d141d11a644f857f0b5509f613e82790515101e140840688cf26244b944558c520a32225c6270ce5111646d88dd051911061cd849108b110c645688b3143510ae427842a885f225c4478a1a885b08c4411842b90a6) (ReplayFast.packedGroup 6 0x194439a48479306283c23b81af08bd20fe39a8ab30e7520f62098141107a05ac0c2483d8826050411e8825030920de27082f29067085c39d482d8c9e193414648278ca20fd2412c1690515208e28f880909ca1c4a410c4e305e5207e504852d1332206a40eca0b13321e7c37346498c92134240dca090f3e1f6a40cc5330ba616ba40bc8cf11a20a32408c7950dd9202e2a3870b0dff1c0c55786fe901324a4495829a8a831504290480780721c1a1c9c3f514b60ff21c8c391072506d6507849308b206dc0da828a87470e8c1d0828a832f06340cac195032e0a423fec213026a06120b8c03102e21b422c1c58309611fbe46a88d705191fae44d8a088fcb087c11289168fc336a46c987dd9afa360a3edca09112a14e23e9c6450e921cf23e6c64f0b221cd22cac20903990e06204827b07f10d26398877f194a1d9407b8cb7069217f43c28c91070235143bb878d194e16546b387ad099632ec6bb8d8506c60e1c6a38d571ad235e46c387a91b321ecc6d387b51b661ee41d885fb1bbe12746f483831bea0d3c70184c50bce1d5a3e4cd811b291f1e6c08d908f5b358c6ba4307860e35423bbcd3f1aa1165669f8d54870316541c045fd8b2a17f23b2cc9f19651d3664f8cb88e871834644473198ea3222394cc75191d0e161c28c6482db05b462043af985231021b6c16d18750cc66148c3a860f0c1c198836d075e341a183c3071a810cc639483310e9a332a394c7270e8632d2393c7250e623282392c60d0e52322a306c60d0e4e31da306c3850c1a319a1c2c36b070a31421b5c16d06d630f20b6c36102da30aa015c00f001a0a7c025827d0055184e1bc88ba8c171a3c0cf8612896b193446882ad0c4e182c25a45098eee142227dc77709f51a7e4a987ac8a0f254c2834619936e18622fcc9d1117917c64e8887289eb273c39244a9939e1a7a0a7c4a9029d0bfe17f8764862b0bfc5db83150bf22f3a1b0c2ff06c217c45dc44cd899a13d23aec4cd0eb917ee2fd875c8f7f37ec70447bd9bf238223ddcdfb1c0d1ee66fc8e068f6f37846f747b59bc237b23d9cdb707651ec66ce8dac8f57366c6d647a99b3a36aa3d0cd9b1b551e6e6bd8d8c8f1b356c6b6478b9aba35b23c4cd5b1add1e1e6ae8d6e8f0b0eac6a5474f8e9e353207bccbf01ed1e0e66080f68f03325c655477f992a32aa3becc9719591dee6368c808017002c62e47798016316a3b2cbb706c10bfe3b282ff17191d965c48ba2869f39641a743ad9cae0d3a1c1ce591cb90da672b8e5c816302c4622432f8162310a005c0b10016311a184c32f185902c63b28369075a0e0c058830917ed1d961978c308ebf0cbc617434f9cb60d3a24ece4d093913d671e84f48ebb38ec27a463d9c7218f23abce370c79133670984cc8bf7384426645e79c1e179a1dcce0d07710ece6e183b2876337041d844c99b7e13242fd8dc8899313246e943ab9a1e0eaa3a7cd1107550e1e68683868703342c1c045ff9a120e022fecd0506d90c1e1d785fd0bfe340c1838d168bff17fc69245fd8bfa34ca07bccd301ed0d8e66883628693333c1a44601999a0d222caccc906610ebe3a683af0c02331c2ca8cd88c031804673474d99621d0e64e8731990e1ca6639872798c61836626838598720dae0b68c2686c32f3418a416d8bf205b41c2836b17de2f2c1b0416d82da306a2fccbb50be32e245cf4305963a0c121ddcb1b06090d3e1dd834f0be2399a1a7c34f1cdd0eee1dd85f90be239922fcc34f1cd913362668e270bf23872266c4cd1c61179e2f38e250bf2386a2f3c4cd1c5d0ee61dc8e230bf238621dcc4cd1c590ece1d985fb1b990ece2648dd687630ec42fd8dca876313246ea43ab87560ec41838d1e876317fc69643ab8bfa34ea1c3c38707560c1c68e43ab8bfe34aa1c3c5fd1a710e061c08387060e346a1c3c5ff1a510e062fe8d3686db0db41c083071a310e062ff8d2686db17f469a40f781ee0db42ca8ce086db1804677436387720d8c2ca8cde86c71804676434987660d242ca8cdc86931804675433187620cc42ca8cda86631804674432f865e0eac0588bf307010cbe0b68c1e862b0c541c3836d06c62fc218ac16d18390c161a485e7060a0cc418a832f0c190e561ca88d314151c7e70f834d1c411c6e6de8dbb1136282228dc0030d2e0c4c27f851a8a272144426851308550f1e507848f078d149e5078493078d13066cf8da10b421302290c2a50a4e1482297c2a50a5e148238bca0910c217222dec6810b7901b6152807300d90d463b683508b9b00042e6408f854a02b4047806c8b3f27241a845238072167a268c2ad09a1147e49289270a46147a175c2eb10c6232a286c5770a1912ee15284ba888311045074715868a290419f47138b5a2a642d9470d91062a944454707830e29440c440f581ea03e2267c4cf140902ae17280aa88c31184507445988b2283a231c463141d1bbe00387828ddb00043c642ed85da256a373c8f914150bbe17789c08dcb00143df44ad85e212b22b7c2e50add1b864128a088dbb2084504414d8c5a0532119c0010465155e04b8a010aad1b6e4118a088db3000c28d46d785d6232a1dbc3b7141504b6156812c87130bac1c4464185d21902369c2a500d91b4614f802a877b0ef4505443385da10ca032c00300c90fd61fa8a0c87f30fe450643f787ee))) (q (ReplayFast.packedGroup 6 0x35a46bc8d870f521d7c3938427069a108461b898f1be2191461f89b3184a363c1988d9718aa369c6348db318f20ec4646899d19461edc65b86010bfe350c6a98d651aee360c6c98da31b6213244cf8deb1bea1efc2fd849d12c613143ab85e71c06381428e8df31bca379a230ca0f08b629fc23047618ec21d1c39d4a13831a28cc0c5473d8e6a2a8c39e4a1181660a42501c1cf00c60752500cc850c6627fe6468ca2927324e450448c187c62302292c1eb0a49013e027876d0ce9187e340861f0cf527f640088050519136665484d9190a32324fdca0704f60c624fcc809123d27de50382c514e20b0a25fc4bf140927d618a88c9053527ce3fb83d79132220a10dc21b08f90f4e6fe8dff07a60f5a4f8c1a1034a28624e0c0ad015e0a2a499c3d9052224cc4e049ef86ca286231cc61d0c720a424f6c99d1bd127ae04a833e93d305a44e744f989f2220c3e1849a93cf14cc14d49e5884e0e024f1c5910b1e0a32079c3010fb503c60788a4701e50cfe1a08a71067d27863b586fa93bf1fac44149d593aa282a4eec921155a246a4edc40b076d27663a585370b55273e20989ce93af0b0c163834d04c6245a2a2c545110d27563738aa90d9125f635a89ab12f9274e437880913a3000c1ac8290939f00ec0c2453b84f614ea4e2c10301f111e604b809508f12706001829a937f1e9c37649bd826a26ee10981ce937315fc44f8882936f0b7c50c446989d611a24d3c7690f99269646689a912f91f4e3b487d2934726ac31d497f9892312c0cf81a7052125a61bb80950675258639380b118b2315c4ac83ae8acf174c2b3407d830a01f40c341038206041450c4499941e26ac24c49319b661ee41d885fb133a12746f489631bea131470185e70ead11f62c5847c91570ba414d47ef8fde2042452c8a51156286a483ca0912621b72446c57f13921a821ddc88d0776241a446ca0b077637dc3df897f1119224e2b9873e8e3f1c7c4b0471b87761c6c4b48d6b1af2359444947b3877622323afc71b0f650ee61dd83b889931c6c26447278e3e1d7a2fec8a10bf917fe45085fe860b1c7c182872719710e1e45083868f0b22843c2432f8e3e0cba184c71f061105b6182871f02d902c638f80b0860f0c1438f88a1060d1d0e38f83050e851c9638f83050e490db6182871f06d92686182871f0e4e32ca1c2c71f060a0e121b5c71f060a0daa1b0c71f060a0d82071c71f060a038a1a4c96911420eec38d83488c1b1c7c182860d191d1dee005877a8bf70eec2fd44cd877613323aec3bb0eb9179e1dd85e68f6f25a43db47b592d21ed21d8c71b07610ece38d8db90765267e4b48ddc933b25a46ef499b8aee15ec146414b829604b212fc25f0675011e0c2804703152656502812509fe05ba4c7c6b10d661da431587e5051a20b40a28302931725dc1c48a188d8326ac4c186c0930f0d5405382909273226449c435b9932082464d435586aa0d6c50c4985941e1ad44d6863a896f283c24984b68bb72f242ed8bc693031db433e497f8a3a380a4bdc8990afa220a4bcc2a912ef0b3c1688a188103020429c49758f8622544414973941a104c0b383f892e301e40f681d6831f050401d8419031d25be50386351ad125b624e8757098a258a4b5c6fd156e1bea17fc76b0d660bfa3bcc3790d85002e38f8779001623ec61b400b865e002a4b4ca0d1bb20e546ed471f97d6050c5f643bb8e3e2832182c3bb007e0c124b1ce5f069d258618480b08b0b16142a684b092bb10841ff45898b121404410495b8a7e11ba4acc65f1849255e017840b12ab05040c2404390de16e2016c043005a1b424a9c379116a0d12117c22f123d252e2c28589051925260258941805e1b421a5c58d02a20d2a2ecc5d70bb2286a125ca09049624e629b853892632a64269492f940a174c2a3858c8977153425d4915928210362068a0a9227097411948a9915228220ecc0330da1021e0ec867480df021c037422f845e245a2efc5df0bba286a486c40b07e9026604c8290912735dc6c48d9711251b0646686c085b70b6c148490b8d020a6a483cdf70f7e2234480ce031c0a0f3c6f88df28f1f1e3c376431599321c6464d42ff8a9a1bea071c2ff01c60c5247fcd6511fb350c6a948fb9892066462548f99b3e0d7c6d045138a261b5c50d48f78c42247c0fb867a91770c0c31588ba91eb312434b8c4a91b331c463c48d78c3e19ec0fa870291ab187c38081f50cf5234e0ba829a919705040e7416382c61c0a464cc990e3a326a28bcd9f0a2e36820b1c17702c61b6a463c1410779231626981810a71230604480aa917b31243478c4a9177054c33d48938f621f843d98db30f6a0ec444948b98c060a32458cd8702bb365c6d3415582ba055433e406f80de1b4a450ccff10ee340244ec2a50515226e21083fc91271ee46ef888d1bd222466fa8e02911b17ec2f3849d0eae0da426283ac91171c2c14d46438c86191c14644dd98f232321c9c39314190bce26e82f2910307e40ee870089cf139c2ea85b090ff283420583fa90fb28142e985490b1921ee504879f133214e23adc5370eb616aa3a0c62b0aa626cc37d44838ea21d0223dc48308f514d6504853510351d263a484d690ef092c5044875882600ec1534873851a20b417947418c8a1d02436c34d07ed21761ca882690b7283c249830c9093) (q (ReplayFast.packedGroup 6 0xbaa450ccc5042e330a058c8a1016228ec61f40b18162315a51dcc491896297c61b4a399ae635c43fd8a088af715ec41b495f8b9e2b54294439f82b60a6a059ca0704aa0d1405982c68357257c1f9414b83560e7c0a54a3794c20732519c34d0842247a518c553069528be3b486510e6928b63e182f291370e6c44d4a2b82d6244a50eca0b0dce2b0c365447f88fe283a4b0c52b096101860308961143a02aa514cd871c06365c6fa8da7089e27b2513cc25075e314c62a88fb186e0cc21ebc2e107ad289610e83d71411288e4d88008944304ec0cf818a90af1324281cda31b4a18c46c787c6893f215c24f40538a06014c5024a1f8f3a241a4f2c7750605275e29985d30b61267664c8205193525e61bc89fa8f03283c23a84608efb1e043be8c99193632445338c848f6f16b40be85aa8f6b273439c4131940a2ec409880e28ac7158c4bc475f8ebe1eda1d9c3b30f6d18061d987b48bff18042ff432f865e315a450c0b118b11ede4ce87b6875726746f54387870e22841d58d4c935b0e1c6a44995870e351a1d8cdb50761262650485170d2a1a44260495f869a28324a4c46f13ad0afe503891f1236254413182be888f048c22343a3802a0e8a11dc7a3047513e655f84f89183008446047ef823a1fba499c37906ee1e44502489393ca2832323c76d1125162632385889263048c4ca418f8426063a489c0af12911b063608a0e87030e045064171850205c21eac3d514150e76141839c8fa30f6c4994477939a11dc4af845e849b21dc12643af8e4e0eba3c8c8990aea221a3acc4c30a3e1d642d7474f9312172a39bc9ad0b951c7e06a8a188d5305040e644838afe1da435a84828a5f10241fa439d873a244a227cdb30761111e2238a0a8837106c25643a38746244a223c8090c221b9a21ec9290f4a246a1e1c22f053503e602580f88733056c0a8867c86930e5c1cc828a841f22641e140d78ebe1ed2031c10b00c6113410e843d1b5e113c71a8437088e27344988c25026a29440a08a070bd6220c44382871442288c61b8a27141a1294251816b18e2317c38f8c6b18fa30940198413030e282c503828702d6104c1fc84210a3a37c41a680d70c6a382c1ad8c5f18e21dec3c086a9195e03dc1bc8d4f1bc6258450e8061170e23e4085821d1ae628246be83491a7a09243e887d50f9e1f042978737060201e429e85390b5616c45cd823f132626341078361066231546348c791926136465d8363070e1d3c3c684cb0f2222dc51485d88f232ecc5128ca3196e18042ff8d491aae35a46bc8d870f521d7c3da8791116628a4218452f8c6a382c1ad8c710ef61e043548caf01ee0a7c1bc8b8711f235cc64287690dda324439a852f194e20b46c78cbb06c60e1c3a7878d09961e843af87b50f22361c6bc8d691aae35242ff8601196e328c6468c7918d2315419880e3176614ac2c243499afa281c31a835b18be31c43bd87810d5203dc1bc8d4f1bc6282c4b08a1d00c223e4085821d1ae6391c3c2878d09960d246be821d1ae6353c503863506b631c43bd87810d5203dc3c2878d09960de46f18a0b11f2042c18080790a7a2e6c1b0833118aa31a463c8c9309b232ec1b183871a8e355c6b48d791b0e1ea43af87b510621e421a4c1d30e6e081c0ff8c85131628646488365194e2e6c65d836106c60cc41c38c551a8e31a46ab8c791ad232346bc8349143e2ecc1c24a2989861a641764a2780c604d41e24a25821631c46468729190a0e1451287368a5f1da439a882d0aa214bc39b8490944b01e45cd4a23939a08742f58883050e281c2238a0d084e25ca510c309170e30fc1d78c3701c60d845d88b9b078a012c057816512811c7e612871f0612315c62c88fb186e30fa3c8c51d0f210dae1b5838509e223ec61b4a1f9b3e0de445a8d8f0f4235f43af8d870f6a14743c84a1d80b601740e9499f9b4613264cf8db1099124c64e686451261285e3a8857093b7205c2dd49638dda1cd24b0c06700d6074a034c9ef13150186030806903a524c63a88a16921716bc54885b090e31a1448547919b3e391c6c7833d1b2e09846d38df112611cde01080190a4a023405546ed8d661ac414646558042007c00c85251181042e5e48bc70216176c502462f93261b1a2c3c2170ae31ce455e87368477205c3c886ec80c715fc4e68063043a221c44c8a08843b1fec5044063889a10dc21e844f088e273403187fb1411018e31785eb00f20c0403181d5042e16ac5c38b9b00c22f1c1b085870ae20de42d7824102ae08745068831047518be2268437087a391c2278e35088e27346b98b87039e084c5cd81d100d22f1c1b081ed190a085c6628caf0ae2367c1ad8c7118be36bc5048d7d1132220c5038d4f050e18bc0e782170d661a82317c6a1157a1ac439c8147051a1f044b045f1941a104c4b142498fae34f211dc53d0dc2282c43b89da843b285c10e86a1143a1ac450a421d8caa220c09e803f064213dc27d85f10f960cf4503826104c633146578d4f11060a1c6be8d731b3e0d6c1728c711c8e317c6d78e350f8a089410e862f0dc20924438823b0d42258464286f50dee246a50ec6b30d41285e39c8abd0e6d28564dc85058f8614124b0ce0b141a104c4b089638ca20fe24b0c96118d631f46488ca719760d8c3bd877f01ee0e1c3a786350f1a132c69e8d471aae) (ReplayFast.packedGroup 6 0x28145d885db0e852c8e6cb87b10fc2035c22787b913da25b66fa8e030bce25b257ec11314312bae0d9844905162ae612d8232945b121c235845e932f017c1df48ff84c60b1a47bc8ff15f522465058475028210641a483b6878723dc1e147b38f7227b444887b287b30f641ed829082e314cc29e81c30c7e07ec2d74049809202bc0b8458195fa0a2a018c031005502fe2c0858b01ea02fc50244ad80fa0f8a07dc05301f502fe1f180bf00f9086610c836f0959264627e8a2c8f5b265c4c88a1a8f271db42148ab90e710c1e18386350f591c2e5758a0a82c71c2c0b147778eee1eb23b7c793137d089e116822709a51a9635286a7051903c60788a048e1f32643878c9a80131dbc0044b2189ca1754389478f8f461e3a58ec6250c052c1e3598b1c92932c1c4a440d1807e0342589cc3716252c7e0a185ba82af055c2d748ff9a9e281c69e863511fd2c762a8896085330a643834b1b842e1cfa589c36d16252c6621585330a79057e0af828c95e714dc5794b1791f20a4458acd9f06b236824d2c1b102591fc63f889a491a723542f4822f11a61bea589c4f112b20daa4e8cd9f1b4223e44e88516897714ac25d4ab594161e7455a4b118e6225fc2784a1f943e279a021c53300852c3e34786970535052e09a814a961b085c3a88ae6961732641028c9a953f159c49884ff153e0d9a584cc99194504b609a812c960f0b941df4a9382822a4a043c1f5010d2bb6389803f04122bb42d74b05921616c42768184960708b448e4b018f2e24e257fc8bb05351b4601986d105760aaa57ec3c50b991d5e05d88748e3f1d5c26240d1854e0aac068871e955b22643f68aac958f10944bb4aad8aea22d44444a9d8fda22d43c84a9388f6260c1db4a39958e2ab21ddca9307750dae5638a9d06d503de51c8a9301ed1c6e51c8a930e351ece54987b28f5b28e43d64305953a2b1c182479b94721e6a265ca39099505b654e816c860f2a7456383068e872a7456387428e4b2a74563872486db2a741b649a1953a2b1c4d04385953a2b1c1c240e3953a038a278cac709e118365638a9d0c191dee563877a80172b1c0058c6d19051276549849c898b2a4c2624afb947235da57ccac718d52bde5638c68915328e46bc42af95ea22a41574af5914e13b42d54af3914e21ea578c14108ea0f02577c5370e9629940ab85aa94cb1d2c3328aef0e25118e507846314ca116a558c2bb01e922a64548ab0911718844958a828e131c244454aef807e2bb645482a6826f04dc0964aeb828211d41db496d95261d744b64ae989de3212573c13b1426020c0ea4ae5941e0c340d883c495c721dc19b4ae1994a2b7e638873095bb080450c474d8e9a0d8a56dc379116a0cf256ac41903090336066809b05212b4e1ba830a959f1e7c547474f941e1fdc3a74a939c8e26d472445b399261362104c5af152616ca102c209040a0a42564ca090fda226436d4ac798be1adc6304ac5941a104c1c94ac3872a209a560cd5f05aa3582514cda314512afe02989f6957b00e429d4abb93da37d255bc42f09a52ad650589290d9120960b5882495671d942fe4ab1807e16aa522ca0b1252275211bc343148a0d12114c229046e2772556ca9d12fe042c1b54aab88ea0752552c38f08ea231a4b8c21312e12a8e20a83f69543281c1bb805115412a362bf8a8c9543281c213827b0d850d861b08a9d970a16045c34a5598f6323452a470d912a0b843864a99932a355a54bca09114e14dc2dc48c79416102c46346ad81260cea355c6ab0d5a0a32548c38f0f0107fe1df81ff12ed1b7650485b9159a1b721b0c36101c6176c5d94a8f941222542694a8d8ea21ce22c4c7c30b112a2e2a9884a9513104c1fb4a83923a2b1c48f4a818286050429447418eea1d023dfc35910d21efa53ec0350082060a41bc57d106d29ee3a586a094ef0d8c6518cb68e231c443204a298992379a450c6910ddd17fe0a1818486c722842ff40f791421df464980f7194e1e1465d878d06c6132c4ca87a11aae035c6b487b91af228a43d945fd914217f253ac8a106c51e0e45087829157228407b430791420c1a3dfc8ab0521094e1298232877737c41d58df507761efc6f387b31bca14747014a73878a11724a9c37912a6017c5084a71941a0e6c1fc450b8f86142a537ca0d071629b620583f880bf0d1402f833a94d735644b74467941e1fdc2334a69941e2724401863a80db06cc17c809100d9299e3188d8e91b3329c26c863311b10e561ca8a0c94c314042bd4a5f8c421a2c33d45cf8b9e2b545294a5b91ae2a8446a4a578ed21bb414686250e0529562778ca2902728342098826895b11c425645cf902a204c2e74a53902a204c2944917922e2b5448c47498d461da43e98aa70e910b6e45a8a4e81bf357c6b080df05b526964c189a48d7b283444d8a5909a913e627c86bd13c519f633e867b00a60d343614a4f92960a343e188888ea71d143a98a1a8fd71fac44a887493cf279c5044a4d8d061a1c2184a4b800a0a6a06cc07901b102fe05f80c3054d29260f581d4948f07540e88217060216aa4f3c9e70859290e35a8a2e8cab01e432a4a418a02279250fca09109e287a4bec9c912f928d60f781e914310b1650382c9146a0b1229fcd5f0a7e358251fc6810c8127be1b789ee947b18a430149d793ae2a4440c45ed8bda)))) (q (q (ReplayFast.packedGroup 6 0x114032417195e62c8a05fcc25061202c40058c7118fa1df45068caf1a7a127457c851d1be238d47058daf09460d341ef83ed07d6039c4e68a071a9e18d420f8427164a1e345cc8d8f126605c41098875066e00ec4e7836505760b3414b82b51afa01f40a08add0522132c4038de30f42035c3dc85fb07060d3c38f85e71c0637d44f6844f1b4e365c5528d691aae26545b08ca71922321405f849300c60d120b8ca07139a28341ef83eb07da0d341f28af9084e2e644998d8f184a0c2461b8c3f0c561da4058800b18e231f43be8caf1a7a12746a786350f1a38d47058daf0946039c5cd88990afe0d8444188870662298463c8c9309b22d844ca8d571ad21e6c0b8864f0ec22cac6a18d5315f6087c35b843f089a06c4575883300660aac383807d056a0d1210fc51d1be22bcc6cb87b10fc2113c3af87b90bf60e0c1a7871f0bce380c6fa89ed0756378c264847515e224b43ee86b30dda205c10f47dd90662b9c4038da31b261f720b8c62b0ed21cf439c8303117619ec359898f0eaa05144d88b5b102e05c410f47618c9e31c46128309186e30fc5cd83610662298463c857f0c561d844c786f70dd227fa3b0c7610d421d545ce8777176612ec45b88af105a205c261821e973b31c463c872916d127fe6428c9b13fd087e10f891c973318ac4e689b3122e1e9c5834b9792260a2a583c9b30ed222642bb857f105a220c4c7873c95f328342108a06953736646d34a8f9892068c62543b99c020ee22fecc710e4a2acc57485fc81e322545478a9b0dc1022604480f085cf08840cd822a85c728d417382e283ff07fc0fe897695ef049c09089e68aef15dc5834add9932326c1058adc9157309455985fd11921ab63568c488f0731245878c4a8c231844320423b8232047411d43878f060e1a454c8ab070d1e163c18784893b22ac3c24383893a0e0a1b4c49d06d11e6e454879a95e722a46c44aa59152361a197c32f15f102c60588af894eb32f453a4a6198aa2bda4a9c8b512a528b65168a0e8b9f173c5054a558c9e298244dc89b1419111e09384469183007c46047ef82321fba3e2c2870f8914b63fc852c806302bc01848a395e6282241bc7c3106d19265528a0a8bdb228c2f6406d815a01b2314c6b111a218a4324432380a60c8a194c14306510cae131832a819b01ac0664a0194aa28021ddcd831b32369c3e483ba8aa31acc2a887690921297e3b18a5e972b06cc03981ce85e713f4179408f80e6023a5c8c213119527862a989e08fcf1f9c36b49a188ea116a128c251046502163d48d99172101c604280708bfb26842fe4b838eaa1d1c26143d987b237f24d7c6ed09210a664d9876917050a5e14b8298801326bc00442af855e0aaa5c9cca30e9920a621588090a6620a2171c2e30a492e162158809170a0a6a54fc143039d0d8e5028125153d0c1618283628227044c5e348cb88ea232a5c8c0d71b4e113c3d9cdf11416378c28e87b2971f214c3704b8d89e21ca25c5c35307112e262808672970f20d429e4839908a210c48b454f8a9e12fa41ac8351072245a5c2c7a50dcb1e743724b838c5625aa458c8a91162113a02fc26300bd289e5138af6970315cc3b58b5c96ff1da439e4a118c66328a1a2ca1106892b061df82b0932f09844cb463d9792043c5e344c5940e363c560871a877313341dc849d0c7a0e0c262834e96fb0ddc5a44b7b93321e5c49c4b7993e20a425bbcab903692dd65e3811115f92dce4b0828c96e3098c34f832a82b7056c0a88674965b356459647658eca17f25b7c999141517e62fc861296ab2e6c6128a051762176c1b54a39875637d23b2cb450ec91dde5cd8c2516aa13c40028a388b5734f45038d4f0c6a1dda099c1330b55055e0ab85aa96db121c22e47d1926a1f425b5cd5315f52da650084ef19452d9e2288439039d2d966cf8da106ae0d7450c4ad580762b52098c13106c2244c5cd4b6385d20a425b0ccbb14e9201e5a58807162d2d7e6fe892d1bfd2d76351874b0e751efe1af87be955705045554b5b8ed21bb439e425f891e0a2c1e2825e9423017c0268a1096b3314c57b4b5791ea27d25aacb9b184a13c41b588bd0bc90e8e13e83a296930be45a44b5381160d7c19e46ad8c16312a2c2c2f90d59106620c8af08a5b14b42c243a3878a0e8c1454afb9aca2bea5a8c255016a0b1a2a1c079077d14862a1852093bf0c4c40442a793be0a9a171c2e314692d3e0d881b30515017602e806b067d2d360d8844d15d5294e09d818c8d4f282c3cf889510f626643718a53151d161635385849697367c6d08b1706ba0d5c4f84b4981220cea528c6b309750f661ec8dfe8777113c6d183ba83a3074452881d2968f13c463d43bb89920eea5a2c4f10e6105c6492817110112d0e5008ca309e20d6c4bf4b419b3e368447c87be967f35146a947bf90de1efa59ec53310de14f259dcd6515f6360a151c4190546061259cc4ff0ce92cde45d83c2966b202448e4b33940e095416682c696632c2c597c00513e91e2e6c78c9111b232ec53a8995191a328c3c58d57196e35a41b188a91a861e6c596cd530e35280663d8a0092db27b471a896c95c30d8c63d8cb7140332145008c8d15c1168e1a2834104aa168a595ccb706c51b4e2788c7b191901c603886d29653014c4f28a04964f096c19d4b2580720b4c15547439736) (q (ReplayFast.packedGroup 6 0x110c03742b9940a0ae45cb4321896a0de420983f50ac2209c0b583c50b021a8c55c82a50572162c3c9876d139206d440589e5117616fc28088d7102e0a343c7829a857328140568b490122121c4e24299853226cc3158841122d09062c8858f13c6205c3cb89be82c328340b0827b140d05860688a0d02c2281c209833700760fa4109807d074e1d5c36883bf0aaa06cc1e2806e82c300c450680c50afe034401d8413054e27241fa856102d6281c43a80c90eae104c19b82130432109459282cd0b020f140d98a2d00de07fc2ad829081a328340b083e90afe22641b489d9007e104c383834d072a2a143a583e714ca2bbc3518a070c56106c1dd84b50a6e0abc06280310a2a220c12089c713861d6451989b516f6034414f828d064229442fc84f681a30ae415a842507ce0e9c2098555078a06cc22f8a2d068a11c40cd80d0883713ec54143bb930625f21b4c8990afe03141b489c911050da650681610a3a0eec5068161150a03141b443bb940e30945cd8361075e109c61b833114c2363c71a8a070c6a353c1c78de3150a37c47058d3d00620eec2778d7d195e36bc07b43bb8062363c63883e7150a382c49643ad9176234a1b4c899069a18ac41c851482c328340b0827b140d05862bf8a0d082600c441381610e961f920b0c031141a104c1fa816b0ac2281c0b080150b01058e18689b50c56245a0b0c031141a32bc5628c37140e104c59281610a3a0fd40b58561018a382c14581b3140e18d46a78c25061202c45cd8361075e0cc45308c7f18e231e46498df11a7a002c3be849d113215fc6d78883139238d46be83691a7a309418480b117360d841d7833114c231fc6388c79192613645b089951a9e355c50386351ad22a9471a8daf00161df424e878d0f3618c455687a9140a2ecc3bb8b9d1656350c6a9889d15f632146c187311b32043c6d385ab02c50da66c785270f0232146f188ab0f16267458b4163889e0ecc1dd4161941a1084503413d88f6260c22d410d86d20eb2062c163141a05841f4841b13320a1c2098537113204f401d8875066e1d5c06280cb127208c40c3807d0f2e281c1f4828708260d3421386d1021a0efc2aa876d05ca12d41528b0f051a20b40a2867689f726644958809105223b40df853082c728340b0862b0ed2106c35183e913320a1c209834d0a6e1d2c2bf8899027a00ec43a8757127208c40b1879701961cfc0c3882d03262c3c15286750aaa014c4a0413d913215fc20d8a0d050e104c4ec8aef007e04f419084fb0f961f145bd4161883605844cc809c92671abc3a5888c913b281c1e28b768fcb1a8c3b4873e82c305840188a0d050e104c1fa816b0ac206bc2934161806228341438ac50ed2106c3518413104e0fd40b58561069a201c1e2830d096a18ac18189b50fca25ac3808145051a1b3c0b0873e90fb1e9448b441b90fa0e5420d898312f9215e4bf8b58883700c45068287140e382c63888570a3a21f444e8d8f084e24b46be84ef184a0c2461b8c3f07d222c41988a610c6a353c71a838f1bc637c469e8caf1b5e03de6128309016231c463e8c79192613645b089951aae002c3be87850f1a132c38d80f71aa623e458a8d4312fe106a496ca070c6a353c69e8c25061202c40058c7d0efa109c61b8c3f07d222c41988a6118f2324c26c87850f1a38d41c78de31be23214646835714ea26546ab8d690f3632bc5958d431aa636bc38d48b181c60d840988bb1173601b42aa48ab990a378c5308c7911b232343c283570f1a29d426589950f42355c06b8d6911621eca44eca0d140e0d3442b887d084e0e5431589b30fca22744168576913b18ac4d9843d131e1da444588bb0536152c382817f11322e1a43ec87d119a260c4be487d806228341438ac508260fd40b58561104e215c1a683c5061a216c4da898f0ed20c0c31588bb028a245c4698263102e08cc44e4857941a10845034807891e2b941e347f1940a222c45a8a8306c621f440447ef8d161a3450d410f95660c541ad88ab17922f1c2f2810f000a2c2a3eec0e31766191e3a586468ec3038c19845199aae13e66b48aa488372cac2788b9c86af2da45a18ca309e200145ab42a388e20dbc20d411386be0d5c5bc410d85722ac2073c7f109f21f043d387ee819b244c0368580817f1f2442b4031941a0f941ef870b0062260c04ec8cd12f900c650683e507be1c2c4e680310d4615fc53d4031813a283405f889507ca0f7c1f683eb139a1da401880cd140d00c644187c10a161cd441682a5140e00ec3fe85810062281425d40dd80ba182a066c58b140a01b410989130b0204d44e7409d817e2be45068e0b07ca0d341ef83ed07d6039c503841f084e32bc4e689b90afe198c3e187c116b61d845958c25061202c46388c7d17360d841d78c370662298463c8c9309b22d844d6800b0efa0e1c6a78d570f0e25bc3cd850b105a12ec5d98777140a14844b0852b0ed220cc5838d8f0c560de450388950a3a37c471a8daf09461f5c31a85b102b6202404e80970c561e7c44a81af09261bc437c8917123e1f6c370826308f6238c5a98519067a2b9c320835706ba1efc1df868f021a286204ecc850e6202746388ab306b62b7408988aa813b35146a98afb02e2378c0a08af10546011c509818500662d3455580dd019a027414bcafd131504360868039043f) (ReplayFast.packedGroup 6 0x6d411d88110f06098c2788585173a155453a838704120c046a78a071bc611ec40a8da103a207ac0f680df0f1a132c3d080d70f66113c6d38d97154a35a46ab89ad195e2caa104cacf0412281c0d78493012a25a4025833d08760b1c1ac81d105a61492104ca051762176c392874d135a355c3c3896f09962a946cb87b101ae1ecc22787e1053232bc2fe41b58a6618ac41c89c70afe22541248acf048208fc15a8a550bf2185a0b0c7db0dc22634423823f078a0a7c0b0823b068a0da4397820915ea056c3838b0f0cea16dc309836f0645058611f862b0dda058437681c30a4216c4576882d051a13b410b832082c30aec52884b10c261be445f8917045e2dc207bc62b10721da4062881b0a5606d4467881702c203da0dac8950f3e0314462862b036a089c494891c875b05ac0b4852686df142446143698c5622ec33d87ef05350d160e185b115da13b43a3872f0e0e18fc34c867a864317fc30140f794aa281206acd4f141a03541c78c25061202c461b8c3f17360d841988a6118fe31c463c8c9309b2002c3be8c85191a0d5c53a8387069a030c44a857f00be14544dc80dd01ee14744e48e351b5e382c0188caf165626b46ab878712de1e6c1568aa51af90ad6295862b0ed220b412088bb0cf604544048a1d03be0ca2153cc8518e230dc6128b9b06c20cc415342ad9bc6363c6cb87b101ae1ecc1b4844f062a26744e88da6849311ec3158769060214cc295882d11760f0c4da8477078a0a7c376828d16362a7c30140d5941a0d34061889500be26e406e876913921e7c0188249141a030c44a805f0a2a26e406e80310ed20d3444a857f01ee27244e3879f140e29e40a588c502c2000411d88cf036a06cc0d8828b02d60352124ca0514a22954503814b102e29e440d88c5048208ec0da81b3036216040b5841307f509063768320836b18ac3c08413104e22ec33d88090536077c50e4161940e1da4567881b047e14ac41683031176171430988bf0a0e1a7c191829f08260fec0b483c502c608b4195414b940e03140d981b10b0205ac20983fa821f233c3b740f78aa21da44d9862b122e1e943d38841105a124437e88bb0cf61bb439681f509c21edc14d40dd941a108450340d182d2052a042cc25061202c461b8c3f06c20cc45308c7f18e231e464984d914ea2cac08789ad1a8a2cb202fc0c3114628340618a0708421e7c1a6803101a228340618a070842382c3cf834d006203740b0838f1bc60f741f48395184a0c2461b8c3f17360d841988a61140e108428e8df11a9e36bc2bf8895069a260c71a805f036a35f40428d8f048213bc65780f7049216c2120ca07072a0e3c4c18e351afa02146c78de3184a0c240588c37187e2e6c1b0833114c231fc6388c791926136428e8df11a9e1f043e1857f00161df4642850b191a0d5c53a8387056a0aec5288bb30eee1cc46578b2b021e26b46a28d5714d6354c3c3879b0c6a1c6a0dac05f112a1e7c37041618fb60e541a240dd8f3e05843ed8a070f821f0c143852b105a205c14682ad0c4e03540b583c51572090404e81b481a303441ca838f06de0f741f48395140a1db45038421112a0d344c68993075a11ec1ca8a050eda1f043e1857f060214cc295882d051a189c22587f10cf613fc1e189b5072a281c2858b1b147a050c0e781cd0316114c06e43ad875a14f452887c10f860a34416857f112a142c1248b1b147a050c582436f87761f6a068c79f06de281c20d816b02d2034220dc28708260fd21b7c36f0fb50eee502876d0f821f0c44a85330a5620b41468627089613fc404891d143a181414d8226875b22542bf84e70eda1f043e1850b0c562944416828d1636234c33d8a3d1362050c582818b0d3217621b7c7c30a56205c1a243699bc637c46a784c50f66354c2278d451b4e2acc47c8b1516210d1629987c10f86225428583218c561da4295882d051a28f445d860510120a6c113891c8493070c50384210f821f0c2bf834d0a161da4315815b057620244b086f9146503de124863501ed0aee3158769105a0a3451e88bb11d20ae63028b0305350ad60e281770a42295a042cde3184a0c240588c37187e2e6c1b0833114c231fc6388c79192613646a7857f00161df444a863110a6213c44587830536179429f84f109ce2e745d98caf14ea22a459585fd0f1a26b46a28299099629ac5798d8301090a9e3bb8731021d0a666a78a071a8a354c31a8afa80bf0e5450387c10f8615fc18085330a5620b4146805f0f821f0c295828d0c4e20b454188e90a16180a02fc3770c4e11ec1ca850b0ed228f445d867b1636050c47483c30316073c48e89b50c16114c02f42418a160eec3b4830d117626d44694161940e0a1c0b0816b02d203420b0c41307e9035620983f48197154440b80ca81a303140d9858081971f042a8850b0ed218ac4d9882d0759031623d898308c1030e50680c304f6281a061ca0d01a203143f5851506f2104c19b80d510ea0dbc0b0834d0062281c2138425056a0aec0658a0d01a205845038421096a104c19b82cd057603143f5851506f221d401d834d006222d45028241054e272414c82b9074a0e9c1f489c101ea030c25642b988260fd42b0816b1139032e19083a5074e0fa415c80cb0da21d5a065c515074e0f142aa8413164a0cdc43a803b01961d5c03e83bf12a6))) (q (ReplayFast.packedGroup 6 0xae45b08a071a9e28845028bb3070e0ddc071833106ae2cac4d68d570f0e25bc3cd80cd140e050423a8af1008e280c5a88290819b378c0b88299140a033409a89e885330a9c14c42ad875225446128309186e30fc04286a3190a02c46388c7d19220a8c005877d06521ad43fd86b10fda0b8415c8d4f1766038c198835714ea0e1c6578b2b135a355c3c3896f0f3625bc5068a070762282c28e8e351c1632146be8aa51b5e0ab2137c79f0fbd08461c7887e810b283419487f90fea20b43b48085139a1cf2042ca0704f618d46a78e0b075225443b483290ff21fd441683030fee38d450787ed1b1e2b343fd8df1184a0c2461b8c3f190a02c400583b11416378c28e8caf1b5e08441f483a5074e22c41988a6118fe32443be82a316c20e1c3c680851a9e281c31a8c85184a0c240588a6118fe3244151800b0efa2d841c3878d1416147471a84b518e20d5c59589ad1aae25bc3cd82ad1afa2a92042c9e305c20ae40978a05176635f4120877709962e6c4ec8a0115be0212108ca070762282c212827b082625443b4830300a618ac33d88bb141e17341fd830d02c620944da848704c606cc2f483ad0df623542308211102e05d4238859105721cfc50285570d9e0ddc2ac82c709ea12a456381ff03461c8c137869c87bb084c4e743b1941e0e3c43f87810b9a06cc41243ad8c5622ec117c6fb0e0205d411743a9940e108450643838c9e0b821b7c8c906c70d6c35642a391b20a8c47a8b5886af31c46428a6109ba0d5a151cca7165e0a8a1a7c34f13cd0d7e5038d4f0c6a2daa1acc42b0d2a0c421a7c799120d0d161098954865328340b08a0f0d6a1b04505840b13920ca2117c91f045e220414d4329941e1ad43608a0b1356164c2e5839515250c4e6a98b3a857b28145d982a68547329c46c835b10ad092630c8328847f27d40018b0a84130e0c1a741778e9615fc3f24161805a282c1c7840b0e15048e71a846308ea1eca089cb75179103de319874c81e320941fa40e7905a1cbc28640cb828a051c4f240c382460d8a02fc3590225013e6d183b0805b28340168427140d00c63b68b88805b281c0188a0d0186017c065804f0059024e4848674809f29e44cc88950f3e03c440f887b0a6a1b8c36f86d5009e0e541d283a7071e0fa41d484470d4e2074120829b126e24ec4938a05096a162c3b68505110614544e388af09860c4c450404f835e013c52c8169104e0eb410489c908fa2812027c3fb10fe10542e7402d940e02740188a0d0186017c06580e714f2109424981af042608fc44a879f069a11fc016847b08e211ac0798acf118a15740278395074a0e9c1f483dd0876090407b837906be02340498555005e0bf40b08a1c81ef28143b68395112a14543e187c10c5603da027c1af075a104c1fd402d80622834065849308fe06bc061805f14f2109420f8213112a1e7c1a68461096e0e541d283a707d20f741e28241005e281417e807d0e0e0a8c0e9830100f203cc370898d132605dc45788b705761a4c01680b7158100b6502876d0b1600b44a0829100a60af4027800506b2188456d809706ce178c1b74177940a162c44a85150cc6271c124817706890f9e4d68d5686bf0cfc051835f0522044c1ddc0350e0d0dbe2ee829a868b070c25f43219b4a0ec2073ca0d0062030c02f80cb140e29e4212841f035e08fc44a879f069a039c50288b50b161db4190853d09a60c0423d80c503a20f741514321906a20ec310834b0855092601d870705fa0922073c0cb035e08fc02f80c3141a0d340188a0714f2039c19083e907590c8603689130aaa033406289a5159e18b441a42e3844208aa151c21300760a8c17182b106ca28d2073c8951392039a11fca0d0842281a0dac5550b0103de1a280f7005e0a942aa414b83ea0a6a065ca0d036a382c02f80c30062052c1ee83e907ce0d341d283a7140e08fc1c78395013a38d43b48daf0c5630dc44a879f184a35f406588b106620904502836f184a0c2461b8c3f14c232140588c7f19222364005877d1a9e0e3c28e899918e231e4646835714ea0e1c6578b2b135a355c3c3896f06410dbe462803b068903de37680f6868b084c17e8187143a0f545878b3910110c862658aa505590aee2618a1b126e1b3215cc7690c9e140418140f78ed218ac416828d056a22ec07b42b5905a22e2124c7cf0faa1f5c2dd89250a362022120c913047508fe2c58a05122608ee036828a829728345038a79013a1da402f80c3112a1e7c018814b0426082409a89e8829728140a588c5082629e4315834d104e0fec18188bb02d605a428088090b020f14152830d102e26d4519410f938e22dc51140cb8ed218ac44a80cb1366043c28a89170c9e0bcc42087a5105619ec37e853d03ea12f2104c06d0b0205ac066410f8ed218ac44a80cb136614540878917108226ba0daca0d0842281a0b0c80913a6000c2d140f79012189c15c40df840a073206ec809102e247a06ac533171d02764c1809c81971f0c065405f8186228c5068a0714f2030c02f89b9139203540d7849301ba270c4e388950a2a36bc2bf8e0b0f3e0d3401887690c5620e407b8395074e0fa41ee8161074e0e5431588391b1e353c4e481af1afa124c23f8de309de309418480b1186e30fc5cd83610662298463f8c7118f2324c26c8e3506f2002c3be83010a66) (q (ReplayFast.packedGroup 6 0x1bf2243ca0d0812121a408c47b08ea28243fb847e8c97041c282864a8fd313fc34284008f271fa434a87929017152c429884a87e7283433683f2900f06bc288458d940a154c45a876b0b161632401c16707b91fc620987f08fe727f422847f184f62572301c4450c050f2e50183ca826f0a2c1c881368c3b104c01d861c8c97192c41047b7914e13ac49f826e8d9f0a6c47086408d8f26d42478916873f1c4c3db839e8c1b229c4c9893b0eaa1b1a099c877026510764d08a0e865f0cbc62480b10612309452e8c4a869f10744a243058d9e282215dc2bb1415048e0918a0e81ef03dc18242b5822a0ad215bca09114e0d3a044c2b701110e161c2860c8f971d2c58645358a6a283a25ec4bd141d1f164038a0e8c5f1d2c31746178ea2185a228c8cf08a114fe29f8a0688ef11dc503440384f6100a27dc4fb141d106e20d8a0e898b131450243838c9a0e0a276c4ed14191dce2098a0c821f1dcc08740d581aa2822004c94f00111c760948af68dc72b3c504448d8dc62832033c2f700cd116e2468a08835b1c7422d408f835a023a3d8c285145515de3f9857689b3136451347af803a00644bf47a18046007c4bf43bd80761ff204cc3bd0132062a3ccc80905361e944ee4795941a0fcc52c83fc8f27253417646c18e4e28343608c3f186e109c276478f8d6e26d44b384588f17253418846138c26283a3c0ca07132e0984164476f931a264c50d434b86960a6a23fc47f141d1d661438ac4839308d4129415f8392057a04cc0470131142628487ae8cc70de43314519941e2724401851915ae26123abc9cd07f91d3e13d8a068e9b005c00883c509260cea206c94308191cde506841507e91c8e3b886b50e791b065ac865f144d12b642c885f14350b6e08c8107022a0b6a228c795137d10e650384ad059a0cda02bc35b12fd01566d284c8807b00f44e6857f0d6a1a8201ec9330e6e19245438a0b08161c2c05481410872114410b8a030c6e0a443a686c112661cdc505840b0282085c5b38649150e1c2c05484510872280c31b829114121fdc1808877139a20941f883ed00aa015c2bf88990a72221c4b2837910921c8c01e474d808e1d4201ec77100790abe19b82ae8e870a441df825705891cde04e8a088e5f104c00c801b15791c8e36f835085af0b5c51a471b809a0b021ddc06d04150d761dd829080bf0d7402f420b8cda082a371c42704f625ca36fc65107f11b5648a83f88d831b0450446d1905a0d42360c6c1047a027450546cf86222ada0eac20d03a91b2e5c1891a856b189c15a46c1887202741e646a984261494030813b0a210f3650581410799176649e85f88b9b1fdc2ec8a0e8683124c4b44067874a173202dc06700b60d02353cc79192623622d7c537113216ba18cc053063118361b08727187e2d6463d860d14220c1234fc82d16fd199e275893f0ccd1a764e88a28880b10141fb40f78e4a03da33bc0730bc51436453850c8797282c1c583cb118d0b0650382c114f20b1a317c2170d51186650786b51345185e10b81410309184e35a863a8c07283c4d48a688bff084c4ab45f9912e18ba182c3610e4e30fc5ac833109e22e746388725060a2ba43a645c58d6e20fa1c4c82508260ffa101c27b0b8a080c1c483950b2511de1bb8318871311dc21383888923124403045e3828226ea2eecadd05ae08022ecc7fb0fee13ea2e3c5ab0f8d171623b838f02ce224a038c28b169e2704038459580f216522dfca0b0f3a29122c2c567121511de5058585040611da29fc2cd0a7d02763fb809c8b6f132c3d04585884e161454389728807100c16883368b0b109c276421989460862294ca0b0c12234429445818a0a220a0ffc2cd05a607fa16ec52505ba28d2105ca2b0515080664c8c9b04162c2c10082dd136d156e3f682068ab30c4429e45579416183c49585ba840709ec4e6842709d907fe10181fe8a7f0954164448d8fda26344288ace86fb12341be830a8a6b2d3c4d042c385aa0b0a298c6ed13c112e650588090d962ad425c4467941e1abc4e484668a37125456940618a4a01841484519941e1ad439b43d180e6075a0f9c1f312ed0e260b38a6c840f22d42c586628407081c101829085670f442194089940a0acc04483be820b04141c445079c16179a125c99904950cd62a9842b0f4a26cc42541f98d6e1cfa030c07900c107760ee81f90df90cce19a83330d8513ee0d7849308b913de3a9866689eb249449389de89db059c54444e7836206cc336440f912a14144444219881e086226cc3af0cbe2d62262c76b061d12f62498a72892307ac24844ad8142029416244a985a627da248c13f0a21121e1c783fc88ff172c56c85c688ef283c466859288c7328c53a445b8e32292c102444781c62ecc5c0441b88d62db21f5c921155e2472042c08514190f964ca85188763280c14843139b26351418943ad88f6117a042c085084e281a1d4ca0f13921d3a1a6c34d14190ca65658a96855b35a43cd42a3973628145d887430bb60a6655986330bf905c6507838d091e1172099c79f0e150336566813305c1021619480850d6e0ea44a8862b1be230941848c37187e3214058800b141a382c15683ed07ca0f7c1f58caf0ed21ad435186b1141e38d463889cd07061c2c63e8daf060619ec28e8c910efa1fb43fa89e305c2014c1518d8f0b0e) (ReplayFast.packedGroup 6 0x2ec45068361173601b44128048812f0d0c04b871486a7128c4c382b906861c543768097812e26d437d40c7941a10941b08b9b01c62ec43d88a8f018e0d845cd80e317620e9c1dd40c78742128c1b383ed07be25fc3a5825507762d3c3fe80c7137a11ac21a843714320d4c38a43a186c22e6c0718bb1141a15841dd436781c62ec4045836117361ec42cb84a3094a0d543a5806307762d3c03c833f086a26f21abc2830d850cc60cc8a0684b309643f68a0884b3283445a84d906c22e6c2cb85a90b4a0c244448887050e273412c835706c22e6c2d48597116a221c12c89cd0b4a038c5d884b30e5a271c6248c4b0d321a4c50687410662127c25686550d590d5e5ac8c3f186e059c3ac83950e8e12cc4e38a0f08460e3c5058a090a7a2134188862b170625345414331941e06bc548853d14150c7e61b865f11610c563538b60850b103418f427f8fda28220e0c9cd110d06ee22f8a8708b906665068709150e1232099c38f0265065e589873083231d1c3aa8a1a82df2a8c50640c3802e004450783a1078d028e13d853e80eb1e1c6a78d56804b30940128075140a2ec40718a27075e22ac0b78b550eda064463881af036631e46578c85191a2cac1ab8ca306620c5461b8573141a059c0cb801d000a22fc2b384ff1262030c1b38379012e066421f844d0145066613f8a06832301d401281990ca228143b6857303210666502874b0ae61f9203ac2851766038c5138c25115601d45068167033201d43b48a0d02ce15fc0128190833331c40d78c79195e32146468b2b1946326418a81bb0332309400e863d032e22720ccc8bf024a17941b58803173506465068199032101d61428bb301c6289c4558075004a309461b833109e21ddc6248c4b0f5e22f447a8a070ed228342bf88bf03821d2c34c86930c5605bc35b87b1169e0a0c41083f31416110c4e189c706960ddc03383c504b621dc504853713321b743df863f0686022c30544438ed203aa1a5c9b310fa0d2a1f9ca0d0816209c3f2419784262c2c01a8196850b06cc0d88775004a309435b8285139a1cf46578b81165606bc1f987750d6e0a144e6873d0c9a21ec50443f3905a00045a783f3141a1ec450343f397360d841d78357066230dc2468a06850b00940d783f3050a1dd42b9874b03f10fce6578b2b141a0fcc410866d140d0fce3ba8a0d07e61adc2cf8c250612110c4da8ae502d6112461b8c3f140e0d5c27381310661112613f8a06888728343ba862b0df61704181816704fe281a1f9cc250ca20fcc5cd8361075e0d5c1988c3704fe281a1f9ca0d0c56281c1dd87b1000220b424b82ff136a2b921f0c28b078a2c9a142c5730eea00943288a0d080e064213fca0d084e0fca0c6c377012a096c3a64075831a01d4506816b02ce194413f828517661da401286b70b3e1f12142cc37184a038c5138331115613c43d788f502ee22fa140c361066109fe3b486510d6e273439e41c18ed2273407541b98d6e273439d4191941a104c1fa89cd16b906360128a07032206320ccc27f05022d3a0c8ca0d05060a145a7418d941a1084024416f801e005c5a740eb8afe2d72072c57f14f502ce6128309144e19ac3ee4049941a104c1fc402781fe022c07e4025804e19c40128bb101c6289c4558a0d02d62d540178413037900ae170802c804f19c40128bb101c6289c4558b55005e01242c5876d184a0ebc22184530d6e31c40d7821318f232bc5068c850e822cac0b58c8d03320d5c651801d000a0cc464c8315117e30dc0dd84ff030a06341f0819102de0de40594025809219c422184530d6e00ac01380af004a03ac0728caf17362cac1b081b90ce200ac0128a0d0826009c0de41b9833206bc3a080a28333289c63881af18f2321445c8c8d03722c22015c671002200340198a07005620945064165833219fa024ca0d184a2ecc0718a2711560594338816b009230dc19884f10f5e23d445f81c107b901260b28a05009219c20b2c671141a0a045d980e3144e3094455867108921ddc1988c3702ca1dcc1fb819300661c1a338cb4f074a28321f5c8f50f0620243d183ea8cd719c43358c37189622c245fcc71035e31e46578c85191a2cac5988ca29173321461283af144e31c41ab8c790662323461b8197194506f60de81c10309065e64c835b0376065a45bc10b0c7a2d8c2f248b1987e2d62455c1af195e2b82119c27f0465229e4af8a0a9143194453744d394121fb4269489d97360daa449cc91194d221631e8b30861f28143ba830e9103312462586930d32286a43dc10705c212ea42fc053058d18364e1860c90b31fe45284709941a109c13d84ec8e0b20241f5437586ea2862263c4c7141d16763fc84ba8a970d3421389190f4a20b457f41bf940a154c3b581be86970a6c384854b0e0906fe2c688b5037e0d2a2ccc59d0b3214f242bc6210061212e15c88168fe70a3428287f290831bdc4c7483f910a2b44441483b827e2922415c14115a911fe23d847508fd20a611c82508a5f14bc5064821869a1e5240fc27b10251fc61cd87f08c87190c58e43cd941608f41e6481d939a162c41f481592961414442478f918a134c433829a86930d2414583c50e0308f455c42578ed2258a011c0210046281c13d83bf04ae108416244c7891e131a0ecc16b050207620bac70102ea1bea381c7030f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c3a48c708e0318d427c44ef8cbe2d1c27746fb929a19ea277c65f195e1d241c844c989de29da1c8cc710cfd01ee03d84c8802718c46c78d92801f2834009800f02d20e421a8cc4918962a3c1a8897e84b3281c210825889e313c463886a68a9f350c2a7464b80a6192a242c883050e1af45034343867a29fc1a144539416233c373418988161c2a03dc453141101de03d80770311108e242846b08450ace3b58a30833b067415940478816011a377c635140d0c7e1b0831f184917ce61b85f28b6b16d4372cd4f1aa51b765c988fc89b30b3426c46d186ca27c2155c97705551b0601f87128d7f2d8454c46bb940e0b3c1b882c88c2f283c0d7845087b3102c30b43d394120b8429e410987b204241e946a58d6a22321b0c36116b2298451d82808d372acc4bf8b448cff2e3453b84d50cef13bc3214671940a2ec42ed836c8cd723ec5a2464b80a219ca31fc75109ad1786282844a8ad3123c1308b7c86b321443f783588063193c01842df93361d442f042dd8ed20b744e68a0d119e23444f18911121e0b7c1f8816710921bb432880310ce62814029847685bf192c1ca8a0d140e09ec024425984c20ddc12c42dd8c960e542b4879485af0b5c16f852485af0b5c16e4569941a09ec503437b8c7e21c212cca070cda15a414541c586f609620bfc17f038a1b72334c7190c81192e5068421140d15e62bc89608c8732145a240f1941a104c07846338c1e28fa309c92b0d361c42305c57f0d6a1cd2303cb4f08a1180e3fb8a0f08ea1732071c0e316b2298451d87608be708ec61f8a61063e30943b04329865228222e0c3af168e197c61243298f3e266419488a2862b1dec18a454b8842152a0b6c23b02d916d66b58aa48b3f35ac57945979ad61e6a2c1cd6915e501d64d680748abb26b46ac4557932a01d22a7c9951ab1140e6528a7489ab3294595432f865e31f2259c32f18fd002e197800a816302c463e44ad816231fa24fc0b100150dae1b58728893b0dac39843af86d631ea1b0c361075d08de1b0872681c7038c1d74097846e025a245c1250f7e1b92035c06b141910d6352843487230e4450643858c06283a1a4c78f141109f613e834881ef0e1407b42b5823e0ad2241c9c909050c2e1858a0c84230844506427984f21c02228ca91141d09c608a864a837717cc13841b7941e124c0db82f9037509ce3ff8272888f06ec5074277802209da1a5c7c11002114218ac77d062a22a211dc0e30e4d02ce50384ad195e1274245800b0966127c3be8c7d18e202cc11d89c9088d08ee5138a0d04f61a8c36089cd0fa502ce2818a0f0d461dac506827b0e92309451380b30076066420983090fba038c2238c37187e19445d889cd16b2135410887fd189623d445e8a0b047619a41a545039766038c3a48a26891702c419783090e4e30dc61280e31766122c0cc8a0e89e3321431988928477063411d44d984860cda25dc0b10967002c63f877c895b12b4657849d0e4e02c4005877d18fe31f4513874918e112b60718bb10022003c006820b1419127e642800b0efe1df43198c7118f9126e5a5819b033a2d9224bc64d08510a663928298845308a414d444b913e15fc41f406b882601aa1e1c44b0c4e19ec0a983c28913052420044798ca221fa135c76304d5119e00a800d169e19da217c42f08621452232c10b0c7a16d42f2409b81361442229c7c90a0504de4128136889320b4323439387260ff4413834d1175110e45a851483ef077c0fb85ba886b0a343038642884706ec01e839b08c9103635b8b4f00021a7a0b8ca0f08ea05c213bca0b002a09da144ca0b03662d3c13bc23d112109ce35d84ba826304c4513426b851209dc139826b0d061d4c377440593662a2a1f9c57f142d0f7e109855c87230e4443f43c78a9e28121d4c57f13b10e86507846715b20ea2049c903012509d6505893f0aad051e0a38145080109c613a827104d20a2445287e686cf367c4328da08247382c5068a0f035e38d422087b3071e048a1abca0d04f61af2099c40b02650d4e6a78a070c6a1e321a8c1a906a90cc623a84fa8617107c20240c79412031c0b0425984460c2a07ec13b100d009e0138751184903be16c82d681b311cc24c40c790ee14e2060c7c314a9019e07f80d8804f019c50789c9141a1d4426c8067061203f40718bb1140e0ddc50783611736165c2d485a5042e01440b38427018e2a8407780c10c9e1c8c0138413077a2702060ca0f088a0304406861881fb30dc61f8b59189607ec50783611736165c2d4875501fa312c6248699141e20344438883115e0894244861281fb038c5d88361173616942d4859701de20b435a835081df203c35f85830b86221a060c49b0da1009e0718bb106ee01440138361173609540ca847901fa030452983e2818f281c12d8356804f0d845cd80e3004e2ec2033c25909b20c243a88331186e30fc5ac8067140d01ae41283f680cf0cc4033827b1419019e0718bb1189631240d48a0d01de0d3421280c700020bdc1d2818d04b6019c3ba862b01c62ec450687af0f422a3c1bb835318920d845cd82170e960ae43768097014e261c4bf8471082201e403583fb02e60732077c0e317622a3c3d087af06ce0ddc50682f7074a096c03387950d86128c25280ef130e0d0a1b3c0e3176228341b08b9b06ce0e9c1dd436781c6) (q (ReplayFast.packedGroup 6 0x37f46ff844f1b2624d41ed869d079d03be5d98a051bca282c6c18a9b089e2aec1e787bd1bce1d744cf82090f92184c2d585e70bfa380c5e48bc70c7a042202ec3cd00ba272c2ba8a0913e6283401e857504e61f9c35a82250d3d017602e8a0c81ab0a9c2d540998162127a02eca0700ba282c1c58421079a27342bf8a430701017650483cd139a00f402e87f70afe282c35a87690b260fcc52189a711ba05041db405d941236bc02e8df1195e0f3401e8bb3140a016c69e85651c1635f41dc405d94120f344e6803d0d6a15dc4d3838480b7283402e80d5079a0f645078a071412192450580ef031202a420581410ae611d44e6813300b6057c33186b7070610a202eca0d01aa281c5028377079a0f645078a0900b7192450580ef031202a420581410afe11d44e6876907e604cc0af86b7087e11340dc88490132017402d862e82bf27341f9857f1416280c04c8637052219441f683f1145e1ac428583d7106e0b4c55f41338ed215fc2c388330c9e193428583d681ab0f341ec8a0f01de04cc06a8a0c826727341038805093103be5438a0c81ab03541e689cd1416281c210844b050e1f043e188a116b50356506854907b2283c1e689cd1416112c44f857f0f821f0c0778a09041e1fb4324813301aa0cc442188451062018c37087d102be2772077c3cd139a0f64507844b050e15fc25184a50a9206bc5028a0b08ea281c35082170ea220ec0a0840b0c9206245558a03015203bc04c829107da01144fb4549879a27342a884998ed2112c2f0850b10050f2e505814107950ee66f28b9b046e31c4058831f0d4e32bc5b0831500ea132c6c78d4f0e521dfc06b83e7079a27345058d430c360ee20c5c2170ea2062a1dcc59f1b06113c1dc8d93157637f46ff87bd07b624d42fd89d10e3e08221ecc769079a273435a873d0c9e19342398a0d0ca2282c20586a507b200f430c83950542177a08dc11b0d72126225fc549097d1f9e4e486b50ed218643e687350c9a11ca3c7c5fd0b5511fe412878e879b28341e6847e8c37350c6a78d530fcd11e634b8b38879b28345058a07079a0e3c2bf84790d6a1da44e48734879b2834505840b14121ad43b487f7139222642bf861b07991f9e3778afa8ce32e6c338431b8a2e1c6418d46778cee282234dcc7111f22c5433b869a8f6731c418f8c79186e309414087e68cef1c0c4ce89d08bdf2c6414d456598e22e6c18f8c79190a323461b880e8a0731c45cd831f18f2323411b80b10d4e118c281880d032d1486170852088ff282c2048a0f071e11440d981b1080e0fd413b8824888b118c33b850282172ecc33f836b17922f1c08585ef0d590f3639e885d0b250ee66c78d930f6627341dc41118c8a2a32084c11102110ede505840b072a236c23f844513360f341db82a51066090c41e80990066159450147ff8a56031a2f6c5ed05350d7e1af8d828f67363c2cf877f0f651eae01983d885471ffc15143b98f0e113c3d58a670771203e3f3836d14ee20362fa88848ed72ecc5028b9b02ba1df46c98d8306be1dac14c42b788560ada403c63d05310a8e61b82a287e719141f948038c9a1cf21b1c46306b60d8a400c8cd0c310d8e231850311921ab45a242a385460d8c55940f798e230dc5c9836301ed1ffe4648ab28ffb21c4320436b8fce1ff43ac895906d51efe2f2849c8e3f1efc38f47fd89921f9e6428c8d14ee0dbc33f431f846e0c7a1dccabb1c06179c3d4899f01ae379c1d58df307710cd645a87ed06691f961b58a76899b34f42ae84cc85630b3c1b282b0879f37941e78a0a899b23dc266478f939a21fa1e7c78f1202179c30983cf04111f8647d88b08fbb184c10444cd9b0613323e9c613021913363bf8d9301ae1e1c26647c59b261bbc59d416d91f605b2266c7b9089e25b21e7c4cd0f7a1e6c1e78df08f7f267c2f38de712011eee6f3878e8f571dfc6c980d70efa1ee422785fb1576082470187aa8f67035c22787b9157617ec701810d0f57179c38f43ab87561eea3cdc9ed0f751e3e4f68df68f0f36646d4477f9b2e1eaa3becd971b51127e24f877c8017002c3be45fb9c6617ea38fce330e3d1d7671a85fa8e4738d43ae46139c6a1c7a2bcc3010961146e4e48a0e892b0e5439142898512283a1acc84d06b10b5e212851a8313062450540ef81de0b5a15ac11b0569105e3fc8578838b12540e2419d882e06722c8c60f0c250dae1d7836a84e31644138477b8ca221b2394c729140d0ebe1b083ae82db05b45ac477789961ea21d4c8990751177e505814110220eda175c5df05d5188e41684288c27188c30941f383e60efa2cfcd8f0b3d1dce1ea856681b70de406d459f8fc2167c6cb46e59b1e1eac6cb8d7d0ab9167e372859e8e3316841b387188beb2f242fa8bc68ed72f245e3863d0bea2d0238cc7ef13110d7e6a2835e8e07326c38c8c9889db283413d84ec85670acc50244438fda110a2a3c5470e051d665c684c88e9b282c4cc879713a913b62768a0c8a37129428d473195f6167a394c3e70e0115766a1855c8513282c144841c8b6b2d1c5c644ed884e13b22aec55d0b691b765a286dc87cb18d41f24727941a0e3c48640a78142029c1a14607880e03c2198c331141d17fe14588250bfd0b7e3038a0e8233045408c82de8e470e3c1cd8b3514151c5628586b10e19124623a84908e17) (ReplayFast.packedGroup 6 0x26d40188163117619cc17f881704c608bc4fc80530d6224bc29982e1018e1de2061c899140a1dd42ba8a0b0186275c50380cd05f20bdc067880902460e54506827b0c5618fc03586f71465048e50280c3019a1fec17b82f9141a20945068a0704f622642ba89d70eea18ac50580c50e6e06ac24084ff0a0212e440488170a56167429c82310b0a1bac47387fc819b226450285750186275c0e584930c56282c22c8847072a16fc4388629019e191425c88090536260455489d50a0219043cb82e10dd61bc41ed40c3941a072c6be8c370ce228143ba862b173608dc2ed8bb102da12ec2568a0b0a3a378c6c78c2508260ebc503827b018637c4087812305f20bdc6d7882501e215540198707195e2d841c38353019a01ac2b984250bce132c06b87b90a92043430985071576113c0ae8d9f09360c9419382f1069a0cea091c1cb140e353c31a8b9b046e28142ed8bb102da12b461283af1afa30dc33884bb1bc6363c6578b61070e0d4c06685730e52132c6d780d70246113c0ae877d11f22c542de433b88f22d0400d85b281ab1dd431588bb067e0cec13189170e0a1bcc37c85330ba603520e5c09d1415071e6be8054819b283444c84130eda15d42498a0b075219944cc83f1007e03340b4865102d6191c29383c50d8a1aac1ca845f07aa14040e581c70ace10043478182819b282c1f889990a6e15d444c8665096a1d2c506827b08260fdc1fd834d018e0e543fc80cd05c2112442b86c50ee5030e506827b084211041cd80c305f20e222f3cd4f0e510c1e3e3886f0d5a0c1a2f0cabb0a0d0536506882504f614dc035821116de031a03bc0770299177e61b8d8f17362ec433885730e52132c2e5c0d70f72152408685c78c26141c55d844f062705743be869b062516f66c9897f0b7a2cea2c9c0d7089e164a005c4b3001515be197800a896715bc259459395761e6c2c945c191fa13562da84c98992190c26a45bd8bfa2cfa02acd8f133e015447c8b150f8e25fc3c745b391f21c641df885f0ce90b0e1a682c2801322cc00445a382ba1df46cf8da111f2364c43786ad0dba2cea21ac7af0f42168c21a85830f0510b66c7899f00aa1a6c2e3439794122664445842c861f0c3c5024279872e0bdc13c45858aea1612268c4d114ce137a2d3c88110d61e0a0b2c1650ce5167e2de8a950ca5165e13d80488a97141c2a587dc8b27141c2a587d28afb1ee40ae8549089e15f4086446388561a441ac443588c628221dcc6ed07710f5e29683d70869160e59e8a0888c71e74434890686df118c1b784448afb2aec28386128ae731c41b54335824a04ac19a411b941e045408d456f846e1f8418f454b9c061c8a283ce030a0d1526705875c855b0ab43bf44df8b2e1dfa265c4cb0efd13462cb87a8875f0ebc2d944cd968e16ca24ecafb1b090c1e1838a06856f127415b436b893a0daa1c8c49d0721129e2888a468217108408541338ea204ca0cbc66b032d12760b685c089331084538447f904a0122237c9cd07e5113641287f0886705cc219444b941222643f6857f02ae287a21fc9cd01d510a62f78a0887730ee414643f1941226643fa8b0087b7266c5b943d99892312c54785a6861f140418743d789be1d6a1bdc6830d0e0dea0b6c16d063d0f3e3b18a1a879b19440bb43cb8afa0bca151c2a3173628145d885db09390e4647d8390879326cc0ba834d084e22ec52d88090a950ee631284d0871b283c1c6863a876f06ec50d43ad9002283a1c6cad70b950e2e5d98a050f5e201a06cc0d9141d0e161d78c8c85eb11fc50642a794120c441534299984a0a6215bc7590cbe1c3c61287e4854f1eb436d40eb8ed203aa12cc18d0ad2034412c42738aee126208fc0c10afe089408f87f51429089637686228087010c5044207936a0eb2087c94f021d03de5c988c901ed057e6388a1915ba2a3c3b241338d02183c322866682170d3444541098f5e2cc2077c2b71411033e2b98751164102663a18a0680bb07a40ea405b940e016c02e8199141d00166388bb301c631e46468a051736026453b84d5000a2c2c31e849c8133038c63c8b9b191a29dc26a87030f7d017602d8a07139212340cc83950b26282202dc05d141e02641e68a0700b62834505838d139a11d413d84090842129425186df0afe0fcc3b485870e7a050432486b707920f2c39782d30072060c4f88041019e11ba06ac86f0add02665068c3717360f3402e8a0f01aa03bc612828100b6282c0a08573140e18d469e823718e20264058831f0d4e1e146578b610aae353c54c82ad139a11d463c8a8705ea36bc5048d7d04862a7470581330f6619fc27d806312fd03be2538a0c81ab016c06a8a091b1e281c31a8d3d173608dc638809901620c7c3538785195e2d842ab8d4f15320ab41e6805d139a31e461b8de51b5e35f41f984f9184a1dfc14080d70216382c08440d597662814503805b0c6a34f45cd823718e20264058831f0d4e1e146578b610aae353c54c82ad1be20f3402e8a0f139a282c23a8c79186e37940af8c2502820a0408588f70b0628246be86311b062a6c3d48601141a382c17a8a87094a128c6d782430afe03bc227897f040e018c3e484fb01a9081e4e68de51c160f3c6d78a2882bf27341f941339a7a379437280d70213363c6a78d3d153237c46f28a0b1a8623dc266859f1b06))) (q (ReplayFast.packedGroup 6 0x4343098507157636bc22740779416283416e839b050a031425c404f89ca0e643894039940e1c246be8b9b046e30941b084ad14162834018809d0826281c1bb827b0c6a353c44c851d1bc6363c61b8281012604641a684211be2013c1ca83a5074e0fa401c8a7f05f21fec1e28daf029a058406a804b006607646388b33195e1a9c18a824d16c21e3412785b7029e035c03b87b90a92043430985071576113c0ae872909aa1ecc3d787a1117a0254292846503ce0dac0748bb2807335f408c8031009e0e545038a0d08420d340498a0b113200e4327864d00560b8406a824b195e31c46a78a070c6a2e6c6128361046e12b418a878d0d4e2d8450680310072193432782e10232282c0158d7d009e0e542108df1069a30dc140809d06ee14746f18d8f0b6e044c1528091105a029c066815d0e5213544bf82e507d5044e31a8b9b184a0d8411b84ad062a1e346c78d7d0b6e1a9c5b08a0d074a30dc14083771132282c28e8de3029a36bc06b87b90a92043430985071576113c0ae872909aa1ecc2498847086903565038377141a09ec6cf8b410b06011416988ff0e09033630087b90a9204343098507157636bc227403994162834018809d023235f402783e9072a281c210834d012630945cd8c3705021da43158361082619cc33d803916622d046d780d5133212d41d483f1025e033206acc71195e281c1bb8a0d04f618ac3258b331be22e6c11b84ad0c6a353c505851d1bc6363c353831516c21e342db80d70f72152408686130a0e2aec227815d0e52135453b87a1117a25fc26e812308ca022c64289b506d603545d940398072069c383404f940e28342108df1084a107c1a68c25173630dc14080310ed218ac11b8361095a282c04e841306ee09ec31a8d4f0a3a378c6c78461103e0fec2b0846b08e205dc325867b195e05ac0898c71062a0f1429386a70f1a11640b18c85010a1ecc5b089b504c61ca416384cb059e2b1c149815f041a068c59f8183009e04ec5d9812310b2212a091c62b141a281c13d8949166d04660498c251736283401887690c5635f411b8361095a282c04e8413140e0ddc13d86351a9e14746f18d8f0a7e04641d2839b1be20fdc0358caf079a0be463886a7062a2d843c680f7168216dc0918c71184a30dc14083610f66135424984b7038a27ac238835082471ca40ae86010f72152408686130a0e2aec6d7844e823328342098a0706ee09ec40f882107fe192c0b5816908ee1b0c1e2826302c503de50380450951024e50687690c5635f42bf8413140e2264090812501ee0e9c0498a0d0ed2281c20980f7073637c46128b9b186e0a041b08237095a23d426680030c5635f425d8a0b013a15fc6a7851d1bc6363c1f88c710b6a11141c3835302aa0d341f4815b195e135439484cb02462c5c09d8daf01ae1ee42a4810d0c26141c55d844f0ed611e40b687068127024c3b48a0b096a193463888bb069a0552049c09302320f141a683e9053e00cc0ad828d0e0e14ac58785b1029219d2049ca0d140e104c01880f707360e543b4862b1afa282c04e857f06ee09ec44c8119069a22ec0ad864f105a0334152852b08f615542d88447009605640a489b50d8e024c15f416d83161b020aacc25173630dc1408361046e12b447a84cd097616d4222838706a628343b48a07082603dc1cd8df10c56282c04e857f04f6353c6c783f7195e194426a88bb07321ca44a7894d0996048c2d0836703221c4c0ac84888247282c28e8de31b1e057430087b90a9204343098507157636bc2274119941a1da4503841301ee0e6c6f883a5184a2e6c61b828106c208dc25688f5099a18ac25d8a0b013a15fc13d8d4f0a3a378c6c783f700d632bc32883cd054a2d8445d839902aa31c4146838706a6253c26a84db09fa1ca438986d909961d5438c815d1b5e164a07bc769141a09ec1c940cf8dda148414640cd9132283414682e10ffd031e2bf88990a66046448581c307a5030e1bd853c806300c43848a068063282461b8671140a2e6c11b85db176205b425d84ad0aea282c28e8de3141a22640618c8509e200c432f89d7140e353c36986351b5e35f424180cf1012031c1ca839b019a37c46388445070e0d4c65785de818f031c17b82f9141a281c13d80f0819b22642ba874d07ad031e50680310906131c6f88a05140e18d46a78b9b0bb62ec40b68237095a030c2788c85186e19c425d8a0b0a3a378c657874909de2d841f383870f1236bc2ef8d7c80632e6c50285db176205b411b84ad018613c46428c370ce212ec505851d1bc62834612838500620be417b8daf1afa1d3c503809d01e218d42268d4f0aaa37c414f80cd18e2065c1b18caf01ee0e1c03a85de806328342098c25173628142ed8bb102da08dc25680c309e2321425d8a0b0a3a378c6c780c7073637c4503863504f602746578b61070e353c1a980310ef605dc63887b305460f9c59f873109be013c6be4031941a282c502862b0186031c1cd8a07006232bc31a8df10245013e6128c371b1e2cec6c987870c021ee42a4810d0c26141c55d804f0642367c6d088f90cee0c1a091cb9b140a176c5d8816d046e12b42788b6109760e1c50583531a9e0274642851d1bc635f40668daf0bbd03361f884b50a5a0a32063c899140a1dd43158575141a0314503809d103e09ec26384591042) (q (ReplayFast.packedGroup 6 0xd440d483e300d1031e6a7878c80ef363c03b40ab869a192a015c02b1419029e080803705a6087a049c4070c710246344867a810b008c2b640779afa157447e8d7d0f8a1df203ac76109a9017e08b80aa80ab1dd42a340438ece12aa009ca9b00261e1a01fc25d041500ae1c7852e8017002c50789c90056016c35a8769075a1cf4326864f08e500f66be8313141100e66cf8da10b420d9c260886f10d225341b4403183c204da015c00b141e24ca005c02b141a002c543848d140d00ae504800b139a0fcc506800b0afe27340158769140e09e401886b703722d3c51787aa806328340058caf173630dc259831f087e31c418a86a716c2273402d83531a9e281c31a851d0ed200ac23a8c25050222642bf803d094612945438d8f008632143d984dd07ce015403a803f069a0fb404282430062017c1c18d7d0e520ab435986b11be2353c6388daf1b1e220c50a898f1a7a1ba447e8c9b1676168c6c9844f085a0ecc01c403182821a84419803080eb28340058a87007a00ac21f8a0700b601546f889cd1a9e32bc5cd8c3709660c7c63886a716c2010c3d983e7190a0c541a986350a3a30946d78d8f140a2ec415185db10b22cfc08f87310b560ab424e8d930f0e113c1d987b90a9208243098507038e28e202fc1410b0e15c4018ca03006100fe1bb8a0d04f6050423a8413070217c407b853f02d205ac2c383c51556232c501841b08ba07fc18082910592067431b808303fa0cb45788183007e0a7414b85b080ab09e4506817108420be441283808087283421f8a0704f2050423a857f007a2a1c4e683310c0606dc5128063104a0e041a6842102c2090c01888410d4100e61d58a390a9500c650682170f96011c148402b986e2e6c6128281141a104c259831f001615fc6d78caf007a2a1c4e68a0b1bc6147401586b7036606c40d7802514f6101c64284f118e2281c5178b61062a18d46a7835307f210846f880311af900ae505851d1bc630dc5cd8c25050212cc18f8a0d001636bc657803d139a10fc6388a070d4e0c5431a8b611a9e0d4c0158c850f6600e4021800b141a281c1bb827b0c561da4209857f007a128c2528a87139a123c130842114e211dc2b486bb059215ac2f88169036a07fc12f85870cfa0f1414a8293051e03b4070841b0f02158c0cf822a808737c40188d7c8073002c5058a0d139a353c6578b9b186e12cc18f843f18e21a9c5b0802b0f660f9c642831506a6281c31a851d1bc630946d7803d1b1e28145d882a30bb6216459f811f0e6216ac156849d01ae364c3c3844f0f36152410486130a0e1eec02a8d7c8063363c39484cb01ae1ee42a485c7041100ae506800b195e2e6c61b84b3063e10fc63883150d4e2d844e68a0b06a6353c503827b0c6a18ac28e8de3184a0a0444c857f1b5e00f454384931afa00c404a837704b237c40198d3d0f3e00ac3fa87f90ff60e0c2e6869f068227ac12b847b0dee1bac2858263008615ec4c884e1122e014c3378809069a27dc4ee80f705aa122c36787de8057283400584930c561da420988990afe128c2528a87139a220c4ba850b0f8228bc39e88330d3e0fe4326852b082e0d3401583d30df20a8448b870700fa098c02f833c8063002c50689cd141610fc503803d1afa32bc5cd8c3709660c7c63883150d4e2d841a98d4f0c6a14746f18c25050236bc6c78a051762176c42c811f06d634f439488fd09962cec06b8d930f0e015422780308067363c54c84f90996035c3dc85490412184c2838abb089e05743be88f9162a364c4bf85c1167500c63dd83ab0a95002e504800b140e09e4506827b071e00c40d980f08063002c50684511266027402d400b801613b4503400b941200c42bf86b7035e1da431f81b3141a01dc2aa803308260e9441281bd140e06c420383571be218d46a78039173630dc259831f09e2002c6578b61070e009403a8c2505023214505851d1bc6363c6be8729099636bc2e54077806206bc3b4857f0d6e18fc50383571be2353c50681b10366101c2098039173630dc259831f09e2002c6578b61070e009403a8a0b0a3a378c6c7881310420e4c0fc873d141235f43aa89c70e520c6c265815d0c021ee42a4810d0c26141c55d8daf089d00e635b8457139221241fa40319412283450382030c5600e45038899141628342bf86290ea21da432280c7009e01dc048834d0ca6120433d829b00620be43fd8093018a0e5424a8555045a1e8c14f853d0a560ee2049ca0b0c52031c14d879d101218ac44c89d50a72089c1a487170a56245c40b89b1028a12844e1897a806300e43b4862b0c8a02441a68a0b0c52031c2bf8751009e194c14d85170062281c3258a0d084a107c03b8df1101202746be8b9b186e002c259831f06ee09ec6a7851d1bc6363c049839508c2216c0b18471190a13c41318caf0e920b1c5b08c710bba0e1c1a984dd1b5e16dc53b80d70e5215f2049ca0d1466081c2df4091940e283413d809105f20bdc035409180622834503827b01ee00e4315857f0ea21da4322804f16820ddc29f8b0b141618a4063809d1afa2e6c61b800b09660c7c31a8d4f0a3a378c6c784c71be232bc3a4870b0e7e2d8463886b3070e0d4c3ca83950b6e02445cd831f1132282c39484f914ee2a6426e8d3d190a13ac49f82750a0a09bc37b82288123057430087b90a92) (ReplayFast.packedGroup 6 0x1ac437e85c310290196506840b01d205040058213071e11d4080882b024e081c20c882502d6212420383c504a61adc19b804d00c90626005814107b903ae0748a0b00b603ac04d8a0d071e07f2075ca0d140e03aa095c76d0b1204aa075c64514160e3c02d80e90312026c3b487510afe11bc1f981f901d6027c17a412b939a1c5440e401380262822052c12b0c1e053a050c0a1014a0b02125c40909b104be0a0812e848b27342ad4243940e098406d82c8847f1fb4218888680df0be4037423780f22e420e6c1cd14c6075a118c1af003d08be6c78b1702b903ee2ae8776817b1cc426840b78282084c51b85e280ff084c47788f10102232a032c07f076100de01b862b039e02dc05e80fb0d12029c594806481f713cc33d86790ee203ea116c8550caa0efa0eac97703fe07540e8813b0a8508ae2658a670eed02e6638836e816f02e405b42299bc6113c30081f4844f2cec6be41f59be2282c6f1851d03e9033e3b4861f1176033c14d4223995e29da10fc365171508460d78490841b1d4c2ec83cf0e71056e503827b02b5082601d84130a761b441484207842604d44f442018aaa004407841fd820206220fac7b90bc202720f3c79b0f76141c04e41e184da09a417541a99046016a04ec09d0351076644f8580827b04f450441c5856e071200ac7750029048623f8a0c819f278c0674119824204620e5c5971419071e3e183ca838b0e4406640e581ca15920e1c0e50a0506f607282bc836f0e540db40f7844603da002c0e5000906e618a8352819b30dc1b68572813b027406641b7869a0ff20d5c51d00b5027604e861281d702740754033813a00ca0d4c09d0a91069e04e8616833b027416f4171813a05c20cbc09d088d064604e8450831f027429a418b813a13ea0c0c09d083505fe04e84bc82f302745164177813a11820bac09d096d05b604e885a82c702741864161813a149a0afc7f7141d03ae0758a0e828b17cc5d9802708f90386412818e808f102c01a8145008e096c4124029805215aa04ec09d1416016c109815f0ed203820afc6510c8a20aa04ec09d141101860d782d3059a018205bc0b7039d056e1df89f681d303a40724159940a22d425f41539412213c2e440fd909e0dec37d831080c3149410980fd00c105160c18a7d0e3504f629c88988043084c0b3855f06b9007e00c801f00420182091c47b1036060437140c38246030c4338880811b11c4235808680bf00ec5478c4b189206a43d083d913de18e403c81ed011a0d5402f40c38246169a043c37106e9005645a84ff0aa61742008c011000200544e689c9141e15544e189c70f2a0d3406189cd002200544e48a0f0aaa2a9c4e389c3195e005c04381af0a4d030e005805b08262b144138a070842030c0088017141e06bc29340c38aa21da431589b30792245c35b87a5023e030a016c4250432107c0818213005a05640bc8a19146a0b8a061ca090fda0d3400880150aaa19cc33d8153101221c414d816114be07d43468877013e0d6409e82ef0609021e0088015141e15543ca834d01d231c456282770826209c5038421084a021c28e8df10c6a30dc1978213000232142a887690c5626cc1e488bb1a9e19ec48b86b70dda1ac43d282b913ea28246be8bb311261fb431885f316c236bc18a84dd06a629dc394877701aa113c1d987b90a92033430985071576378c11e88cb005a1fac18080c281ab18c454d8b3b107223f42078d3c810f37c45078219002200542aa8017078a072442d81b502c60c3464289b50ed218ac18188bb00a6021c09480d505720bfc06e40d59a9e283c00b8011002a09f412d8635186e0cbc5028bb306ee08ec2f98daf058e015c18a84dd052a05145b0878d01a9021e3b4830300a622ec6428a0f002e004400a827d04b630dc197856f0002021c11f86ed11260ae45b08a0517660e1c1a983770be636bc16384dd052a035653b8d3d01a9021e31585e9065614243b4817505362354043882d0c9e0bfc1914159882600ec15841579afa28240ae86770b4505562a889b308aa14c202ac17f00a9053e404887105361884334411f8242047a0a6ca0f0d6a26ac3fb89c90719052635386be828b177416c8200826f28bc024405781621a9c4498057116104be322865107b9049e209803b0305048e43088630f05024e109803b08260ef403e80930e0d026e23a846680ff01fc04d405b81ca016a089c28f07390436504800b0fda2264072805b023e04340898a1e823f282400587ed1132039402d8119824e04a421441178c1e1bac3204113936a211a075c38f0839039650380eb01ca2734506827b0226282c393816b01da27241e28a0d14160e3c4e68288822728244cc800b065203943a589cd06ae14dc506841304f62a9c44c87ed0b5e2b244e189c70896092c0ab89390a3e09144288621055e1fbc16a86110e420a9c4a6839711be0bb2086c7990015039650786af13920392080c213007620f207bc4a5084a0df2074c6a301ee281c07589cd020203a45028a090a5a05dc41683f08203282c10883cc81ef0e8450440ed941a0e9c2b040e9940e03ac4e68a0d04f605dc3288813074a0e9c1204009938e0022070c9c90c150356505851d1bc6363c6be855d0996035c3dc8549019a184c2838abb089e353c03b40cd821a2734104406986ee312462587a1151e)))) (q (q (ReplayFast.packedGroup 6 0x132a03bc017154e1adc3b4863e80df06645034065836206cc4e684070022009a02bc017139a123c506839b02c60bdc17c844d140d009e50682070c0d005e00b800b00ae084c0138a0d140e1084315839b0ed209ec209803b0be201bc502858b00ca282403b80530a0225e4170879080ef19cc0b28167030d01be0138a0d140e10841cd827b00ae17c40058207002e084c130862b091e1da41bb87b10c960f141658997033204ec03b867a802f015c0138a0d140e1084315839b0ed2002c00b8a0506ee1ec413d85f10016084c2108261091e0e6c103827b091a0f1433e8781027601da00bc0270016015c1098a0d140e1084247839b0ed2162c00b806f004e28345038421073619440e5406f80de129425187350d6e081c13d81cb02d628241e280db0486108c3c089770276066c093406f84f61af200bc027141a281c210839b050e17c4506802700ae281c14386bd094612942c58905129a03ac16e800b01d2084c2108261091e0e6c3b480170f6a1cd435b86b10a16282410381cb082605ac1e2819708f6020c03e887707460cdc43a807303fe075c09d83bf00de02ea041c48d0e6a1adc14380e9042603ac200814705f6095c0ff80010f2e114c090814307a101f636486e704ce0d3c0ef8249128d015e0138a0d140e18ac3b4801701d619142bf8a09040601f41bc837701b6281416e8629021e020c4a68905010e2824322876900ad021e0a382e1110e223c043879713aa263410640878c8a095a041c10f01d618a432287690cf612bc065868705c20c5c4c6892713aa16fc3cb80ce80fb1da45038a0d0c5619142bf80271412080c13d8261002e19f44fd80530ce6015e07582dd120a1ce432b865b0b75011645386cd072a0312019c107023a163c12b402787e6005c6f18daf0066035c5038a09184a0c2400580e9141a363c63882070c6a09ec03e806d0f6200c41058555078a32140e48d7d033230dc0138083184a0c240748c710162127c506800b040e00c4642806d0f62155413d83c5041607240cc8c3700ae009c1c381b50aae34f414a80448107132c2db84f911f225fc45884dd0cee32bc53b8d4f07cd01f66be8a0900fa28345d880370c6a104c074800b184a363c63884cb0b6e13e447c8b150cee25fc0108c37004e1d846a783e70b6a088a03ec0e918e2309418480b1141a2ec401b86a70c6a127c0cc8d4f004e0e1c3c64021832a0082019cdaf0066113c00b81f480ab015406e4033940e28240198199004d00ce503800b141a00cc69e8207033201f40198d3d1412020c327864d0e1a141442c40838b1600cc69e80830f8634f43e082568107162c0328a090e1a030203eca0500da1ec40da82950089009e0748c71184a0c240588a0d0106002c03e858b01d231c4612830901621da45068caf16c21a9c0a280270ca2193c39d86ed04f6081c000824081072ec401b86a7195e2d8203ec0e918e2309418480b1141a2ecc01b86a7195e2d8203bc19f024d0116506800b00da081c105825b06ee09ec315876900ee2834005806d040e082c12d80010f6206d42aa83c506ee00ec209827b0432084c3b486510c9e207c2f8818700fa1bb416084a5069a107c04b8053008a261c0d1867480ef0b0405582c480cb1ac424b40339a9e35f454c8065140e28246128a0d01d2020c6578065140e2824612830901d231c4058849f141a22a42ab8033141221640cc8a99141a002c6c780e918e201b431a820709f200c4105815d00ee32140008677105a29dc0a284dc80672ec401b87610dde03ac28e8df1002e378c0748c711b5e00ca041cbb3006e1d8465780830f5e1e8411786ef09f1020e63884d500ed01965038199186d01460b78a870da9011e12a81eb03da0efc0f481ef0016086420f8425010e28d41a180d3043d010613a859f072a208201bc2030be500c6005818d0775005e503800b01d2005c502876d0b1600c42e282370c8a086c5558a0d0816050404d8191094612945048475040600dc5068017141200c4502858b0eda17140958190806f09e413d80e1007607fc12580830c720a440208037069a056a018ca0d140e09e4074800b0136081c2ff40179412281c13c8017141a03a4005813f00da11d40188a0d140e002c03681b1041500c6288808301c1005e5038377001601b450680170062005c5038a0d0c561da43228203008d00c61098030808f281c02280190016056c053834d012100c6503800b0282011a00bc031140e0ddc03280e9001601b423a8a0d01d6005c35b81b10426014407f808b01be0f840da89b5076a16542f44051941a281c00b84e703620ddc005806d052203e40258b32802f281c506862b06ee002c036838f08ea005c07482370015005e14882550222005c09c80a100a6014405188250311028e3b48a07141a12041a680a28143028416080b508160f02088ca0706ee002c036866d01f2012c59940f9836a08e414540df815e03e2018ca0d0016281c0c6806d01d206bc10987b100622aaa032c76d02222824005806d0b161db40328a0d140e09ec506800b01d2050403688950b16084c5038377008e1ec43b6838f08ea07f450380e90282002c109876d0b1628341c784750d6e06bc0d88b4f0f9a1cd41e28001105208941c1854d0af2037c37f41fd95560624412884900020bdc0c68197105226d4102862b0d66) (q (ReplayFast.packedGroup 6 0x281c023c043002618d459d8caf141a09ec1bb8017001230dc3f680eb0afe22643158769136615dc6a788fd1a7a1e7c1a5882d006a27340178b9b008e283420980170aee03ac0098b3b1a9e23f469e834b105a0d7c4d988990afe1fb40748c71022a0b6c0e387c30af603545d9838b00a619bc0db8b311666312c21e8ab3116e1c92023c8170fe61bb421e8a3d0c0a1cfc02380eb115a210c36540478a2a1f3c3ea8047109a06ec2f640478e8e2e0c54186c9129a1dba021ca0d140e005c0238caf186e0134657802f07e603a403687b10aaa0864638827b004a081c10583c50392060402180171539010e5d9876109aa02440218068809b22640184047863e17cc5cd8bb3005e2a7201ec635140d00e62bb857f105a00d64ba8256806330dc00b87ed01d603a46388b9b063e0a0426a80910f4223d445e8c8508ca07142148335176500be0368086804f353c3944017807a28345038039002e002c1038030802f28140138a07141a18ac01e8a09002e27340d3849301d600bc42389c3138e011c6cf8da111f2168458a8035028604ec148805513a61b9c13d841300a100d600b800b139a283401c803d005e05b44e189c71412011c38c862b04260f74328816714b20fa41f7861513022d04029803513ee01340c1405190ee2c92023c017139a015c5068039140e00f40d7802f02ea11c40bc8a09092603ac4238bb10eea009c6be81a7184a363c0238051195e0192028ca0d01d200f450480eb0f3e225400b89cd034e06bc0058aa71386271c06185b90dc621e426787830d5a0f540a18970808f00f400b8057141a281c01c8077001603a41098c25139a011c13d84131892017c21282d700d60fdc0ed807302e60732023cbb1139a069c6be8d8f195e0192017c0e900722ec45068017139a00f40d78a0700ee002c109821d05f220940178a0d00720be4005843b040e005c5068a0700ee273433680f0805f08c40bb83a70cda270c4e38075002e2734503803901d200f40d78057141a01dc005882502ee0e9c336830b138e270c2aa802f042635f450481a7184a363c075889500ba015c50680e9007a2824075800b140e00e40d78017139a069c31580270eea01dc4128177074e19b42aa802f00a226341098895138e270c1188d7d184a363c0a1813b008e0744180853d01860154657806480a32824075879f112a03a410980f3118a073c0a18a81143a10540288809030e0d34213847880bb14440e7805d030a076c180841105ae32bc29e8b650186019203ac09307ba011c0e880c880cb353c0748c71061202c407186a71bc636bc5b081b90b6e035c0fa844f02ba1ca426a8761033230da02ac79f1b3e0d9c38c89d113a61c4415d404781d200e409d81431a9e005c02b8a0d140e01dc61280e30c56273401e81a71bc635f45048c71061202c46c780eb1b5e07c40f18caf037201540748c71061202c407186a716c235f4394819900d6011c61b897f00e9015611580d703ea113c0ae8d9f1b421c644e889d30c81009e506803d002e2734503803900ee002c1ca816d05f2009a01eccaf190a03a46388039184a0c240588a07141a002c02a8017139a281c384803c80ab34f41038199010630dc0368bb101c61d846a781b90d4e13741b7808a807b35f40058017139a015c5068a07007201dc0078caf190a03a46388c25061202c46c78daf186e01541d3808300da2ec407187611a9e1a9c26e81b906de18d404883e70e5200f403e822880ab28240058017139a283401c80eb00aa01940624055941203ac3cf8769002e281c02b8a0d0c5600e403b89cd001609ec40f8413004e20841c982a505f201b43398163140a14044da8054812331c426e822309aa326464d87af11ea06b2041cc371afa002c00b89cd00ae2834503803900ee003c6f18caf0ed218ac64280e918e2309418480b10426363c6d7820b104a0a2c3368a05176200bc09887611a9e1a9c26e81b906de0864209806b030e0d342128479093616dc06b81f5089e05740418728811735f40058017139a015c5068a07007201dc0078de3190a363c0748c711b5e2a6403e870101ae07d422786ef02ad020e111810909a9003e074800f013617fa03bc283002100e63b4803880df34f41f2404381ee321201cca0d140e09ec504801700ae28340088caf0c8a271c4e1800b01d2084c6d789cd00ee06446f1803901ae07d42278c7100de30dc1978a071b1e03ac6be862901221fa4045815d1a9e18d402184f9104a05ec152806d172a2ec404185f31a7a0522048c017141a281c0058a0500da021a045c645141a23e438c851708020ba418e805302b5020e23d80eb127e162440b82e1024612e2021c017139a03b402b8a0d0826281c31a8011195e19144e389c3154e36bc07480770322378c01c80d703ea113c638806f186e0cbc0058d8f01d60fdc1fa8241069a0e545028bb10ca61fa42f985170d4e05745b084f90c5618a452080430cf60b846a7865d0cb2198454c84d70b7634f435984c3115e103a01cccaf00de00e45068a0704f6005c4e6800b176201b404140398be6363c0748c7100de30dc19786a716c20c541a98d4f0c8a005c4e389c3154e03ac5048d7d0b6e132c6cf8da10cee1c6401c872910de21a453b84010b221d1414d84dd02a2135c64286eb04d5021e13d89cd01071ec4100407d8e02) (ReplayFast.packedGroup 6 0x1fb4075834b001a00d2021c02d073610843ab8034807f22543f6883f0f8200d201ccc25141a09ec1a2849900590036506838f139a01dc01c800d033900f60748c71003a309418480b1093e312c6be8017140e22543f68a0d01d614540cc87d70f8230dc45886a7007a005c3f688950a2a1f043ea801d141a104c503827b01d600ec01f8651025e193441682fd13c60a9444381c1010e270c4e3873300822b0c1e3854109ea16ea01fc57f01d2084c00b87ed112a14543ea8a0703322834209827b01d61e7c44381c100ee017c020876d0086005c50387ed112a221c02f8a0d00ee070428a87cf0faa0664209827b01d61db420084ff008e2e144048621063a19ec01f806a808710043ed853d09fe11ec429842b1012188418e867b00d606dc58f8b94807b2e6c08f857f0c1a083c140803d00ee16d4222838706a6039c0218a050096009c016838f00720a94026c0170fda283444a81c1140e09ec1c788211366121c01e80090a2a1f0c0cc80eb08b61e7c20788170c4e28cc1e1892511d61d8c182404b984a0c2461b88b101d231c45cd82810b6a32bc2644043802e1fb45068895038214543e787d5140e0664209827b01d61db420084ff170a2024310831d0cf601ac243803e8083281c506802f140900fe0db82a50b761814207401d941a005c503827b112a1fb407582030c8a0074075801706960024322845b141a281c13d88950fda0de445a803f0006047c234857f0c1a14ac09984eb0ea2199c2d686090a0a1fcc43981d90f6e0a7c1798053139a01dc21480ef12b603b43f188e30516143c086805901e9007628a87cf0f86013402180030eda162c2ad82450fd200740208b85085614f4023c02f099d010e07584690afe14ac3a886670c12103a01fc0eb127e19145038a0d040609ec3cf8895009a1da431587c304e2138c33d805305861f7a018c027005b08ac00c401d802e091400b8a0d112a1fb416d81a700ad00666d78de301ae07d4018844e8007006400b8a0d140a03a402f80eb035e1fb444c8475016e0c0429e884f10a6213400e88f311d62634030812f00fe084c555809b082609ec004802d10e2053c001821104961e4c27484f6805b005c0808273066d00665068a05005e283401f8a0500da35f45028017005a124c50680e9140a1ec42aa8de31132066413d8c71176608ec05880370d4e32bc5b08315002e0d4c3f681af01d636bc00c804312b2008a00cc0270456035c0fa844f0062309400c847b032e05fc02382f702d204b418081210c5a14f41a68834808f03a40d789bd02fd006644c801701d6006c02a80190f3e0d2c29489e2807f281444c80170fda03a40d780eb00c211ec00d801d0dc60f7c116402d941a226413d87ed0842034401f85450afd008e61b8caf01d231c426a876107e6309200cc0e9141a005c50280eb035e1fb400c801d0dc60f7c42a865500960a4200dca0d140a226402a841304f6005c3f680eb01d2008c02382130032006c00e852500a20734032814307fa0fec45388770059011e50280170fda03ac44c8153004622dc38e8783176632bc6be8b9b035601ca011c0170fda03ac5068a051132054c38e87830afe01545d98caf1afa09ec5af8069004607a40f78a0d01ee104c13d861d13de107c21c402381d62d7c3c18a0d01d231c411d80b1006e32bc18a86a716c20d4c6f18daf1736353c011806f0456035c0cc807303ea17942fa844f014a3094023406980d20b3444c841304f61fb40748213003a0cdc0e68877027a01d42694069973601cc2f2862100d2134c29e87970a560ddc3b48b330a7e20b405540758286173a02ac0170fda03ac02a86e30faa20c428a4055802e1fb402a80eb02a6047c3c1857f03562e6c5d98a0d140a32bc6be827b00e622dc2f2806909a6237c08583770a7d01ce6f18daf1a9e18d40748c71047602c424f8a0d006e1a9c69e87850f1a2d84037822b01ae066461b80cd11fa2cec009844f03ea1e6c1ab809d0a0e1eec05f846f053216aa034c8550fda012e13d8377092602544188b3304aa0d1c0e0804b01da0f1202ac0170fda283450280f7082609ec10c803b00aa006400d805103fe07a42928069002e1fb407586e30faa20c428a4069855227bc20f843880ab283450287b100aa01b42aa4055941a09ec2b08a0d140a1ec40d7816080a303a40d787ed140a00741ef827b0826006c00c8a87042600ec10c80f701d607440e68437026a023c105805110ee08d4269829110aa2302028c25100a201541484051940a09ec19b82ab04660884044401d84f6104c00d82130076086407b80eb060201e4040881b10ee100c19b82ab02060efc0f982e6803703a40d780eb08d607bc03081d10602020440d8ae2803303dc209827b0fda03a40d780eb003211ac0f781d10602020440d80508033029c0d281a105a6007400d801904321fb407589f1041227bc1b986e310aa0412032c7b101d2084c01d80f7082609ec0d7855500e6023c21d80610d522e540e982a9066e07bc0f489ef0152107c219830a809b005c2a8804c80bf2834074838f013600e202ec203063d015e00b80eb0696055202ac8c110aa1b8a026c0eb0c521fca01eca0d04f6070435e4039941a01dc17a4031809a00f46578a0d002e34f450380eb0696225401387ed006200bc01c403d9a9e2a6401e84f8809b))) (q (ReplayFast.packedGroup 6 0x2d3c4e684a3094a0fb40cb8587067200745554015800232bc00a8019141a069c503800d06ae34f400180e918e230dc1978b9b063e1a9c5b0854f0ade1e142ab86351b5e378c5048d4f11fa1cc405e80d703ea113c11380128033005c4e68a9d1411005600b8015139a2a7450440158002005c4d985530eda18ac37e8575002a1d0445a8a0701d60d5c50487ed153a2ab444c833500221cb440c814b028d0006504800080231d042a889b30dda205c3d389dd10162022007c0170d6e06bc3a04001940e00042c580170fda22d45068899005e221a000ccaf01d231c461b832f176617cc3538b61000100162688a08800328240368a0d000a281c3d88555001e15fc1098413002e226400884210dbe021c35e8121107e0dfc000876908de2d6c042813b006a051a008c00d140e18d469e80b30aae000c6a788fd0a9e02f450687b1010e0fcc61282071afa09f400c400f941a09ec5034005941a001413d8a06800b000c47c800d1a7a02cc2ab8d7d01f615740748a091132005c3f68a0d00f215fc01d8213082636bc002800f141a0fcc0178a06801f003c0088a071a9e18d401c88fd167628bc00986b7089e0ecc46581f504ba121421082c500c6044a007ca0d040e003c0748a0d0afe018c50387b100e1003e5038c25000623e40068d3d0166155c6be80fb14122834007835700310016506803b0426019c05780ad0aaa00140068a0d10ea21dc01d80e90426019c05784130552000c47c8d3d0166155c6be80fb1412226400b87ed0afe0864000823d013e004450387690aee0fcc416840d184a1ce400c85a5090a108c29c84a508f60752002c9c101e2081c4e683f28007005c07580e918e200b45028bb30006309401280e314121fb40028caf003e0664503401f986e1d8426a87a111ea22f401082131132046450f86ad08f6007a010cb9b08ca0332002c02d1766000c61280e301d22834502800d082631c464284dd195e024453b80050ec20d6c01d8c370042059c3838193140e09ec21c4003940e06645038a09005a28140118899002e1fb407481af195e2ecc3b4864501d60fcc2bf87510232000c4e189c70c7e2e6c0d486f50dd603340278bc9178e17dc07e85990c66119450f813b03d611ec2534023805a2ecc65785f3141a197c50280e5004600bc503402d8b1600b400b88b5141a03ac3b68a0714121fb444c8a9d006204644e189c7005e24c442c862b13660c3c2c680dd0bae166c4a685588063283413d839b08420d5c2f887b50b520702016c01701d231c45cd8a070062321400a8caf005a137453b89f5066a2822018c62b002e00543ba8a07173622d407580e918e232bc01680311412047c44c8335101207043c1842909da135461b8281184a18fc4388116802b175400a4031802e1fb4504402d83320c7a00ec1ff058900365048895002e1fb4075845b003a15fc018811f0c1a00241a58037001a005c2bf8a0d0826281c13d839b08421d5c2f8803e801b00c401e8c4901d231c400b8a070fda15fc0cc8c37065e28345cd805d0d4e0024075860d023e15bc00e845b1afa225445a88ad149a28145d9804b0fde30943b084630b6a1b8c29e80b908f60c04295838706a6009c016814111ca0034479883f03b20ad43e787d70d6e2e140e78125042e0e7a01bc515110e1f543e787c30fae039c01b87ef109a14f4295804d102e07da01bc463170a1a5434883b68063005c2bf8a0d0826281c13d8031073610843ab85f1007d00c600e801701d6116c44a87ed001200c434086870d0a1a0c21586e30a7a264c3b78a4d085e1f3c36b817d170900c601e803b0426283420980eb0f3e309401b81430282061c3288041002e15fc00e80eb0f3e1d8c348868b03f607e43da8043003a08543488caf01d231c400b8a070afe066461b832f061200f462488b10d4e2d840dc8d7d025200c2021c809170a1f6402240418082270c49d85f904ca229a020c03d195e03a46388017140e1fb42bf8199186e0cbc6128309189222c43538b61037200dc0a08009003a35f444a80eb06b214f402082470d1a1a545c2812902fa00c2020c017001200741ac8a0d082600ec109803d030e00dc0a0814301d61fb42bf845b140e225450d823f086210bc03b87d50f9e1f0c02088250dae078415284f513b500c601880e918e232bc00b80eb069622543f684d50aee1d844168bb3088622d416d8a4f0852142c40b8605147900c60188158807b005c004801d01d6116c44a87ed0d1e1a5c349869908561b8c29e8993086210bc3e78b8502fa144a01bc0e9042615fc00e801701d6116c50388950fda283409383dd0d1e1a5c349869908561b8c23d8993172a08fc03b8824806b281c210841304f6148c093819f013100762bf80e918e2007461283090162005c5038a0d007a22d45d980370d4e312c6be8199186e1d842da8445006a009c65784c8806b005c0748c71003a309418480b1093e281c506803d116a2ecc01b86a7033230dc3b08c4b0b6a11141c38353140a104c6be827b006a00ec01c8651007e273402f889b005900d601e8895002e1fb4075834b006a20b4295853d105e12c4399872b107e1f5c2864035802e03ac1a580e918e2007461283090162127c5038a0d007a22d45d980370d4e1fb40cc8c370ec2312c2da8445070e0d4c50284131afa09ec0218017140e) (q (ReplayFast.packedGroup 4 0x281c0028d7d0022003431a80031a7a353c47e8b3b1bc603a400b800118e22ec411d80b1093e17cc35387850c6236bc6578b61018e03ec01380d70026113c0fa401181d6005c0008a05116a1fb42c58011141a069c00b8001140a22d40e085ea80232814159830f002100160cc8a06800300040cc8a068003005400280e918e230dc2b7800d1a7a0cbc0008b9b063e1a9c3c28a0d140e09ec31a8003002e03ac6d780190aae09fc5048d7d0c6222642ae80fb1a9e15fc47e8b3b0026113c1d981f5071e00ac1c081c1069a18ac41c4019995e2d8200ac005141a281c13d839b08420122002cdaf000a113c0008a0701d231c461b832f17360c7c353800d0c6a000c69e8d7d1a9e23f459d8013195e2d840134005941a281c002801d04c2108450480290afe06bc1cd8015001a034400c817f08f6006a00ec005140e0d5c6be800d0002281c31a80031a7a28246a788fd167636bc00a8bb3190a070c00b863101d231c461b856f065e2e6c18f86a70f0a155c07d875f035611bc65781bd0afe00642d58de300f6079a002c003001a34f46a788fd0002281c31a80e918e230dc2b7832f17360c7c3538785195e031c5b0854f0e6200142bf8daf0032378c06b81f5089e004c59d8d7c803328340b4816b078a194413d801701d211d41c78279031e) (ReplayFast.packedGroup 3 0xc50580011411000e504800900060014506812f000e003401989a7001d002602d800900150006000814c801f000406c400d8002046a004c0010a31001e000846c800b00040af40038a3600065048003091e281c5068421000228142c5876d04f6005c45a80eb001e0014075800305ba005c0048a0704c22834210839b000228142c5827b0fda22d431584c513660c3c029831905f60ccc168818b02da02344e681c1000e04dc447889709861bb43d384050f16248a002c7410c5613142c682b30aa626cc19a830f0dda014c37e8797066606fc0f28171032e077423d84528007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008004000088080002000000000000000049020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008004000088080002000000000000000049020000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008004000088080002000000000000000049020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 84, 87, 90, 157, 175, 183, 187, 206, 219, 231, 234] 0x48008004000088080002000000000000000049020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
