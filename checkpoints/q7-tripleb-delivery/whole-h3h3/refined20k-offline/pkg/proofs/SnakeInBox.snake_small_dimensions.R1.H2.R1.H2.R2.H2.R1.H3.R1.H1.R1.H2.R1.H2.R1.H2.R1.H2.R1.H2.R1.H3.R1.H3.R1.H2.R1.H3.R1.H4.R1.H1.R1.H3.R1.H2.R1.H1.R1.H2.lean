import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x124898))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61d439853) (leaf 0x12b826))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb8569236)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17e2ec578ab)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1762744d81b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc8589310)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15a2444688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc32835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x5602c)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xc157b2f4)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021f43a86d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744a81d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x122894)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1922a444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16629c51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1a233c668cb)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121812)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c658c7)) (.fork (leaf 0xde1ac3182b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1822844f891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c4e89b)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45688d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc4d82302)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb4561234)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f879) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c4578ad) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x123896)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x10f1cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b235464859)) (.fork (leaf 0x15224444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b454831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1d22c454889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3a472865)) (.fork (leaf 0x115195) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xba56d236)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b435865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14e29451883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3946a8c5)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee39c53867)) (.fork (leaf 0x17627c4d88b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xca58d240)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19a3144684d)) (.fork (leaf 0xde1b435863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1161b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d432835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x72064)) (.fork (leaf 0x1622b45288d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc357f23c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023846c8a1)) (.fork (leaf 0x16625c49883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb255d2b8)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021fc3785f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc214427849) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xd1d9c336)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da344668c5)) (.fork (leaf 0xd219c32829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63746d8cb)) (.fork (leaf 0x13623c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x109153) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7)) (.fork (leaf 0x1762b45588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbf57723a)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0x16228448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd219431825) (leaf 0xce595242)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844e899) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ea3945a8a5)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea35469895)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11620c05803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62744d893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c234467891)) (.fork (leaf 0x1021c437851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x20220430841) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20230440841)) (.fork (leaf 0x1822c4578a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4d897) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd5da4246)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ce19c31827) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23646a859)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb956b236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba354668c5)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4d893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x120890)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f636c6989b)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x10f1b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x6704e)) (.fork (leaf 0x1da2b45588d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11e88c)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0x16625449883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105603262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3346584d)) (.fork (leaf 0xf21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13623445883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x110197) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10315d) (leaf 0x11d80a)) (leaf 0x1171bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xcd593242)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c6584f)) (.fork (leaf 0xd618c2582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c48821) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x17a2d4568a5)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13e2744d81b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11f88e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb5563234)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x2022043f841) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xd4da2246)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646a859)) (.fork (leaf 0x15226444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e22c456891) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233448851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d239452865)) (.fork (leaf 0x1ae2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbc5712e0)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1da1b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1de39c678c7)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcb58f240)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3344684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d459835) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc3d802fe)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb355f2bc)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605408))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd2d9e33a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21a433849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63746d89b)) (.fork (leaf 0x15626c45883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec59893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d439835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc05792f0)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1d239c728e3)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e43a839) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xcf597242)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1622bc568ab)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc39867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x14620c11803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc758730c)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622a453889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11b806)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda19426845)) (.fork (leaf 0x1622bc54831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23a472869)) (.fork (leaf 0x17e2844f897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xd65a5348)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce19c31847) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646a899)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc48831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ea1b)) (.fork (leaf 0x1622a452889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da394718c5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb8d6a236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1f63cc5d8b3)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba35462895)) (.fork (leaf 0xf21dc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5382f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c53867)) (.fork (leaf 0x1b62744d81b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619431843) (leaf 0x120810)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23344684d)) (.fork (leaf 0x1d21e434865) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4e891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f636c698cb)) (.fork (leaf 0x19a2444688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1da3345688d)) (.fork (leaf 0x10d1b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5d03a)) (.fork (leaf 0x1da2f4568ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22644a889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11e80c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x116a2b)) (.fork (leaf 0x13625449883) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb0d5a2b2)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43a83d) (leaf 0x131832))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd0d9a244)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3346588d)) (.fork (leaf 0xe21a433865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3746d8cb)) (.fork (leaf 0x11e23445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda1ac32863)) (.fork (leaf 0x1762d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f460881)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ca31452865)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x128649276))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xbdd742e6)) (leaf 0x37c3f8600bf1742d84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6384f)) (.fork (leaf 0xfa1b43284d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ba36c668cb)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1541a815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121892)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de344678cb)) (.fork (leaf 0xde1ac2582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f636c5d89b)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c69893)) (.fork (leaf 0xea1942a835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11f80e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c2344678c9)) (.fork (leaf 0x10616f) (leaf 0x12a824))) (.fork (.fork (leaf 0x109147) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb4d62234)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043f861) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd45a1246)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346584d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x19224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d239462865)) (.fork (leaf 0x13e2644b893) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbbd702de)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc558a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcad8e240)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xde1b43582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844f899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d459895) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69853)) (.fork (leaf 0xf21d42a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x79072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc357f2fc)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x202384688a1)) (.fork (leaf 0x1a625c49883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3783f) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1941a825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd259d338)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6589b)) (.fork (leaf 0x15623c45883) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x87)) (.fork (leaf 0x1762bc558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbfd782ee)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a228448889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1f63cc6d8d3)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c63897)) (.fork (leaf 0x106a0b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee15c1b817)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2744d895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xced96242)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de37c688cf)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12789e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844e899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e27c4888f) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x10a175) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce38c63867)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc758723e)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c234467851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba15426845)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd5da4346)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1181fb)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb9d6c236)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844e821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4780f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1da394668c5)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x19222424809)) (.fork (leaf 0x1de2c45788f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b627c4d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc9d8c240)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3346284d)) (.fork (leaf 0x1d21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f89d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f636c6589b)) (.fork (leaf 0x19a2744688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1141b3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x6a054)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a473867)) (.fork (leaf 0x1b22844c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc2d7e23c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846e8a1)) (.fork (leaf 0x13625c49883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021fc3b86f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xd1d9c244)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0xd219c32849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19623445883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x85)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11d88a)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1b235c6a8d3)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c2b837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1de2fc578a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xcdd94242)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be344678c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822844f821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15e2444788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1da394568a5)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1762744d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc658523e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb5d64234)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2022043c871) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc56831) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd55a3246)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ce19c23827) (leaf 0x12589a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x19226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1b235c2c857)) (.fork (leaf 0x1622b448831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2ac5382f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcbd9031e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac3182b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d459895) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d432835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b45288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc4581300)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c66891)) (.fork (leaf 0xde19c2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1131a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11a804)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2022043f87d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc568a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x123816)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21c434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc32855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x4f01e)) (.fork (leaf 0x1762bc5582b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xc0d7a2f2)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc728e3)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3646b897)) (.fork (leaf 0x104a07) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2844e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x122814)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de3446784f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17a2ec568ab)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b235462855)) (.fork (leaf 0xf21dc39857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc7d8830e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a844))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb7d68236)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b899)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c27847)) (.fork (leaf 0x1822c457891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4b81f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x124818)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 2 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a9a0fac1f515450b6616c8aa4826704cc3358aa8851b2a7449d85bf0bd90a26146828903710a3e148828e866f1c14385831e86632a8c10381fa865f19dc370432d90de21a40e543259546058c0fa43238be22a7218fc8ef063d0c860c488d1063f23cc0e5431b8bea2a72147c28f03710c663758b3b0dc90c5e1dd83d515522984177430d81fe04040e34305899e024c0d742f195ee1cea177c7c113be2662175c891112a0712174c313062206e2169c1b715de06ca0c4caa7119a062446842cf861e0c340dc42cd85be0b940e342c99e3e3cba11fc23f1af90b1e11f8d7a858b08fc6bc42c3847e35da160c23f1ae907fe0ff8c9a857f07fc64c42bd83fe325a15dc1ff19290abe0ff8c928433086464642ad8432322a155c21919110aa610c8c8685470864642422b845631c214ec22b18dd0a6e1158c6c850f08ac6354285845631a2141c00b18c10a061218c0884ff090c603427d8486301213dc243180509e611a8be6847708ec5eb427784762f5211ec23d1791091e11e8bc684372ee4123821b175509d61238ba684e32a641384259952a09620a1ca990285020654a808084af095c3e28aa884df2a7c04a839f01e109ae3758b290dd109a623582658cea1ba2130caa508be09b4168425f8dde198c35d425d8c6218cc55b425395521efc4ef899a84a31efc4ef87f4849f07542bd889d0add03d607a8a9e849b363c6c882458fb609bc552423f9ae200046b94027953e03c401380f684732a8435d8b1f0d7108de5ef8be100ff161403f8aa6845731940f08c668433320433c8c82841b327464f820b8d2a2a820ffcc8f03ca324205dc5c101762a8a070cc51189e308c5738c2481b730e40708c3a8017002c6258c391876038c00582410486312c06d8bf91812306c0058243046a312c06d8c4d186230cc6118c25182e301c1268bf681c730345728c0e81b730ec61c8bef15b22fc2005c24f01b6090c605824117fa08fc5f6823b17ba038c105820d043208ac0ff800b1e5a3cac5b6400b80162dea0ffc1ff171108ae11b8b92843308ac5d0420d84322ec2105c20b1781038e11c8bce81b7090c1208235047608f460f8c21181a303c6048bf917f62fbc5f88be917ae2f24071821b041a2ea45d58ba51732036c5cb40e397722ecc5da80e30489093e1218241046a30d461b8c23184a092c60d8c0917f609365f38bdf15a22f82125cc25184630345708c0e848f091c5ca81cf172d091e1068b98848b182454f424397fe078c6004241846a08fc5f542358482090c11a821b041a2eec5de8bb517522eac5d28b9901b22e5a121c23d1795090611d8bd8847f08fc11e8239179908fe11d8bda847b2f0c0018bc484772f440ea8bd28473082c11a8bbe841708641058bae843308ac10c8b9e845708dc1158b90846f08dc11c8f2b1e522daa11cc00b16f108de0ff8b86846b082c10d8bac841708641058b9c843308ac10c8b8e845708ac11a8f291e4e2da211ac00b16ed08ae0ff8b848437082c1068b9a841708641058b8c8433086410d8f271e4a2d9a10dc00b16e908660ff8b82841b082c5c5820d04323c8c7908b628433002c5b8420d83fe2dfa105c20b041a3c947918b64841b002c5b9420b970207fe54c8b7c80172a545b7400980122c7400541ef80122c6c00541ed80122c6400541e980122c5c00541e780122c44005400780122be40054005800a2b1c00341e5800a2b1400341e3800a2b0c0034003800a2b04003400180022afc00141e180022af400141d580022aec00141cf80022ae400141cb95362a5c55941c795322a5455841c5952e2a6c55741b9952a2a6455641ad80162a4c00441ab80162a4400441a5951e002a0ccca8d0015065e538800a832b288c00541939442002a0c8c96b0015063e4b2800a831b1fbc00341898fd6001a0c2c7e5000d060e3f1800682fb1eac001417b8f52000a0bbc7a3000505ae3d0800282af1e6400541558d16001a0a9c689000d05463438006829f1a14003414d8d06001a0a5c67f000d051e33e8006828b19ec003413f8c9e000a09dc64b000504de2d48006826b1694003412f8b46001a096c5a1000d04ae2cf80068253167400341278b36001a092c599000d048e2cb8006824315a400141158ac2000a089c55d000d04462ad80068213156400341058aae001a081c555000d03e62a9800681d3153c00340e78a9a001a072c54b000d037628d800281b7145400140d98a26000a06bc0070a22001206ac0070a1e0012069c0070a1a0012068c0070a160012064c0070a120012063c0070a0e0012062c0030a0a0002061c0030a060002060c0030a02000205fc00309fe0002052c00309fa0002051c00309f60002050c00909ee002a04fc2850009027613f8004813709f4002409984f60012042c279000901de13b800480d309d40024067847a0002032c23b0001018e11a800880bf0534002405d8296001202dc0a500090166051800480af02840024055813e0012029c09b0009014604c8004805f01a4000402d80ce0002015c065000100a602e8004804f014c0024025805a0002011c027000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2a742db83d686770cec552436d83aa0db212fc25f15411396113879284a3001412844e3878e2aaa270c5d30e26093a1afc35f15ae0d6226fca9d0bde2cb418d41fb95460eb457881fa87370e6c54f40a783c6029a26ec6bd15410c9e1938aa689b700043d644d383d22892261c999155112f600287f48977216c55241ef83de139225cc5ed153912de2f58a9c896b17bc54e44b383c616aa258c8d3154d12be4678aa6895b234455344ab8006157a0f3c1e712d912a64318aa4894f217455244a390be2a92194c329154d0cae1958aa68763079c1d8449f83ca1a3224dc1d500d5125e0e7803088f707a423d40618006018224ac1e10cad124e4cd8aa889232674554448d8d722a82245c6b31541122635d8aa0890f1ad45504485933e2aa216dc2db15490b461688aa48907265455440f381e62a7a078c0f1153d12060fd8aa283fb07f4551447f8c322a7a23cc1d50add11de30e8a9e88eb184c54f44738c362a7a22fc75f15450a6e30b8a9e80130024276423d9552282420783f081c70a6c0718c5918b6314462780e108be038c62c80e1189e314462d8629153e30ec61f8c29047a303405d8c0e88bf2a740838a9f187230fc614823d04fb30342e88c0e81c7117c13e8c3b1872038c13e8c3908ea117c239823d1856304413d843f046e09dc123845904ea2e8c5658ba488eb09f461c845f153a309461484730479038e6118c2901c608f2239cc0d015e303a238c22304010efe71a83bf1c6d0a4e14982950371020654e807f010111be66786f719a103de07b8a9e88db073c3fd85430a3d11ae377826488cf0c6420e86f30395118e481890b156d116622c8bb684fb09f4621444388863bda230c4431de9117e13e8c44846f08dc5f1443f887e2fca22ec095045a06ba22dc19f15d6068a179cde305ce379216bce3511ea38da15cc2b101360aca15ac005038d0a0e6ab82271aa909fe6948d071a1d09e66f188711bc9092e4828ab6848711ac50b8aa484830ae456482b4846b23c44768ab6844f1e341138aa284570b5c552421995520eea0ffc1cf0a3d04ce0998aa081f7227444c81c481bf2a7c07a8ad701f5036e6f182f31bc9002e22d845d03fe086411d8c7f045609fc13c800b046a09041218c61189e318c606824b01b6303c6068c51189e2f7c5f080bd0bae2a7206dcbe717f6036c6078c0d18a2313c5f78bf101be17e454f40db98122fdc6038c1d1862036c623427984f2305c14180e1185909fe14180e104fe30c4624800b18c511761068ca888b732ac65d429d841a329a11dc29d08b609f4624823b04fe30ca22dcc5f04fa310c61c8c3b18ba31445748c4e84fb08ec6178c2d049608f610d8c128477086c13c8c18843709f422d845d047608f422c821a88bb08dc5f2445b887e2fd222cc459153e2ed42a38bb288b32ecc0278bb4800f358c0038d6488ab36740028d9e88a736ac14b8dac8893112454f8e67074a3992224ce6506fe399a222caa1088a2aa47638a0b1d911116763844d1d91110e779840f1de1110678781ef1e210a0678b80091e3109fe13c8c1d050210fc1208bf884f309fc220823704f1110621f8bf6846f2f7c11b8a9d00fa2f820efcd1b03be347221fcbef012e2fc221ecc4f18a2190c31e81ca887337746f88df31bc637946eb8b071b9910de29285ec886b072c0f181c688671f0446a442b8a561af2213c6750dcd109643988790395108e33c8097035d044e372841d0226072a210caa913362d244ce441f91962a9a20ec6e1028e1b9220dc30305f2071a20cc3ed011a071a20bce351c6e0dac4868aa6828706cc0d7805f028510562478aaa88271e24309408586aa02141ad44118d6e2a82207c4a71555103654f8617024a102e31181ca8813111c2278ab4880f2ad410f81bb0365100e2f98a9c87ff02c405981b887fb0f4c1e881b887f72a9416b82db159a0dfc54f43f9910e22340e54297900a0a5c55243f7954e23445a488d2824b2a7c30b81250c250fd616682b287e7233455343f1932e2aa21f7c1bd03690fb60d781b300be0f9e0df81c687cb18fc3208ab687c727844ee89db13be072c31c863b156d0f8675589e31d590d5e18f835707bf242448781ca87bb2a9c0e58575063e234a1edcb3312510f6637f8ab68343067456781a0809f013c2a48aa487af15e42f643d58e1a1c2c55b43cf8ffa07121e2cef909b23bea1e1c67703890efe48088fd03950c5618a85b307250b5616a8aa4877b335467343b99a36070c68e43b78d1e0cba1dacaa30d221d7a1d9c8d5154d0cee3ec8a1506750ebe55086ef0d1e196435c43ad83ee2a8a1d5c65f0cad0e8655086c70da61ada134c46904d10e6e091812b0c310e5676d81e91db90e4e3fc892886d738d41b58e36871f03ec54f434f8ed20d3a1c4c307091d0e1e7038e1c870b39c40f38e7287073bf41c141ed83da3c1a1c1c1ed1e090e064ee89db156d0dfe4b083a115490df62d985ee86e70dcc30c437795421b0436686b686e72c9430d436f95421adc0a686b486db16b42b743698cca072a1b3c4a5091d0d96388865686c71294247435d8de21bd455b41ed9e0207b47814351953e151454f87890b62184a1a7caa30efa07da1a6c6e1167a1b8a1a1c86b10da2ada19ecaa10d6a2cf4359433b954a21745a8885a86732a743b4828c83f307e455143218642)) (q (ReplayFast.packedGroup 6 0x2aa2088c38d128a2a9a082c111020a12da043c6ef0cea1b8a036c08700d91816316862b156d17a61148a9e8bc3380c70d8e2d0bc10bb617681c6848f2a8c11085e884371bbc0e540e18436038412346019bda17fe6e08dd686f738d41bd8e3687b30f640f38ab68bfb16440e245fb9d1e3a7a1efce3507be38da09bc129024612b2096c137025a12b2097c3b3025e0fca2fcc6590929178628e84fb0a3e394429982c30bc1046e2a28a9e822f314462781170236071a2fac495038917ce70c85f19c5a3902036c06d093517be7208e508bdb35fc12a8d808bd72a8c11485e982be07d22f3c22303e917962438103091117862a58e850bb6177e74985dd9d463aca2edc551087e07b4280827507060a022ecc68f0d2607122ebccfb1a1d053e1f8814f0909148e29181fe8b8311dc597829a8b5f14b4311840289630c7c0e587bd096116ae54f86210b1e11fa2d4caa70f8629841f945a78b2211e22d2ca9d0b061dd425c45a389ae050422e45a18222041425a459f953a18842be83228b3b2aa455086691416124212bc7650769095612b8255154d166e0d88aed036516660e2858703fd047608f811d1569165e55584cf06cd165620784148b27149c0ff4589837a04e42ad45878d3a1a6c0e24585953a0f8c2ae852b09bd15d604b809508e915c65548ab707022814249456f8f0a1e3c1c0456d824a0a6c088855c8ad7088410041138976128c0c181128ad31a6434b81c4826b14a40ff408d837e02340d84127824e04d423f45678d2e0eaa2b2ca9d0afe188419145638b9a2a7449a857f0c421da4191456192e225cc0e2455f82be2a843b2820b08bd13be4b884ee8abb277c4f081ca80ff01fc54e455b836a2b6c0db44ef8f7213ba2acc21d045e2ad22abcaab094a10521b3c36715550fbe049806f07dd155601a8161092d154e2e2847889ff1f4c26d44fd926e0e3455344fb9c82390c1b58e291c16385227cce111c4913de6f48dfe88b3001c6e944559b7a374a160cdbd1bb10a0e14182c088a7348469a44459a4234ea181c3031a15110e67b8d0a888333dc68842af855e339a21accb1198d08361068cc0855332c46604277849a11546f5424d800e114c6ea4007849a09dc15480071b0d09361268dbe84ef101c13b84ff1a99101e1d484fd1a6d0ea61b284fb1a450d9618184f91a190c0e18184f719f10c0e157845919d10be624e8499080d0abe15182af19ad0a8e10682a319850836142820d196500c6007800d039e0124144803080d70754058807100d50a76181887711020be421a41e18d3625cc0f086770cc20d92119c7970f2908561198214810708cc0414273875209ca10dc21b0539091e10d8c3f048e111462b428584360a142208c40872b0e5422144498892110a281c3950a05154622485028a9f3a9c75c454d9d523ada2a5cea71d6d15267438e988a673a1c74b451f9caa0b1228ece331c8d146e7188e468a3338cc72245179c62391228ace071c3d144e7048e1c8a23377c6fa450f9bc237d2286cde11bed142e15e8dc8847f350411f45099a8608fa283cd171a550afe68c8d2c855b33c4681400b8016338214ecc3f0509086e14e821b18290a766088c2a85033c2414042759e123c32071c0e31995002e071800b199908ee13a8cb481c7141c14e82bf055a038c11d8c7c8a0f09d465c450584ea32da140cf0b050107b677f81ec88873bbc22145039dda110a230ceeb08c114067748460872b3b141ca44499d860e5221fcebf087d0b1e75e82c6858b398c16242c39cc20b0a1c2ce5f070a11247354385870a39da22acdd108a709346dd42bd9b1a0af215dcd8b05750aae6c482aa85833614154424d800e0b042298d83049a364a229c4551b410b062298dae847f354c11f42879aa20a1a13dcd4f04f50a0e6a58276800f13fc16080071a920a0c6ac4007800e359a27fcd3309fb347c27dcd0909f333d427bcce508b3334c157ccbf05470834657428598aa091a106c445041a0abc1518c7718a60a12106c20d1941111661e84419822309a11bcba5046d0b265d1823685030b2414084411e290a061408f1c85930b2422284411e2511161408f1a872b0e5476c84451d9d0e561ca8ee2887f10fc76b84451d9910fe1ca8ee0858f0b1c76a84451d950b1e1ca8ede858b0b142248e6e858b0e1473d42c38586112473642c3870a39e215ec2bd058609346cd42c388aa36a215ec4531b6d0aee15d82bd049a366215ec4551b4d0aee2298db485570aac15d824d1b2d0aee22a8da48557114c6d942a985520aac1268d94855711546d142a988a636c211fc23f05520a0c6b042a9800e35ba143c2c7050e0a0c6af4287800e35b213dc2c504f60a0c6ae427b800e35aa13bc2c304ee0a0c6ad4277800e35a213ac275057a038c63d82aa84eb08346524247848e0aec154828718f1091e1068ca2846f09ec21f823704ee091c13a845889eb14cc01c8a9c87830f044ba8aa889e73b441218ed2874b396c72c83a51cb20e3472d43a5926e2a9a1bfc37f074a2a7a1ecc8f111da0f6418f44f183aa023c035424b9c6a38dc20b824a89df000440087d50f5913b6553857f12062342213c6ef084d13ae0ea806f00d510ae55086f3085513a60ea80a9011e01aa1d5c1e10755139e0ea809300d50fbe0ea806a87cb04e41f743e393b627741f283e287af) (q (ReplayFast.packedGroup 6 0x11e2028c1c707ce01e402a805700a2029a39ac2270446046c37241f783ee2a8a399caa7126e12b22f3c5e715451cc6551820707fe0eb2395caa10a561caa397caa10dde151e3328488809f151c0278a9e8a3f1f0428f472b81d2194a201ca9d0afe188420145ed881e066a2dbcaa3075a2b8c0fe42bf857e341c689456f896a04ac25c456d840e08020cbc3f1032e124a1dbca15076d14ce54f856f0ad90b165548381156e296426142bd858a0af2155c2c50a6509ee13d82aa8a93038c66f42bd8b6e152215dc2bb0bda0af46e547298576371a38ac2bb1b890b0e72982c28dff0dac55383df0e021bfc12545b5815e16d454f45d1815e174454f4211954208443be8a9c8b9f02bc2e78a9e8d27032438a44db8f96136a2d3c88f0af6169a279caa30f1213ca2e5c6930b95196606486588e4f16c43c2862505351676225859c84af095c55145538e2615ec2a9455585221552177c2ef15511c9645485a68e4721dc20d88810bb511b6294846c8d8f1b1c55147218e22197434b84948b171c4c2c585730aa513be44c84ee8e3f103c20a425984aa096221ac28308691c761c083e30ee20c8a2e1c679044606da1e4c3c9079606e224dc0b70935080e22b8465040507e655583fc816b24a41ed81f90b8602d454e471b9ca20b0a38cc5450dc11c5638a8aa88413012c24b42038412080c55a47178a86044a38ac55d0cce130a387c66109291c364ef87d113a10db62bc836c8e171bcc37340bb816e02e40dc40af815e02ec54e4385870a14ca384c04905d11c0e6dc8dc0871f0bf41808ab481ef2a7c07b8acd071d01460288053033d19b671e82c98cda393416446fd803e00641f380890b3501661a58e2080af015c02d819e80ab015402c819e8dd3007c00c822307d9086e54e8323163e100a0a9c6f30435042e0a981ca803b007c00e8c51189e045c0858a9d0c522a7a2f7c5ef05850b2e6e782cb1b990c066f183011bc9136e2b087b309b50bf66f282fd1bc51b8e6f18b071bc91b6644f8307154d1b5e40b8db88dab0c1c55343cf8ffe0f3a251caa512b2151425146d3953e256423a463d820e18f454e46d1954214c43be84868d9f343c692460f953a309430746cd887e177e2db85de887310e432046138c262a9a1f3c1bd07cd1b2e33a8a150dc62d0437342b9914a22a40e240cf82ca003414880350d79033606680cf05720c32363c1fd15be07d2361caa504562bfc16a437386e62a7a262c2230382131404a81b28d7f02e424b46bd83720ffc24b46bb8a861ae634986b78a4a07fa236c69308d91ad668d86571a391ace048849a8d6302a405581b88d5f39047598e511d460b0c355c5b71d251a9e04a835886572bec19545d38afe072a1adc5d50ba60712078c0f115ba03ca1acc35b15fe0d6234cc69915511a8e4eb8b3b13a11a7e04a835a80ff1d9c2c184b880fb01f403f469989862cdc2424695921e1574346c00306ea071a1fac28b07e91a2e3eb84da8d1306d456a81b08d0f08440cd46858d22122219cca9d0a620ce2341c09501e5009e3418027010a071a057c0af0ba22a7a2e3cdcd154a37b46f782791b7211522d3c5c70b4d1a0e54f80ff011603da340c39f012a0d52205c621081519fe2a2829a8cfb2a842258aa90cd2282c243467b94160a2c21d4671953a16d4191463395560f4c16785568c1f0384142861d187117862e486990a8204d22edc1e50395147e553860f095d13ce2d8845e874b13cc1d286331be638146f685e08a0b13cc2ed444989e611221c2c3a50a3d0b1e27982c685930e941c242838592141211bc5ed0505001e16485ed046e001c6ec42ab8bda0aaa1d4c2c9046e0ea469d42bb8bda0aea285c5ed0a1508ee164823a81c70b24071424d859217b411b824c88b308dc16485ed08b10c0e164823706050d96164823706c909de11b82c90bda09dc6ff420d846e0b241064407859208dc203466f846e0b241d48d34855f0b2411b82ae85470b2411b82a2850b0b2411b828481c30b2411b80e0855b002c156455189e615421cac4f30729140e2798502887f13cc21f45498c661522299c6330a650b0e1d282c2858b0e9472b82c48cdb18cc74145b78c663a120aec5b70b7607120acc15902ba06e2335c16302ca06e2331c3b91a4d196654f80d10a721032328caa1085614ac37986508caf1d243a281ca8cab072c2ae87cf13a503d654f839f01ee03d4048804903710ec632283b11569194e55084dd0ca32cdc208429d9bc60a746f24613926a184a327caa50a8a285425d42d3844e0b4a0fdcaa3040e07ea247caab099e123a314cc510c52313a0d1c1330cd2068a326caa302be08840fe464b954214943ba84868c932a8c11180ad0901191e11b82c9054611bc1de44fd89fa24a2322c2e105c62ad229ac07b00fa0fca290c5350a4207fa320caa505e637c231fc2f31bd918ee1bf895905a118c63b4807b1539002e1648cab0c62002a319c3c11cfd0b26639813318e908de550823709ea0b22318c23b01c512c62588aa68b97172c29f81348c5b00fc01984968c3b31440838c4e8c372a7c4ac8aa48c33171c2e581c48c2f11fc07384748c2b18943138ab68b5f16bc54e46138b060fca307cb2d0765183654f81cb0a76103201ec033007a125a305c7d913b11826551815f045207d2226caa1141219a419e438d889a) (ReplayFast.packedGroup 6 0x22861dc8d2486e338d471b837106f22ad244dcd3d050d225e66c87f4912737b43ff477d83ca067239cc25d0ab90bd617a874680b70aa41de405380a6016c1ac45a98e2a09ec18543b395521f0c49885a914c21ce43be83b2911b04f422e47239bb614341c38db91c4237041858dd71c6a38dc1d2890f1bc6376c28683871b7238846e0830b1bae0dec39183a48a0b388414e868d1be2145c3f983851c32152c716850491130ef467e4887812e166a138c08506aa091413848838b3602141f348818f121c6243ec6af038d176e1de844288c338d471b837b0bb50e0e230838289ef11543cc84f68fcf370c6eb45db921e176a0d8c7e7036121e66f687ff1c29069e0d381a906a918fe31f87fe826f2a7c310813708ed21de2ae89d28d5f2a9413182df05b11416357850490e734e413d4871877a33f468744bf812a1d5224cc4bf09321052300c6010ffd101e20382368bbb152c35585dd0a092196122835490c71bbc332848c872314f4372420f808e02ac2aa403580ae07142a081fe806300d401840f1812a03c20f7c20f072207ba29bc0ad040e11c2261c5370985218624c819e90bf07142a9c5910aa5116622c82f309ed0d76533835c90bb03c454f41cd9a36073468e44198b12106242dc545076d214e295862309bd119e23581cb0a72119a428ca67156d213e55086f30a56104241fc5bf0b66179c54f48399552072c2ae814d084120c64ac892881f303e41914827810a0fb2300cdcf154a36e41798600904b24d425c481d863e15fc1fb4217842e080227fc7b909fd1fc62c187f090370e142a543759c6a0dd471b463f9b9e2a946e18dd70c7d1836068860c8d1b38d471b837b0d1a0f7a40ccaa90f821f1240ac51f0ba5076668d81d91a39204e20586590a72204659784768077039c08486e4806700cc01d480d88b213da18ac9590629202671a83711c6d12de07384b6900f238c25648058f72184a323c87703951526447895312511406280838289d724d444783c58b66255c494430b86160f1427543a586160f141d240af99c602bc3234505878a141227bc30b09ed001e67180af0a92001a1d4c0af19c60ea228ac30b0a290e1e185838688b302bc6718458860702bc671830286cb02bc6718364841b02bc1064407815e338c203466f815e338c33742af815e338c15742a3815e0a8a070c0af01c10ef667183bc855b338c156400b99c6002c6788d0483db0f140f64383878a0e0a3ffc30b1c051fde6718cee8feb338c67547f3861638123f8c9430b511fbe08284a6807700ec24b47ed8b62102c2fb42778cea27843cf4155953e16c44ae85ab0c19052e0a5815513a50936671830b015e093427b87df04ed095e3d382568fd7095412047e988861116222827a8fcf19e437047e592b20bb21cec39d00111f8e09281128fc31f0c1d947df9b9a1b8c6e7427f9a2a09fa0eec32316420c6a0ecc1dd03b2071a256caa7111e24d425646639a0e344c33147dd9bc60b9c6f247db8536178c0ff47d38cf2156a3e6c10f01e51f2e3558ea28f93200440181c48f8f0c2415847c59552277c24247bd9546088c05d848089eb114c11b430989ea2a82035c093061201aa273c1b907fe0ba427346bb8b7a200c35d47bb9552277c34c41c99a36072468e47b599e60ee467d86ce8f63114421d460f899e1172142c0af153e30e431482a284fb02bc142860e815f3034607827d015e2a7a3c0ccfd1a1e1e023d7c4cf07111ba604a86e88f5b1c546ed47ab954e250c2c1841e8f53133c18383668f4f1c4438981c483a70b340e986448f4b2a9c20f8b59095d0a1614280e10c5230ea1d9caa712620eca2e5c7ff0b951e8e490892708e91e860af856a8f3f274c5a789d48f3b157433284208bb70dd448485da89af09b426b86808837378c20d8de48f3709ec6928d388f33378c391c7231bc91e5e49a858311ad09ee2a4827a846f152411b42878a920a1a284c5490a1108fe2a4823e849b152412644598a92116213bc54904ed177e333840a8bb7176c0e34113954a2564089402b805606ba017c02b005e0d52289ca9d128614c425c44eb9b82377421c850d1c0a144c70c85171c5a0e14720854b0e36177c28244399bba10e2048c313012213aa3cac2d71c41164e29f85928e1714f438544d189a213344e7479388a2112c21047919546193456f82468e2f200c38b478f8a8a1e2420e478d9bc622046f24781877234923bfc6911541120e228844b0905042e2f2810b091107be24e81ee8a87200c2a184ba8efb230445e83f08ef327345ae89ce85db24c43fc83da81b7378c6f280db05d9137626e8b23091112c606880d509611dde49887488ee31d843b58ab68edf14f437986e48ba7174c553475f8a4a07123aac2230366017c0d7474f8b2211d23a5c22703f9174e2e983208a3f2a9c477851e8dd3088c0d7408981121ba23a4c95307251d1e0e081bb15691d1633c81b487f3378c1fc8de488072a742018b1f0ac915266a382111a89038e2a480e30e823312071c0e319b91d066678cd115ea32f2185cdfb1bf20c2c44f8aa68b2716ec2c9424f8b72093a39fcaa90cd21f0c31ac4830c5f2d741f845c593c22a9c2ae857f0641148e08481ca833b18bc31a81ca80c7066c031819c89871ffc29140a79552130c5a3849080f30eec55540578b8a17240e240558af2)))) (q (q (ReplayFast.packedGroup 6 0x3a2474d8e211c923b9c2348d070772133c3d4848f0a0e25f42c485951c16026c34c89e10d1a3aec65589771a02198c44d82bb05422aa411e85e102390a866dc8715061621cc3da866903160fc42cd867b012605841fe411d8cbe03ea08cc97719fe198c3da85a8808b0a2c022410b94fa29dc55485cd09de2aa42b481c50cbe124c4ef855d098e042c29d874d05350116489828301c6002c2348cab12ee340415f81ef05e63aec53e8a7700d2019c1e989651a5e0eec55483c707c23a2474d83c11c92173477382550cc6133c3d4889b0b12011470582bb013625641768db90e2a1e240aa8161041e10ec61c82a10532111c08c8959108e212c42687a3024a0a6c21184c713a50466494892b126a309439c81c103761d1c08e83971c4225bc16e88d5067e04641d8411d838206ec08e8371015e23da39cc55b0b3619e404b857508fe185c42c885513a622fc2ae455794c219a42af867b07e1131e4ed89dd0e7105563d48e0b0a1e0e1c26783b91a0e0eec55483c707c23a2474d83d307823b9c1fe82e90122024c247871f1872166c34c87bb0316278467987b50d1a21cc6e08557087238843fb81550a3230941c288c90e3639047178e1511260b0427a8443073b0674057436186660cd4168416d87762aa41e983c107fa0ba40ea848f12f2197c11e4069898e0e72022c469099e0e741e98045009623541fe82e9013a01a41828093093205b42cd8361087606ec1cb8408813725b4361809b11a925f626783d3008a012c46a83fd05d20274049835892f70a64361422b848a1f64115497992620f3c49443fb80d2026c1fd46cf99f61b3c43941ef889e07ba4bbc43508de225a4bac65f07e125960af896492cf02b44b3496f80d2026c16e4131837a04c22fcc6730bf103c654f839f01e125b6022896b85ca1b0a4b4ca9d0b7e1da42b1883f0ab9056e0ad81b8826304c40d0496782be08a42b6466187ce166a0daca610cc21c3c2c187670cf20bc40da48ff9a4a0a1a296c71511fd12d654e852d0c4612d24aac27d12a925267148dc3129125961ff856c91973a247108e2d0a3a232a4b1caa907c23a2474d83a51192388438d82d71c811eae5ab87aa92c337c428a495f84f236e24aac435112d25463e1882e8bdf0f7c2f7494f818e0f7a0bdc17b038924364868e4091472a946e782f31145253618f87010469046e08d86d29293375c43c49478b0630924a2c9350fe21522279c4f31545250649a883091f32a7c3c48aa50ff22a7c2e689590946151447c493f954a1f644ae864e84f7341c13d493d850e0aea49cc545024924be3c4869b0b0e015c3a748138192204a3f1caa5153e1e244ac87e291871e24461492d8e52376a2f9cdf10be50b0e71f82c287f3185c18f40db81b60fe2493c3d307fa1ace17486b2924b0e0455b8a03092517d62c385f489e32a7446e84f0924315bc0e548cf90c61454467469f899e1a7a418c5b310610a0632d849483db07b4140491d93c2127a465c38509f6232a48dc675139d244e070827d1872308c488c091041e0ff2486c8fd1c5911c605d847086c70c1c1b1490b953e09dc4ab879f102616ac2ae46fb8076072a0cecc51033a313a37cc6f90df62ada279c0e104fa30ec612876709e5240e07082a89203163c30f48ff9bb623f66f887f6915f22bc70a4557801a3b9c18582e90aae382a08ecc51023a313a17dc1e105f523ee01981b89143254c176406180860182448ccf319f6110445042fb89de0d6a17ace2f1c81074e3a382fb05e907460e981d10c89174e06980c70ba51fce75589e31d591b96333849e8a1314e437244db817e030c26d40cf8022003c06742bb8a120aea11fc23f0575142e284850a84eb08fc28541ed83da09d228ac7f30a29218e3f98e1a8fef1fcc70c40e381c61fda143cd3f050d1fd666d87f48e2f1c5c552431592760c52429c3fd1555126624c8aaa907f214c54e47fb90c62a8227fc89109fd1fc62e8883e8f531ea455547358f5e2aaa258c0d70961164e34e85928a87150c552469381a61a4a109c2210e6902ae1088212806302ac01847278fe22a9a0eec1dd1539024605480908bc31fec2f044538e4e2a7a11bc453046d23e6092832c91ef341c33187810b5334f469c82870b512186037819a823f3144627811f023a1d1c43048f593c219cc3cf41e787c6079c1c044f1953a0f8c2ae857f03b901ce03984f091cf1e7c4eb8a6f084519be337823691bb1db43b1838091b706040da46478c8e22ca46ccd250889235e683878085eb0bd41f348b3863e157445981ca90272a7c0688812875300141f3427b875209ea03fc07f15392356267841880030004469c5b90b7a0712468c0dd0389204654f840b10221032467c517119b38b41c28e4111971c6c464ce9b15523a241f085dc918f0ef422048c5926e0e2c1fb479794c21e5a229c3030772114a38ec71d1539230e29f86e0917f18ac1c048bb91ba23843bc48b38fa21f0425e45f38fe617cc38d48b1812e11fa3ffcdef0ffd22be6e088a28efb31440878c4e822f3144627877d022d22b61668240915714f437348a980aa071206dc1e501b51b8e371823681e303c454f48a78cb2072a43dc0d701a2035432a478d9bc621ec6f246e38bb6114a25ccde31bca1e3432340f981f212e22e3c7ff0dc6171a451cdd71125047e628811f189d) (q (ReplayFast.packedGroup 6 0xaec17987150a1e0e1c54f8aa907c23a2474d8ebb1dce29f453b8e4907be047c54f89571c160bcc61c8aab07762aa41e38ebb1dce2ccc53e8a771c920c7c10a891907ee0b8c4398dc11bba02ac41a884d1166163c0958472842b0c7c54f895705ae30e41dd8e8915520f1c1e08e4907b613ac4958c2503a221cc6e084391bba1fdc05585190fb20e14464871b1c8238bc70a8893058213d410a8aa918a2313c0ce86370f821f144ef84bd10ea0b8210ac0af088633cc3348a610842096410a8380823f3884185851710e60e143da81d1023e19a45308c251b9e108412c893509da25644188381109a114a1cec0930cc10a662b48298872f0f041dd83c706b206746558e891552074405788731b8210e43fb8519070a232438d8e411c5e385444982c109ea110c679869102a60da63b2866909110d66554866513c21082171c0e112ee1ed44a381d085c3295c55b41d181c225dc1dd8aa90f6a1e043348317073905b608c8c3901c20a0c0718cab12ee340433183b91a0e002c2838aab07a20f4c0eb8d2f11360aec3d48e0b05e62a7c1dd8aa9078e0f0475d8ee7166639243e18a090766055467987b510e61ca428783870fca373c6ed8df101561fdc6e184f5088605b4068819d015e30943b481d082db2aac1e383c107762aa450487c302aa3a247738e4907be0b8455583c107762aa450487c302aa1ea4267846912ae1ddc18f816d0fc2012c033871e85c3146471088cc83a31a4442741199872038414180e308d232ac4bb8d010cc60ee4683800b0a0e2aac1e883d303ae34bc44d82bb03de1ea470584cf153e0f1c74d83bb07823aec7738b3314fa29dc7248029113e248c24784990e3e04746dc811908a2090417182e105ca0b7c0e84119913a22642b4888f1c4234bc6558aa907c23a241ac852101f6197c21085e513b61d84125811886b32064070828301c632ac4bb8d010cc634bc44d8715113a22642b4888f1c42341c55483e11d120964069819d07be23dc08c830b015e21cc61287b50cd2192c3d380fb08be089c0da41d18ab2235208ec89d113215a45ac8aa90f8628240e8811d0479075e0af83ff044215b204ecaa9013a295c0eb433f8f3a22ca16dc5810e75074619f852905ce2542022c04503a1098e13182da867f178419f4347911e295c47887e0863b13241d3800885ab054c37642a58de6123205ec8f10179096e45a88b70d31076e53081da8233341c11d80e30ed21d946128cf304fa046212ccaa90aba124440c8368842b1e142c7862b08fd076e5548a090e7d00a60148aaa817b23b418f852f0179014e02981c683af2aa434c89dd0139056e3178482815737c43fb8dcf1d12228c6eb8e151c5e14741c2896281072ccc2af408185d6217a014c029077501960b0815a80c71d94343404583b6075c0e34029851600a4032831d08d2011454f804d073e25bc12c825b042a020c5868313155209544888a9d0ed224d42df83c108fa0ff40b0867b14ee29f421d821d054a113c34c84930dfa1afc53081330102018c055819a85a3057c69742998cbe121a117ccab12ed043675d843e80530a2c1e08aa9008a2a7c026825508d20e7c4b7848f099e08b404a84990b36103c24e806911aa03cc0dd869903a20434014840913c611ec17c41098a56137c0848652843b16141f1818d8afe086a05ec3d5082101161dd804515520a2c05e831d113e11a41898b0d07820ff40b0804b0cf606341bf89590c760b541a3859b037a06fc166418d953a16c43b4883f0ac609540aa81cb155225a4210865f0d32297452b8935125229f421d821d07ae15e4354832307ee18540c6829909a62834361421d8f9225ea0aacaa90cca278424940bd9552011412a8969099e0f042ca8698813b2aa42b88a07155215c452e83f0808b011405e8227045a2bb4267808d123e1ea42e6888f099e2d6444f825507820eec55485950d3202745548469039e058407d867b12e902761fe80930b360d640de809d0d2a071c20f80030736157208fc28301c63aec4648cab0e3625dc7208d010cc638b444d852c817b244c14180e3001607bc1dd8e8915520f1c1e0828b05e601141138e490b9a3b9c12a84691a0e0ee41168221045e087426787a90a0e34bc70580bd099e0a2c234895907f625b41f3859b01260ff4025863b0d860d1c16840bd9d7632ac4bb8d010cc6226c15d811f12260a0c071846905163b9c3d48e0b195625dc68086631a0e002c1dc85071a5e226c15d8ebb187207bc1dd83c707820bcc72485cd05da36e438a850f070e05540e781610096155421d844706e202f4554867b0a8a173436981250242042a05ec0bd0769055626783fd02aa024c0de859a823f373c4b6851101360e1c08f8255054e05b40b0843a823f36e438a811f1b9e382c7448aa90e2a376c6f887f70a320e14464871b1c8238b47178e211c2a228c6e088730f6a298439b86930f4a238c1fc411f9bb637c43fb8519070a232438d8e411c5e38544518dc110e6155c3da40bd9d1208443b48765184a33cc3da88731b8210e43fb8519070a232438d8e411c5e385444982c109ea110c0578c4f017a047a168c4990c89026e1ba846107ce221c30b406786920d1416840458516011403383d312ca026a19fc1350543013c361409b911e095444f83c107760f1c489828301c6002c6978aa907c2) (ReplayFast.packedGroup 6 0x19a42b8430386060ee422245c18b822a7a2efcaa914c220642ef8420804b009430b80b707fa2aaa30bca9f052e0a2c49f45f591463852028c2df05ca01422f5cd070f01179629087e88ba70eec55545a9954a15143f1458b8afa0772020ca9f00821f322bbc5770e49161629884868ab71e3c37d4559812e02540e6ca9f0f12173408d41518f92254c25d414d829a054439d41c9839a07222abcb3f0915064e25d81930951155654f85cd12b20492293c2270ab5056e1a4815a89e32a84298844c83931ad400181c9038d132e29c86f3063110e64458701087112ce2c084b2890b0ae40d0407780ee11ea1d9c53f0fb50ace25d886703fe0b9c1594343928614c45048950851b2aac1dd41979042065c55583ba832f21ac434886f153a29f43fc85bf12862aa43e18a7709e20f040cb83b3090a295c1a1828d0a4e155419688390cb6051407d83db0fca20ec41b883d153e274c2d186ca851b2aa43e1886b153a29f42df886f14ee13c41e0848507661fe40cb8aab12860a342b788b9065a0f6c0a283c70995155654e857f0c720772265c83b0aad0fc626c84cb0ef10ece3b1876d10d62aa43e188dd0aaa0d0a0d5caa10ad2121a0cbc7c3032e0fc42108a5d09e206ac53e83b28a47137c2b785228aaf20dc4e9455594ae12122a9c02915410cbe2a28a15065d05e6116804d02f10c6e184831a8a4309f402d40af815e2a82289c73304aa0ac2276c0d501a618740ce8a9e89d32a7c2d9895706e513260e2853f0b31130614587c6897b038c655823a836b1c440da40bd817a2a821d9c92515510cae052832a8213042455042dd87662a8a157c2af05b912464978a9e87c71da41f141a192e206820cdc7650335042e0858aa486c70d8c555448386c62aaa23ec0d50ba511e63f08aa686cb0c3c1b2406d862602c40364347868e2a9a239c8950aa511764bb8aa088a7162c0e2444f8aba072c3e886a2814f196c05344478ed20e9a21cca0f09a5107e509861488272a743b480f88823188410d43fb8cca08e21fcca5714ba2ada10ec21d1539048e54f8621024611ca1f1c2110c990f5606a83d4827f04fc46843d5953e102c0e5858f08e50ef654f853f0b92104a159c30905650ece11181f4845f08bc55043b195421da43488650874f2a84348872e873b191c5524397805213bc552438d954602ec2f5436580e213a2079ca9f073e03ca0acc1b902b2012c0bc4355852e0a2c4188aa4802f005c00882e9099e0d521a4ca0b0719016e65e8aa1195611bc02d41a18f6e1a2a02ec3e7038e068402e868885ff28543bc42f79c7e0b220cdc2110c62066a0e9c1bd037e074c17b82ff038d0d163c1878b04690cae33b85f48653133c340432383720a240ac820885df2a9c195832885c719e40d742e1953a160c49a832285bb09f41418cc5112e235a168ce89119d0a7e38984788533226c29b8d2e84c7341c337425b92ba163c4754241953a250c1eb421588de2a8209cc13908b9076e55182070c91075e13e8283198a225c15483bd112233cc1b283b9088907463358536838314bc329416d83b62aa20b0c5790a25047e44788a0823b2aa43e087ba8233102c10d410b85be098a055c3870a2d026e26081c10365011616f82e5008900a61458aab078e0eec55483c1166629f453b84690052013411684cf0c1e0e7c2c486fd0cf2026c0148aab1221026e54e8769126a087416686c305ba091450a89d280532aac1dc8d0707762aa41e383d307a20f0475d8ee7166639242348a9f1872038414180e30016141c1798cab12ee340433184cf0f52382c0148a9d184625a42b18769126a18a4057883f0f020a1c15d809b0216282433d8b371b7205840af80650e2a0ba469781d50a1e1c7c439838705de37040e58ddd015620c4423884b0f9219cc4e9410b813630e4070828301c611a465589771a02198c1dc8d070016141c54f8029153a18a461180af0f020a1c15d8b330ed220fc2b18aab078e0eec55489690f52382c26783e11d123a6c1e983d107823aec7738e4906b2108412c83df0cd21c7c679831305d2110c032804b088a10ec0858349068a019c32382dc82171ca4710830b1b721f9414f86c2813730e4070828301c611a465589771a02198c1dc8d070016141c54f8029153a18a461180af0f020a1c15d8b330ed220fc2b18aab078e0eec55489690f52382c26783e11d123a6c1e08ebb1dce392444f888f1246096c247871f1c4238dc08e82591b7219ec16888f680532aac26783bb15520f44014846902da026c228867b0482019417282df0739026e55587a91c1630e4070828301c632ac4bb8d010cc60ee4683800b0a0e0f441e981d71a5e226c15d82f302da36e438a850f070e046454f83c707762aa41f08e891d360f0475d8ee7166639241ac811f018e0344001809b01a2031c1e083bb078e0d646558aa91c920b5c1cb8c250ed224d429584eb0fda0b8c2bc88731b82377405584ef05321f2204dce21013630943b489350a561fb4171857910e637041858ddd1c6e02ac45e89591062200c085409b87820eec1e383591872038414180e3195625dc68086630772341c005850711360aec38a850f070e133c54f81d1072e21cc1ba8dc111aa377411380ab12b2026a08fc3c115560eec1e383591c1630e4070828301c632ac4bb8d010cc6341c00585071136))) (q (ReplayFast.packedGroup 6 0x9066e6872282b30c140ac4111822202cc05883fd155508ae14b828b0c9d04462118a9f0f123aec1e085d3155207cc0f885cf03d62a7432c8351154a2aac02f81111b720a2c1158a9d15560f1c1e08423153e1e242e786590ba62aa475d81f106a2017c2ae81111b7207cc0f5824313a619dc33a836f039614fc3df875105022a746dc893b01f602d44bc86d704810a065538735081e1a64550422b8876114402c8129039504462e781f10ba6009471083c108462aa454e835115560f1c54f87890cb23aec02f855d1b9e2a946118c390222090c23489d3197a148433a836f03961b0466880e10506038c0058c23153a18a41178d01057e198c28587dd0a22341c3c082870e2a376c6f885150d4613647248e9b15520f847448ee7074a375c6e08303195a0d8c553811d14c20772088ca9d08462a7c2e781f103e6174c0128e2107822aa41a88aab078e1e2432c8ebb00be157408886a309b2373c5528c3901c20a0c071800b184618a41178d01057e0a2c179843b19561144057805919fa09fc285851103ba16742ef840f07122a9a0eecee705e639247448891080a0a1c1c387151bb637c43fb8e2d0a3a0e1424188c90bde2a9a094ca9d15421da43488aa909e208ac19c87bf026601f42f687ba82231a8c26c8a9f0f120dcc14d8097009e0b8c4e9824309b22a9414586c305ca0b7c1f6405f954a2a7454f8789004a174c7448aa903e2173c0f1862107360dcc1d98097099e06cc02f81290ece0a04338831b02220a2c150842907e904a654e8a9f0c420dcc0948e37099e1e241cd83c71d36308c1f08e2105921d440ee42c99872038414180e3001608bc68082bf0cc6341c3da8287057633cc0938d1d1c922a946dc828b0542101423485e505911016705836286a32a7c3c4865907820d4404b847f080210140d7447f953e1514092855d142a0dbc4e9444781921832211c0b9016e0ff455543bd899e1ba21d9c4cf035e1ba445843ab8816108c1b941ad835a18ac26342a183c6049416682a086df049423a855d08461364351436d878e2aaa195ca9f12ae1e24552893f0236151440188010b22124419781c4856f095415b42c99b9e1ca46ed850d0c820e1c3fb8e2d0a3a0e142a58e410e361aac7518eb3087e0e540f68383058e3abc74f8e8f059238f41d98e2885031d9c2c5423992761d22115c585154105ae54e8aa107621da42988920828f19d446140c18ce60a0202cc447154100962e785d315520f0402c80c115560f1c1e883d307fe2a743ab8a9f12ae16ac01288130dbe1b6c0a2c55d0f3d009601285cf01822a7c4ab88e908e900962e781f10ba62aa41e080c115560f1c1e883d307fe2a740128aa50eae05aa012c05908d2030454f8aab07a20f4c4ab85cf004a0ffc54e83c70782174c55481f30eae16ac2e084750c4616442ae87590eb61d44115814513a21f5c145843b154211441d581468457102c3e886a2828f1d7c1b74145828a051c145843b08a208e2028c1c5079e1212012c75701822a7c55583d107a6255c1ff8a9d078e01641e085d31552173c2d5836d00b21b6c2e780c1153e2aac1e883d312ae0ffc54e85ab0ba62aa41e083c70e1a0cac02c804f077a2aac1e383c10ba62aa44f089d105162aac01284a503ca016423481eb00a208aa1decaa700522a82195c32b03950db655287d90a76157436f89d686572aac1e883d307fe2a742e98aa90eb61d4439540c1817202dc1fe8aaa80b30f042e98aa90b9e11fc3ac875715560f441e983ff01762a7454f881312ae29dc53e85ab00b2030406286770656242c32d8a0f03961c34533861511d213a202cc02519e60ab465e84bd19fe0afc55583d307a20ffc611827d045e198c05d8c39153e2a74314852111220a1c15d85cf0eae204c2e98aa912ae16ac2ae81f1078211fc0b58dcf154a0ee453e8a771c923b9c75d836d09b22d3c5338d07088611143948ddb0a1a19042448615141e0bcc13b890b11ce0efc0e582e308ea0ef436082b9042a124c02c85970e3e147a249c2d10c7e224c2038cad140a134c6eb88850e05122647484e886db2aac1e983d10176173c3ab83ff153a204c2e98aa9153e255c2d5855d078211fc3ad87590d461f5c3e884890a7e0ae454f853f038a16441b687a9154d122618c8153154105ae4098a9f12ae16ac2ae816a88ff0f1c55543b39b8217d2012c759004905ae50a811b0fb2239a015c4690cf500960128a9d016602c41fe8aaa804b1d6c55583d307a202ec54f8577078e00943b383c10ba62aa40f985cf02d6174c55481e100560f4c1e880bb153e15dc4ab83c7004a1d9c2e98aa903e6173c3ab8917123211fc54f89570b560f04121881304ee072c54f85b312ae0f1426d83b3038911fe21d84510cfa2a842f1866905361b04244416b8e1e1d5c0b58243121505ae54f89570b562aa421d845102d6071433e8aa10a5619a42ae84930f66097c0e5416b887619f42928aa080570f4c1e880bb153e15dc01585d303c22aa2015cb3b0cf20f4c1e883ff0ece173c05d8a9f0b3e0f1c1e085d3155200ac54f87d70fa207143c482770c2d00ae015862f0ab900ae1e983d101762a7c4ab83c70782174c0f981f10b9e07ac4eb84d914da299c473802b07fa073c15c81c5016a1d5c53b816b08fe18943138571154118be3c488128c2f14fc40845719552) (q (ReplayFast.packedGroup 6 0x8fe12b8aa280af015c264422f855e09ea084c109153908262118aa2814f25cc053417d87762aaa019c0b90522059401941779556133c189841481db089c04b80ed08ed03064b980c080e312f4038805b1a5e08fa038caa116662a9402d8aab08ba36e40bb845d1b7201c4107817c82ef07cc348828301c209f426384f31876309448b817682fb2aac038817d154e05b41dd417d95560d941fe41778bc21e9c0be83bb02ed01c661c80e1045d016e02d80ad0046186c02f405b954232ac11d807103e61d4422e8db9041230e4071849100b62aac1dd405b955213c4612827d00b609fc15d8aa10532059426e4209995608ec0718aa103e61244070805b04fe235c49e407195560eec4b38a9f02be2a843a8875b0eba2aac22e8db9155219a4504832d080e01c42718aa5051608241674071864e2a840af828b005211a410483fd154e10ec252838b00e20a9a193c49315490a9e153832689c70ecc1c444dd955605b4553836503f1131e070827d1876309449d8388890f04942ad44018b522a7a196c82d1056121a0bbcaa9141219a412985310ece05dc2008155098e0cb2200c7fd0801131e2be87ec83431ff445281a0847f124411f41d7857e075a11fc23f098e226a26dc89b047d075e0eb823e898f34043314027873e009a25dc0e10505124e0af820712ce15ac54f895900bd09fe6808cfd04fd117622e8d2f04ea12f424944b79a0e0ee4088445d995608ec071845d195608ec0718d0709260ee42858d271a263404550896703e5117661c80e108ba124468086630a15124e683800b0772141a248c00b1a020afa1c9c3931541122634d8789065d121626e8aa088ff2854385445581ca12da223c65301ca0c6215aca150ede11ac0e5401d803a1df415a843c804f2a7c04a8223097e009a222c029154d01d600f8019040e0f9c03a845a835b06b41c0442992ae0f6a211c5cd0309101e01c8486880b0f1c5554401927614c441743f59666117a1e6c2350e7a0c7a1e5ca9d0a6215ba1e4c8a30b8e224a1d9c6d915550e962e885bf03e90e6e44987ff0fbe11521c9c5570919029e4f080a6871325641c9407f953a16fc03f437d955228241ac42cf80520f4c1678aa683572a8405f80a3141214a40d54073816e01ca1b7ce35120a38da1a8cebb15563b9c27188c907750b466e78aa505e61442143c3e703610026118800884db040402180fc84b714e425540ff8a8a03fa0f9ccbd08de0bba0f5c7691a62075e331889a832b23cc12d416b86fe256442e41298cf213643bc40b58a42110a011caab03d602d425e800b15560f441e983ff184609f4290822f19fa340413f82bf0bd60a1c01181291b71008e15d816b032a090c02f8aab07a20f4c05d8a9f12b2373c3148e4918720ffc6118ebb016a32f477383c10046174c55480251c4207cc38a830b1bb60bcc14581291be21ec45508cab07620164237856307be09641688a6103ae18020f5ca9d016602c41fe416b84da2a9a094caab07a20f4c49d819504860ffc1e085d3155207cc0f585cf05161ec4094805902d5065605a8aab07a20f4c1ff8c2304fa02ec54f822f0a42017c3c48e491d760f0401180250ba6173c3ad875114ee245448f819500be2aac1e883d3122a29dc3a8875b016a0ffc611827d01762a7c11785210782174c2e7835106de252c4ad87891552160c170807f0e3a180c2ef83190d5a2a821b7ccf311220ee42228d0708850d463d48aa6832b0dbc4ac894b12b62aa42b283510b060b8407c871d0c06177c18c841d032a072c30a87c1120e1e5a1a8c4bd0016340415f8cfd04fe373c7738e891c4222443d482871c160aec394830b1bb60e1c32087f71c5a232c28e8601070a12d4464871b1c82105c1a883de86df09b455343518df20992136caab060e165a05acaa100521ea4553402f95560f32011c02504da017c1bf80b508022a7c017802312b2017a19ccaa10a4a194a18dcaa50fb228542a1430b8a1a143c3ef8dda860b19fc54f4267954a25643ea87c90975005e1cf809504ce005a154c27d055103fe4ae861e811703fc04580fc84730ae411c42ef998a225a176c0fb05d909861e083c70d4506c62cd81b08483209454e41f1953a102c1be41dd8c6a2aa20c2caa30f120ed20c1c9350a9105ee37984aa8223344c69340b5817202dc1e44023954a0f2c1e482930046098202fcaab07a60f4405d8a9f0f120ffc2e78ebb016a24e402f40b59542009455583d307a202ec61c80e107fe2a7454f862918460a0c11780e31a02198c68383c70b9e1e2432c85d31552157475d800b057e39241f08e9b07823b9c0888e211d1207cc0f881eb0d2205ec6dc850b03060774182831b1c1602d467987b507720a1c38a8db91c4232ac0578443088a0c2c71b818505de090455240b5953a24d434881e10b4a0c5c29286ad039603ec1778675016a2a9442188450dd90c6e55584cf09050c1655584cf09062a9a0eecaab099e0d8c2108aa68307038414180e3001608bc68082bf0a162aac2678aa90cd219941b187b503962a9c14381830f9e1c546f28aa51b9e143c014852103b905ee55584cf153a2aa419c8a0906c62a9c2bc84210cbe24ec1e7859302f602d216ac69105a90bbe55081cb02a60164134867a85bf2a9c18384a505dd0b2667983b9080d0a860638446853724d4140c5830bed) (ReplayFast.packedGroup 6 0x1fa019c033124d024e555809901260f441e983ff0442057c2b6409995560eec5548aa10cd22a743b384cf012608841e087a9154e29841cb89350b0610dc3d382810ad206d40e24077813201da060c0c10da9020e04180dc8127024c55583c68183227c3f2409381261ea45534093954215dc5548aab072e03043d381cf01260c4c1fe40c18afa30e425d8aa100522a942bb8aa91d760e5c0b68db91b9a298455584cf07c219a474484fb00b63a6c3b28ee71a5e147426d889b06061eb42e381cf02760c1c7248e0b070e0a042b481c507ea030411385890a0904ee55585771552171c09d81cf154200a42c68aa512b20e5c2e683c114c22aac26786690eca123c0c582810b3607142ba85dd0acd024e55584cf082a0ff4049818b0b35177611387d28b8f2aac26783fd02ee024c0c5859a8afb13ec107857c8b1b2aac27d8a9f041e02a22becaab015115de55583ba8ae715f427a413b82760372293c67505a913ee55584fb154a2a742df8767154204ec0be8aa90cd21ea455389350b06298427784370f4e0bc426785f50b360a0454f80970ad207142b0895908ea089c0da450f838a15a435b44fb954200a455387a8892f388427d84291c59122e710851b0a2e38b41b58e0b084510a61968577080d105e20b836f0df21bfa1e4cdcd154a24b4100437f9b86375c1e4429f92be203214dcd1d0386346a010c021003e106a127c0c7019212e200dc0190036106a100c8fd12be108a06ec0dd1555052e29f808081d316342b9829e81cb1c6c77385dc81bb093c06e853b04022a9206ec24f01d203940a58a9d153e2a843b2865301ba1a5c1078397038a07541fe424f8296154c552824f0a820eec1e08553154a13bc3d385cd14c22a742678aa10eca19a408e8281038a15a439085f90cf2072c249858108be0bc429342818af613841788886849f2a7454f820f01220ff2054c3fd07a602a403786b284030394074846905162a843b286690916194c10587b082972a9c3d4413f911e10a209dc083078d049e1cd8e14820f341c2e340df955229843dc869881b3038413d8c3906ca308a041caab0c4e154c552808312b22a7c1bf85830ece013c28785e101b20eec55484ef0f4e049a041c6270aa6020c06e8aa50b061d9c26783bb1552298427787a701be041c12780971552166c17886691541049e5308a9f154219a417885f4820f211442480dd09de1e9c53084cf0b7e24d414085830dba1d9c3e4813f0ac204ec43d81270e75037e49a85bf125222742b48aa081072a942df85830ece013c1dd8aa909de020c3d3861b01b21504576813d0536090454f810707a2037a041c5bf126a0eec55484cf0b061b743b3808307ea017c1108201040e090406c814b0b7e160c3b386dd07ea020c1108201040e090418480d9099e013c14b84970bda075442945ed8bda1f220a5c929078206d407d41278cae052c2cd81cb012a049a313caa70f51186e30d87a68c3b088401282008c3715043078a9e8c2f2a8436486848c2b222420041a5834a2142306c893080d180e49685de8847370421145c79112171a300c889118d17de38d8350891703a4072848a88470c9c211452d85e614b22fac095099e166a2f7c3b3125117b62b081b48bc324d42df87670bc201fa06fc6b101bd0a0607380e5050117ae3cd88ae870705dc1fe42c787063aec16342db92e6159a096caa7025a0b6a2ddc5bb0ed214942fb4437814a02fc21b4137831204dc0e545e587760f1c43b8aa88bc7341c1dc86e28bc3041c14d45df85e623f22e9c3b90d9d173e23788891a5e341c2e3cd0f0b830ee43cd41c19542282439781530382072a2d4c2d71c4238a22cfc22703650b3e6e082ce85031d9c14044f3809e13ca2cbca9d153e18746128c3b1a5e2a842378cab1a0e08da160cdc30581121e0af8aa2860b2a7c2a2848706090ed61da8aa2897312e41798aa48b2725842bb838a8b1709ec0f98cac8b0b11bc48185da88ef32f423b457d842a176a211c8fd084615de3ef8dd684df2a7c024826e820b2a740e581530a56041432184aa8ae31e2434884668adf08443b283ac8ad7059431643c592760f1210cc6690431156e55380fb07ed09ee13d88970fea1d0415444cd89b213344eb455789ea08542ed4529918e0ee43cd4521953e30e4314820c8a3b32ac0704515995609fa287ca9f045a1a0a286caa714c212ba279c04d0dc10ed63b483b489e323c437c894c89c71a7446144dd844e0ad221bc15d0ed210da1b4c3691541118e231815289b70a6433144c986220c4c335806511022a8a263c2a90bb500261d18008897b070c24f40558b720152248c0970b222a7c11181ae8803341c1dc8d0f11fd01c654f85cd0801016e02d8071197a34bc5508cab08de08ec177843481c3038444b87f50e82240a038c0710aa61ea45534477897633143fa81f3195a240a220c441154d110e5508cab08de2552220c7c314c21eac39341d7855a075a21ac28305320afc33184da884737cc3fb44079be6218a1c5cdf30a290cb66f8886286171ca418543278e523772181c71506150b3e38a8ddc855f12f467f42a7897a3402005c4bd0015038e0718cfe8533038c680428381c6002a057c0af088109fe057844284fb02bc67e427b84fa10d2133c27d05050386070843484af0abc181415b82b62aa2062c0c504cd))))) (q (q (q (ReplayFast.packedGroup 6 0x14941d086b880e70c3c03944878aa6121a27bc4f7153912be5538a9d126a223c2df80f9102904de09b8aa688832a9c530889910090bae3ba89350a010576175815d11510f363dc850c86d3167c0d840dd8f9203721a4c441154e160c3b383690ca60d245028309079a12ba135c59f04d51406553858304be213c19044fb91a613da257c513095d05ee29c817a89ef14942d244638de21bd423141818366060424041f18a5607c2137c26f153d13c619d8cbc89ab38841b585f08993308c54e8a9f187218a413f4357953a2a7c3148356898f1194004417b8c460b9c0bd42418b06090209dc13b1a1d0e962d985e90749126e50a82770781125e1b582f4892b32f4154448f80be1e82241c95905d910de6e78a150291104654f89570b5510060468a9e87870f0412c401f87a20f4c1e140198032007a1e1c66b07472a8c05d85e6811b08443b485b6803f007c0468aed08310dfe0be8aa886af308c61c851486a72a742d88769107d0d2e110858886772a8c05d8608866f0cdc11a432d99e6341c1dc833b09e90a2614488fa815f33cc65580af07721e6a162ce29003621e2150c35306961052137c0b904dd0a1e68383b903d2236212dc6230de6096a13cc04f0dd509ce348820b03e9043e2c7837281e72a7c021810f01e509c609f81c682c32a742dc816084cb0f5c0e241e9997a125205acc230169079e6118521153905261ef841704c9050e679829b0aad04de40e81ca81cb3734611826719e6038c22f866301ca34c444d8cfb197a32ac1548aa108de14a449681d7057e2a9421b8411026e052416b85e306fe09e428c8ebb05ae0a343d48e891c16385417a82ab06da050c724871a829303941468e891c42308c1338cf301c6117c69881d70cc6226c15f8aab1b9a2a9467d8cbd1a0e0ee42678d0f0f360d8c49684371c160f241498e49070a2a84655846f0552178c1bf8dc3092e1c6c1a841439d360cb209bc17d1551039655583c701ca1a4455040e5898e2a9407287d9142a2aac2088a9d099e16fc241893512a6223c18d855909de29dc53e8137142a2a7411387830e9a0b8c45d83f70afe15e40e2856111ea1e7c32a85a103cd04de550846b0ede0c7c1fb857f0af20f0c0bc40e581ca1a4455040e581ca2aac1e340e5898e0f8474d8e21155610445528cf31846117c67d826701c6198c0ff8d0708020ee40be87a9099e343c15d82bf1d12382c1c38ebb1c92156409b8a7714fa050c53e8a77154a156455584cf07720f8450a8e9b1c4237343c1859f0eae06fc0de8d2f08361e6c1e482c509aa03946dc89db140621b420b84d28287050c50a8e351c6e0dd420b833506660a1c135867506ad050e07283c9016a236209bc411153a24d455584cf0f522a9450a85bf0b2a04dc55583d307a2123c55285591c923aec3d48e0b02fa3a2426784c707c23a6c710841118460a8455583d307a2123c55285591846099c67980e308be198c0ff8cfb08020aec15f87a91c160e1c0be8e891a0e343c26783b9098e1044113878b0f060b8c0a1814904e609c41d1839905f207a426a80b511b10a861508d2f044606cc0bf818708e2126c33542a19d76099c67980e308be198c0ff8cfb08020aec15f83871a0e343c1dc8aa50f360f2407284c91c6904de54f80710a8a1e243c7848912b2200c3e480fb054204da26ac3e11d3638841e480e514ee092a143c0030a7a0a1a264ce37121e242415a8aa084033734552889b0f5a080414d879a898f2aa40be44a9877223fa24acaa1195611bc263449386fe3852245c5790e49021e50a808688ff19dc23f41378af204da208c7a9154d0a7e2d887890b1e188407f424d9b9a2a9414f824c82472a7454f85450b662564091440d810e1032091ca9f153a048c20844858cda0bdc1bd84f709f1117e133858a887f0a9c331425d84ba072a214ccab04f50cee10a85da865b1f2c1f0833a858b24b46e0848b1bae0e14449854b092e0b1213cc32d04f210a221bc9610b2609e613c87028677152c19d404d9556013455483ba87eb38a41278878872f32ac07040e58a2e17c41c280e4867706ac759833b03d90b160d5871b058a07b219dc43f031d0b16366818e855b3a3c15642bf9b9a2a94288895f06050ac6355854c855b1aac75242959c5e390a149ce2d0a350a0e7168e4285030a0c283427d855a141a0ffc283057d002e00582be836b0ab415f41ab9dce15420c9cee70a05063e773850082f30f042f2415b841613220a8c8ed09e10316225815a8187030c062413f852a15aa02ac89d00a9002626a8008815f04ec05740a7814e2aa209ec603079104ee13d827c81bb057428740a9870e1462041c151154901360418aa10eca19a40d58a0901262ccc555844d0d22185c01c84850dee1b1405481e1034207143d3823f03aa157c04c8469009a05e409e829307a21af2054caa512a60cea04cca9f12ae1d3a041c083154200a43d48aa681072a8455583c701062aac10780a88107020c0498aa5153e254c3ec87130e221f24327408381062a9404989530fb208ac54f408381262a940418a9f0b9a19a43b287d912a62aac1dd87a9154e298444784ef0b4e15a406e88030952064c0ff813f09fa29dc01c818f0a6604ec53e878501320f0209dc49308bd03762b480930cd202042b086770929026616282550b3a0ac203fca9d126a) (ReplayFast.packedGroup 6 0x1bbc29186a90d5a108202fc2ab1c9217da019c017007e1a4454e87690b7e0e7c1458935012a133c111802300660c4c33583d307fa0a24137804907da1e242b28005056a1aba019c095099e088c0d98415104e061c019403f812a133c5518223036600fc189866b07460f4a01fc4cf082a0f4c0bf87bc807b1ea454e8935012a133c55280e509de1aec2c18a610eea19a401f869103c21e9c22a82f1031204b401e403f812a133c5518223030202e405b83fc807b167c15a4007800e2a9c3d44007984630e41cb8267000e34bc21a82990cc6226c1dc8d07154600f40498cf30bae1e6c1858e891c422a8401487a91c160f241c3803f18720e5c2eb879b050638a4249835709e900fe1558e490e360d4201ecc2304ce2a7454f862918720e5c14c8663000e34bc44d8435154616cc1dc8d0715520f847448e21197a1e240f38aa108de0ed42e787a906162a9c705803d05e600fc6e7813d070e012c67985e30fce21e47148295055632ac12684f905860ac40d58e4903da0bdc0c782ad0219012e54e8aa7126a13dc220823e807f2a7c54e84ef091215140e6812101b900f654e8aa501ca13bc35d823e800f001c55387a8800f001c70587a8800f133c0038019153e2a8454e89350b66100c1f1883f069600fc09d8007099e2a7c6558a9d0b66308c1338c39072e0a6433182810772341c67985d711fe0aec26488d906160a140af8aa907c23a247108959078e3a6c025840f0b2a05dc170831507a60a3c1fe8e49070e36e411785f1050603b4714803d024e017c698832c8097001c2678a9f15422a742d983e3107e04ec655893508060f1c74d8c2304ce30e41cb82990cc60a041dc8d0719e6175c47f82bb099223641858aa907c23a2471083c307920e1c0258a150a8a2a7449a85b31542100c11085590f120b8c16a83c10239012e1dc8e211a6213d42498e29052a3924117403f954a0a2c23482cd07861b0c207804b0705001e3d48aa11846099c54e8a9f18720e5c14c866305020ee4683813b19e6175c47f82bb016a236418580e5051616cc2678aa907c23a247108aa71c1624d420183c107a20f4c1e38e9b000e103c2ca8b4902ee0ba43358e4905c20e1c11785f11c6a38dc1bd880906de0ccc19a83791182242410d811902a6188c31281e50cca055423082cd013a1ec401f8a130406084c16c4007878e3a6c1e08a9f027603945508aa7153a16cc49a84031c1611bc61182670c5230e41cb82990cc60a041dc8d0719e6175c47f82bb016a236418582f3197a133c55483e11d12388408e8153000e082c65581410592373c19387e7027a0e2c43c8e29052a39241174007878e3a6c1e08a9f027603945508aa7153a16cc49a84031c1611bc611826718720e5c14c866305020ee46838cf30bae23fc15d80b511b20c2c1798cbd155238840038243142a19ec6e78cab04b204f41a983871a620b1a003c3c115422a9c08e83c71d362a7c09d80e5153a16cc49a84031c1611bc61182670c5230e41cb82990cc60a041dc8d0719e6175c47f82bb016a236418582f3197a2aa41f08e891c4215c469884f5064e23f41c38cab000e21e471482951c9208ba170c13d0846373c18a8db8858f2a7454f862918720ee46838aa907c23a247108c23000e21e471482950556152c12684f905861f2c086839503da0b1c75785fb1c920bda109ca9d153e16cc4ac854502821034348874a82832a7454f85b312b2151450a8213084e0eac373413b9846099c54e8a9f0c5230e41cb82990cc6133c6838aa105c2024c00c834b044234c4326841b11b610d444d8cab028204ec2e0830b0f523a6c5548a9d0eea16cc1f08e891c422a9c705893502da298441f84031b720f0c2118dcd070e17fc43c8e29052a392411742e195422a7c3d48241955219a454e87750b662a9c49a8a61107e0b8412084030aba0f0418b82590816054c5038a050d4a19d437285070e86107a1e1caa902be00ac1e144fb8be208ba22aca9d126a226427d80fa84571f2c08640eb92b203ac432822a82870a0c0a189488893382c74484931c520a5438d87cb021a11240f682c71d5e17ec336845507be0df46dc400b855e002a292c2a70015148621482a68a3b147415340ed86ea118420c83e70a76188c076859a8a3738dc1ef8413118222f434c44a98c0217020ecc02100360762242c5f1092e0b5c254425b8a56096a22ace0b09090f5606383d4879b0f3455341058192115408242819a0e0ee4140451988aa1fba28bc489010114565538a6104ee0c820facaa3016e07d218dcaa512a60c6a137c22304dd144e2de84f688432aa454e8935043a1082087ca9f0c42043a093c2c1024d046654e85b30231101e20387950715143604a84cf0ea9121628680d30909124e6e684928a1f24d454e450d9c162a9c336894f090b37342428aa48a0f109c592846a8a0b03ec4a04503953a1dd441f44a99c1a21e222cc36b080d0fee550815307f6072a117c71b057a152c0d5822f03d909061208a9c84c71804254422f8f9604340c74007845e098c6e1800682f714ac0bd41939d66064a1caceb307290436759810c864f370c19341ab9d7606aa224cebb08910a4e4b0829287170e2c1494387870e0a4a203c38b0a310e6e1cd840684f3089c0ba8278849b1164126450185760afa1d0c89b03ae0afa187caa10b7a)) (q (ReplayFast.packedGroup 6 0xa0c7148127046e30942d98085066101066e787ad11fa0e1c07985f105060dd40208e288187133c1e883d307fe2a7c0758649044612fc21780cd01e90216113840c80a70214029406181ba2aac55080b5078e2a9c1e083bb1552298408e8e8900d636e469880dd154a285465e8cab04762a8423782ef054e198c70582011b9a117444d8303154e2aac724806105ae223c13b87d9015204b407985ff05ea21e42678de31bca093c3c6829d097221fc18f850d0b020fdc54f80c3126606543c381a480c338841c380f30be20a0c71a8e3706f60dd4714890f0f32010201bc03705ca018209ccaa7111e0baa096c29b0f3502d668380b501cd030e5528a9f0a8a0d3433c895306360edc06181c50c32124423a406b954204b4553813915522aac10c806b0f5e0f041e883d30cd608f41ff856f1052113209cc3bb155504b6550828d02d902b61c08438804f2a7c0568027153d048670584230bfe382c55385f105060fd41ef4119920612a2065c0cb154101de306848500ed042608f8dce820b2a9450a88f881ef2a7c4ac893881e73a6c1f0822e819714bc1524017953e09bc05682230c92005c19280f50196139a076c41711560f7a04dc303013503ae54f80ad05b9039e23b8cbd154232ac237890310e103760268790816b076c61c40af85ea16a414a4001955602bc000800902fa2aa2004ca9d1542000c553888f126a160c530851f07ee19a423e85c50642054c33a849f0e7a00241dd8a13141e08d450383c106b1002654e8aa7126a000c4478a611542160c19086130eea002454e8aa70b06000c4c183c70a29002612f80b4800302bc0048001154d00260578aa1016a000c18d8aa515422a745538935142a1f644a985830eea146402a800902fa2aa205ac2230d22082c13981f501720ff2004caa1142a000c553888f153a24d4530881513c211f433a80090c1501560018aa7111e2a7449a858300f22aa42208a610a3e0fdc40a866913c211f40a988df0cea127c39680550ac207142ec85f8815f2a7c550817d0481027e33a89e10dde1b9204ec2271025026e055842309f5024e32a855d099a0b8a03fc303042a185203bc459045d00061118a9d126a2a843ba85830192031c068852b020a03e408c807f0ba21fc419280f704160594047842b03721974000406588c60ce2025ce0b028500fe04a8aa5073e00fa023c66b03ed000e0018aaa808b07642b94043953a24d42894041839217aa01fc03d02160fb2001c00302f900f6552804312d500ce54e87690b7e24d429583d709be039c06e4009953a24d435d85610af206241f9898307f5001e54e87690a5604241eb85688007000c55387a88007001c01984cf111a00f400180291541000e0038033099e22342fa803d0f52382c54e89351846099c0498cf301c612dc2df860f0cf2070c2d18e9b02720ee41408d0715520f847448e21154a13bc55083e300060c4c18882e91c920194147804714ee29f410e83c10012073c35f87590612159c13240099a5e226c15d82bf0852175c3cd83c9070e0e142a581ab03da063c08687cb0e3617c43468665093e1c1c382824a8007001c01985f5099e223401e8415030e05fc24e83d107822a945548aa10f52382c6118267012633cc07184b70b463a6c307809507720a0468383e11d1238840b7817302ce11c40048d2f03a6226c15d82bf007e10b41488e49124e03ac61d804100061df465580af04fe0f2427a838710361122020c22d012a133c20c888307320be403b847b013e0d7a01fc0070066183c0b9800902de133c44685f5007a0f04554859515422a7449a85bf03760254116809b08761ec420483b104b20e642b1857f1106010410d403d86760f42019c0b51846148422f8663000e025426783b91a0e2aa41f08e891c42099c55087a91c1600f4179828b073e005c01f80331a5e10d444d8045062639241e083c707fa3a6c024804b078e3a6c02283c11c92227c611852108be198c0038aa1155200f40198d2f1136099c21a8017007e1a4454e87690b7e1ea470589350772341c1f08e891c42285402f8a7714fa109c10e851b013a308c22f8cbd15520f8474487c31b720c0c05583850a9606ac0f6818f021a1f2c38d85f10846173c65582a8813b1a645308cf30bae1e6c18580ab070a152c0d581ed031e04343e5871b0be2108c6dc81970ff20d0a025cdcf05a2012c0df81bd059a0b6419a8e3501560e142a581ab03da063c08687cb0e3617c447e813d0f5a1e6c6dc809d0bad012e6e78d2f0d222a743b485bf0516382c49a8c2308be2aa41f08e891c42167c0258a7714fa33cc10e85d70f3604f41c383850a9606ac0f6818f021a1f2c38d85f11c6a105c28d826906c102d655387a8813b05b4679405f90ae213449440459846148422f8663000e2a84554803d006634bc44d8267086a005c01f84c7073e0a2c3d48e0b012a133c1dc8d071d1238841b68415065212642ca86a7010a0f0424e8245023a02740dd818b07ce011467980430bae1e6c185805f00060f0454e85bf126a285405a82270f120b8c079818d02f102d654e86bb142a1a443b485bf126a0ad453b8a7d121e15fc10e855b0cee274a02fcdcf0d8604f422b838706e217c402f409d8d222a743b485bf051624d404a8aa90d1206cc33c821f14ee29f4322821d13a6090c50a86c304f2) (q (ReplayFast.packedGroup 6 0xe1c1c2854b035607b40c7810d0f961c6c2f884370081040603880fb0f52020404a839f09ae3a6c55583290d3e392400b8aa3009a30ec28e8aa907c23a2471082f31c16016c6dc8d2f15421a44331806b1136108c167830305260e142a581ab02021c6c3e58115821a063c0f641019c16108c71080410be2373c1658e3710ba243c48484dc810304040408aa0819b005c551847309de161c00b8aa308e6255c2e6804d03c2223c50a87d909de1f242a2851709fa0aca040c0fb002e2a8c5548aab14fa29dc59980711c9219a4026869103c2298444782d705e61ea402d8db91a5e32ac11d81f3087e226c18183c1078e0c5c085878912ae11cc07384cb019a0c7c2c0858f118a0fdc1e687a512562464040825500ae14fc260861f035a1e4a085ce9b15520f847448e0b197a34bc61d806b084602a41c2854b035607b40c7810d0f961c6c17a8879024e17fc2cb8dcf010a285413b4071955601c41dd410195560eea07ec69d0e2d03be3348aa30eca29840e287a7047e15ec178859e80e303ec5528aa909de005c551804d05f62854550869100e22aac00b8aa3009a03ec5548aa101fa133c55285591b72016c6978cbd195608ec23782ef087e226c181869109de0bec7448a150f5239240808c3b0f1225642a28881047e150c171824506d203bc0d341019b9a32f4655823b154211bc177843f11361eb4705806b0bfe0f24020840705561c6c1a84071953e01c43c48803047d03f63348aa30eca2a9427782fb03c2298450a831b0fb207143d3823f0af613841788227012e0b4c0d98129036d01062ff8e21008103ee55387a881e71f9c179887881d70f7c37f839081d3081410b40e795522a8406980d7019a0f02042caa7111e298455086690eea021206fca9f0b9a0caa06ec60504b9010609080c90081033e4ab8545142a1f643e48866816b24c41c4408b91c23882042caa7126a10ac40a40179556005c25287ae80ff2aac1b283fc80db01240674053954232ac2c2403d85e2167a00bcaa115560f1c06e8cbd155601fc0428243195608ec0f982a707763a24553805305ae0bcc00b8023016a19a42378e0b00b639240b68a151b72373c68386630a220f0418b80df04460a2c267839f012a12fc01e810b061a071c07e806d0115037e54f8c390b9a1e2448186150f5a23f405480f305ea21e42ff80cd09da10446128256819b1a443c484cb03c215740a980df02960c62045c04907f9021655583c71556005c03f80850f12022a042c0dd016a014c1e0827715562a9c3348317002e07844478691010a2a9c55580dd016a014c1e082770cd20c5c00b81e1111e1d9434880f50b0223cc1e6835b01d207140e783fd01222aaa042ca9f0b9a255c0428467063e160409283cd0295022e54f83d307a209bc1fe806f09cd014e03f82f3002e008c14580b50cd21d9406e8691154e29845558e0b00b63924710817d1d1203340b68db90116090c50a8dcf1956144411d81f3054e341c33183c107a60c5c013878909961ad40298c3901ce23fc3d688fd070e03cc2f883df08c20e9c34982e508a21faa045c01700fe05f4553828b019a05b46dc80b501ba07847448aab099e388417980230cd21a442378e0b00b6392465e808b01ba2aac00b80b500fe156426786690d222a9c0f084ef06b603ac113822301ee0ad418b40eb85c6220401383d28117373c28883d3062e009c3c48507010a119c0ce83df03c6160405580f30be223f43d680eb187211dc28e86630c2a08346128441126a102c2dd80fb08a5014e2678223073e025425f803d0366042c0e380530e12022a07ac1cb02a6111a075c223073e025425f82e304da13cc43e40cd95560f1a03fcaab078e2a9405a8669002e1d945538a6101ba0784277835b00fe0c6c3ec832b038a1e9c11184e1022a025c17885c301d606ca03fc0b5154e2a9427780dd142a005c0f086690eca1a445308aab099e15640668aa501ba005c2ac8aab099e05f4553816d1b72285405a8e891b9a1a44237805b1c9232f411184bf03660b8c6558881047630ec0f9851d1206198c30a807f0f5a03d437781c30cce247207ace211c162a9c346829d0185033654f81cd00e2151440187c906d21e9c06640eb89b20bfa066c11505e1030e055890d01e502d60be8aa8810b1bcc284406b9a0e039c2e04027953e133c13782e9004d018618983ee806f040401b40419c42382c55385f105060b1423040178f520184179828b00d636e422e8d3101ba32f455583d107a60ffc655823b154211bc17782a70cc6226c18180b5078e2a9c1e083bb1552298408e8d071c163a24724801705ae04b421180a901e60bd443c81270bfe373c50a895304ee030c0ce8041142a09dc26783bd0446179c04a86790366082c45d870b0e32070c32a86110c0e12ca020cc39046e30942d985830816201c1b9401780c20bcc0358db908ba34c406e8cbd155632ac11d8aa108de0bbc153866311360c0c05a83c7154e0f041dd8aa914c204747058e891c9238840208aab00c2005c710806b1b72117469880dd197a0f441e983ff195608ec550846f05de0a9c331889b06060f1c55383c107762aa4530811d1a0e382c1f08e9b1d12392450a89590a8a02142678017077a088c2f38095073e12fc33c81b302b609b402940859872240c083842301360e1c1ba80f3022e) (ReplayFast.packedGroup 6 0x536058801e8297057c1e983d10e61050e1058691075904fe2bc85d8822f2aac008801507f900ee54e862309ca00ea04ec6510422045c04e81fc826f1de433b87c88187104445340b3826e030c00f8003099e0ff429b8a9f12b203f40a58545001e0044059813f0e6215642e6875b142a0da41d48304826f05941fe40c3899e053406184cf06c5030e55382070286030c54f83c107a20f4c1fe84ff0cd61cc40e78136829b2a740a6894502ca0ff20a6caa706c5030e0e883d0803f030c0a68aa101ca000c0af8a9d074a2a943ec83bd0f520a3433c8aa701aa24d427781830782007c003811902f1053606181d107a1052e11387890d8d03f6103848f0f21030e5528a9f0f522a9c061815f07820f1c1e883d3077603f454e800301aa16cc27587d90442050c5508211107e157408c80cf02f213340bf8679054206ba07ec20707fe1e82061c3c701ca005c1dc8c3908ee147467986630a4a2a7c55285450f52382c55389591b9a392450a814b09121e242aa80df1a0e03f471085d705da0a3447f8db91d1214043d68aa1142a021c348876f09720f7c061414b829605941fe414b81ca081c1d680b307f9039600080e48287057c30e864c828322cc173839c82770f44335867a82730f041e38a1504ed04de0e684890bf904b61138789066104a62ae8153039619d425e4127953e18842c784e8824b2a742d68579000622541bf87c3128612c42d783dc82430d641e040ef8c0203ba08cc297048620cc3d8833e822f2a84046865081ab031c06a40558192015208ac5cb00a1042e02088d8809b013400041079b720bcc22e85108203038465e846f023103be1dc88fe81cf33cc25d80e308ee198c65e8aa1195611bc4818262809b005c0268aa281ab2a9c001888f153a24d41bf809781a6035409b403386fe13bc348847f006502161bf80030aba072c1d480ce80d70dfc0018a9d116620540e5842510ea0fe202ac085153900260018a9f12ba01aa000ca9d0f5200242df80e700022a8a004caab00122aa40be4009878e1ea404b8aa30002000c5538a9d0b06223c49a83f711e600245528a1506361f64326821101f22a842ae831f00aa246a04bc0030f522a9c54e858314c211040048aa5142a0c6c3ec8767095e1e9c0f086670cea27840a682f102ba134404b877f0b3609aa073ca9d0b7e16cc54f85b50c11033e3cf84cd0e89007e00f8aa280870f043cf4009953a2a84555828b00122a8c5998a7714fa1ea45538583126a104c0678aa10d22000c553888f00862a7449a85830eea19a42208a6107ee1e9c39d818908c60d22067caa90775033606a80d300062a742058900810b03440f84009810a2a845558003153a002454f85b312ae043c3d48aa70002298428183bb078500260428aab153a2a843ba87a9154e00040048583090e24d41d280f8818b113c001408595562aa41dd406b80062a7406983d4807305f401c806b02da2a82038c0af0e361f2c2a781ab03da063c3f9810c80d7133c553830706cd0196447897880b717c438d87cb021a063c0f681930a960e14179829280a7119418e4041997a014a01ec5d508d900e6555804102fa005c5518aa1009a01c401e8a7d14ee1e241838aa71c9236e402d8d2f197a32ac11d846f05de10fc44d83030d2204040358071060e2a9c530801715462a843b2804d007a08243888a7d14ee17343c483b31c922c346dc805b1a5e32f4655823b08de0bbc21f889b06061a44080809509960f1c74d8039022e173c1548c250b0624d422083f703120194077406b987201ac26583c71d3600e408b404182fa2aa201cc3e11d122a9c5308aa10cd2005c5518765009a082438987110b9a01c41d98e0b1b72016c6978cbd195608ec23782ef087e226c181869105160bcc16b80e7010a255c61282a9020e108c05483850a9606ac0f6818f021a1f2c38d82f510f217fc6e784ef019e03343e4803505ce031427e8039056d00f609083bb00e204041f08017154601345508307154e2a7c7058d2f197a32ac11d846f05de10fc44d8db9187601ac21180951c922c3402d830305e63a241e38e9b007a3a6c74483e1154607847058d2f197a32ac11d8aa108de0bbc21f889b187601ac2118aa71c921a4416b810b015225c41c2835b0a9606ac0f6818f021a1f2c38d82f510f2049c2ff859714ee04546e7403d9c420e1c1c2854b035607b40c7810d0f961c6c02082831b9e38a417d803d0b2e049a090c17d1551027e1578d071b7210fc2eb83a10402027a080c10102fa2aa2080c01715462a840808aa500e2078427782fb0ab20c4c58680ef039e0ff204fc0a90be2027a01ec66914c22a8c3b2858308821aec11f87a7007904565308aa315421a442c1813908821aec2568a05068a08fa080c071060e2a9a07dc4d50081027e1c2871b0a961f2c0d581148103254c44783da80e301c455583ba80e303ec3d4808100e22a7c61c8aab002e2a8c026851d0f12016c6dc8d2f15421a44265866300d60f1c44d8a7714fa3a6c1818e49022d01c603880fb0f5202040808017154601346dc805b012a135c74d8e491556133c55185cd0f122aa40f08cbd1a5e2a84655846f0d221d940c284cb0cd208ec1778317054e198c53b8a7d11360c0c08b85cf055230942c1893508821cb404f840b0b7603ba08bcaa907c23a247108e0b0846)))) (q (q (ReplayFast.packedGroup 6 0x388407680c1006a03cc0f98cab047503ce61d869114fa29dc01c8cf3006a0abc710866303ae226c0798a1500e211ac03586ff0f520c2c08240f3807233cc15786631136075c0038e211b9e0b4408e40ed88ee198c0eb889b01da373c168811c81a31d443488007021a1bbc1348119074d031e06480c701a203ca076c03919e600d415786631136075c3488a7d14ee388450a87a901da01ac18540ed954e382c04080aa8183001c01c8cf3006a0abc7108d3101da198c44d8123024a00d40018e21021a03046dc87f9016504966e7811d807233cc03587a9125a382c08e41239a6200e467982af0cc6226c0eb806b061504762ef8386820b382c05540ed83e632ac11d40c1807233cc0058d3104ea0abc68384b70f52076c0278e0b18720c0c23b838700d6108a027c039077233cc47f85d703e632ac11d4035806a1ea45534035800e000c014814b1545001e1e380031c42043401c8cf31c922a946e68a1502fa3a2455083b90f52133c02a8aa71c162a8c69785591a0e09f400380190b3606f420d80a7153e30e401a85450f1212ec6dc80d301c609d434684b70a2202ac44d83850f5a17cc04f4007818200e41dc8cf31a0e09f415784b7021a000c02a8d2f113614045528aa30ab22a843488a7d14ee2ccc1e387a91c162a9c267817d1d1228541f08e9b1c42392411387890ea60b8c61d82db097611dc003806b08da0f2417680eb02d60e14027809f084e1c6c07685f0818300e400183b919e6341c13e82af096e043402a8d2f113614045528aa315421a4453e8a77078e1ea47058aa702fa3a2450a8dcd1c42392404080ab070a027c38d85f1027a01ac0f98cab0475029e048820f07f900d608687a9154e1f0c55284ef099e1fe40be8a15153e041406084a30fca165444e83c1029e029c2c3881f0069044e20781a303b904360be8aa882070b44181811f1b7102be0578497154d0116679860d008a0e6a06bc0d70cca04a2056caa7126229f44478aa115521f0c504834708f2059c09781dd11da0704332876b0ec21dc4056831e8203040455040f9884602a207ac60d080d0066267801881d70e1c3ca80a88047008c0a6407980f2027a067c20f07f9027e74d8aa91d120f8408e40718a8a1e2418c40079b7238840388cf31b9a2a940f9809f00d638d471b837b079217fc07d890f070e0aac3cc80068103052406480ea80e300e4555406b9a0e174a02fcd0702b6176c1dc88d880ab018400f404d812a04c201dc60111fd00ce48185e2802b23640ad85da80272a84655823b03e611bc65e82a90c020a1a004c0010005001e43c807080032a840008aa3153a005400381650fe1001e003800906fe13bc54e801511a61a3c50a86770e16039449a888f0fb2004c42083b70dce06640ab803307e218ca019c0d500d62a9a016c8351165005600480e5142a001c0008aa3153a24d4447837f0a92017c41a801504160594009852b0de619443b784ab0ef61dcc0cc8a81007608cc54340158012039454e89350a9220d4003800115460dfc277888f002a2a7449a837f04b62a7c046809d027e03e200ac8b3012e048c26785e7017218ca009ca9d126a223c1bf88b3012e133c3194009942a001c0008aa3153a24d41bf84ef02be00241d2801f0a92004c00a81d507820f1c1c687c90bb2048c33b809d0ca9002654e80011546057c1d28935111e1524003837f106a0f4c02f822107a207f419d8211153e002402a88b2800f0dfc09c4001953a24d4447837f010216fc00080e5142a017c41a87a901aa2a840198691084e22ca000c3c70f52047c6dc81730002308c54e89350aa6013428583b91a0e33cc655827b0bae23fc1818aa10b7e29dc53e876902260dfc2778007021a3a6c04083bb1d121f6416b80d5020634bc0af87a10782007c11080f50f3e13340678679035e05fc0168414821b047c6dc8553004a34bc0008c23009a226c0b982750606341c74d83bb1d1233cc16b8cab04f6175c3d481039b9a0ee43cd85ff18460134724815d1c16035410080a9070a152c081810d0f961c6c0578879099e00643cc411d8a9608ac08141198276007a089c21d06fd001e550800706fd040e0bb81aa81eb0464554409d87620272079c0f515410316062837e812f031c04b40bf824a2a9a029c23100a50296079849281471e242e480570a82073c4ac8555019a02441fe405782da015c0e78aab154601844294057830e015c26c8a150a8202fc05180a50b921e2434e84e30b32051c18c89b51352271408181cb022606143c94113823a0a2c089411d831224dc4ac80790bde165408e8aa0831315044ac82b2830f028c05287c882db2a74001880309d5015e02b880302da2aac55181cf00c20ff2059caa300c202ca02bcaab02fa029405f80a3155228542a0869d0f12107418c880300ae040c0e5855d0f9e09820c2c6a9154103be67980ee8303075c1684101995604020bbc18f03d905ce0b78c2304ce07fa0b7c00119e6308c13380e282bb0f841bf404d84ce136c25b845f01c60134679413185ca0fb4118821f0c89034e06980d70a4d01d63fd831e802f112c00b40618162018201cc0390001005e250801702ba01d409888ac82db2a742758002817b2a842a380bc82cf2a9c4778432808f2a8c103804682bb081c1f483eb049221840dc415b88de2a820a9c1d50f91) (q (ReplayFast.packedGroup 6 0x2824469800d0192027402686a1096a0e8c54f400d800600c45518049001e0434006801f153a068446981cf057208e401c8cf3195608ec0718d311846110c0c08dcf038a0f1c1dd83c102b6004402584a90cc6226c0b282f31542282402180310745010e54f8043078a202c4078155077e016c06281cb169e022c128405b878e3a6c1dd8e8902ba308c54e815b007233cc724892d00ee016c3f388fd1c1a058404682850bc5014e553837d02c202fc2004051954214c40868a090062000c32f83af067a01342e8834e80970aa4278828480932a840188aa3000604340248a9d03420f04025805304160144024803100a6082c02583c1153a04345508a090006197c36880cb00ba0f440938aa302c602ec111848080bb072c12983ba80a3234c0288003021a04540ea83fc80a32a7c1e383fd03aa01442618073153a000c08681a111a62a9c06a806511ca0312029c04b078200c40248aa1153a14c40868a090006014c32f833d069e174402683ba80a70f040248003021a06845508a9d0a6224ec50488d3078e0ff40ea85d9022a01441e7809d153e04d4046837707960c3c0a2404d954214c419e8253042202340fe8a9f044e255c061404b8092000c08681a115422a742988a090ff617640ea83fc8093012403783fc809300c4551804901620ff2024c03115462a840868a09040e1ea455387c3009224c4001888f03f60eb41988143044e076c0d48a9f0996012c23c812f01ae0c7a025c16305d21652024c10d0072067c22d811280872a7c4ab810e806300c43d48aa6807f2a841c986530266066a018c7a915421a440868a091262000c4478b33007e24a440b87fb101629f453b834700621bd437986f1066e0f64459812b07ed00c64988003111e2ccc01f8929154205f434880ad081e205c0868a090ca612343b48133153a00c4031403f82fa00e46798cab0476038c001811f154a2a840148cbd0cc607fc7058957153e30ec07389030576040c1e3803f197a2a842378cab04760bbc01c8cf30c02017a01fc023006703ac003ce491d12001a018c10d15422824348800314fa0d1c3e18931111e01f429a84b107ee29744768463017a1d843b88381141e134c21c882300e9001e1c2809f000e1c6a017caa100520402016cd2f195630ec070803919e601aa010c091005e074200dc1d1002201fa003c0030072001c0018023007233cc00d8d2f07a2004c0198c228037000c011823b007233cc55081f300d5001e057804b000e2a946e680e5023e28543ec8db9099e02542ff887905fa0c04010801b049e0f9c1f68689046219e417c805d03c605e2003c04b015e000c01c8cf305e621e401f8d2f000e012c057803f1a5e010c0f78091126a000c447810d0f52025c2df828b07fa0ec40248031086201340c1813900590136267839f0d5e019c36184990099010e0018039197a33cc61180010552373c05285e308de2a82003cc251a0e0ee400381e909e9001e16080070fcd00fe1458003111e043401f809100da0ff201fca9d0002143c1de87a9099e088c33c8097007e0ec42ae82430085012e11d8cbd0096056c177803d007233cc68383b90bae00541548c23012201b41fe404b847634bc01c8cf300d607cc550403d821a0394048801e806b0bcc47e87ad1b9e0024048806d10a500ce04881d08047108c09e8007821236e2001caa10046089c0038003004e1e2454f80f1012201241fe4027954600f4363402380461ea455340238f52001c0118d2f05e600ca011c04b006a009c05a8003021a008c02940699b7214b2029c0e9007b01840b28852806b001c2328069044a382c01c8cf3006a0abc3318e49078e05f474480ab070a027c38d80071c4234bc44d808100a600e46798035055e198c697889b013600e46798035055e32ac11d81f30cc634bc44d80b5187601ac01e40538be238d471b837b121e028401c8cf30202014c61c40a181f636e406d80328137040409e40818fbe00ca025c1ef0005009e70580b5166600e46798035197a0abc655823b03e6198c72483c702fa3a240558385013e1c6c0058007021a0f8474d8e21009602840ef849906e20ecc2f883d31a0e013c2eb82bb0102388401c8cf3098a009c61c809b1206017a013c0270005020669780330f361f7c09e404b871e03046978033807233cc01a8cbd055e32ac11d81f30cc6226c70580b50d2229f453b8e49078e05f474480ab070a027c38d846f1c4201ac0258dcf142a02042f888fd007a0c9c61d8032809700e46798035195608ec0f9806b1a0e32f415786631136382c05a86911c920f1c0be8e8901560e1404f871b1c42043409e804b01f617c448182a91b7238d471b8c3b184a2824487890909960fea060ce0b00060f44060809103a103061e3810d006a02d43488751018e32ac11d81f31c9200e40be8e8901560e1404f871b197a11bc0018e2119e62a7c61c80e71206180402f8061007a17c406883de816b000c55183d107a61cc4030866a813739242f8809b027a36e405a8dce807b1a4409e84231b9e36e4197803d090502ae06080ed1a5e1ea47058aa70ea21a4401c8cf3006a32f4157800b000638840868cab047607cc33180c71a0e0ee403085d7009e034415d83df01560b44181830b1b72005400987f9007a240c6128c3b065e1412076c0c1000e00e46798035055e) (ReplayFast.packedGroup 6 0x89c0018005153e04340088545023628543ec80b3013223a409b401180060b5c0068db9007233cc0028c390976038c3318d31113607fc28583030f52382c00582f31b9e001a007c3c70f520052005c001021a039400580050002037c001400b80aa2a8a000caa1000a2a7c001810d00160a2c234802915460a340af802b0002003c00580291546052a007ca9d022e24d42d9812108060f4c00786c302e205a40ba815880032a8c0af800300020884363400b80060b5c01c8cf3000a30e425d80e3153e004c0068db9021a39245528dcd000215142ff845d003212dc02a87910f5234bc3c485551c16226c3cc8879060603e401180af0e360af41e38078800b000c002800b00220004107809107f900460058aa1000a2a940148aa30c1202e405b885280171ea45534005878e004461d803919e6002c0068db9055e0014331850b01ca0bcc00980031c92005c18187a9154e382c16b8009084603e46e785ff10f202bc38d82bd0776027a00bc03901cd00560018aa71c160b5c0048dcf000d004600887a9154d00463d4803919e6002c0068db9055e0014331850b01ca0bcc0048dcf0a222a7400182d70b66382c1e38011000f004c0068db901f2001a007c17b0281001e7248013001a36e42ff8879084602bc38d82bd051a027a002c1db001e0f1c00680071542005c1798db900260054697803919e60abc655866311360b3c22e8303000a15146e785ff0c1a006a002c00d000e2a8400b82f31b72004c00a8d2f007233cc1578cab0cc6226c167845d06061a443c483190dee00dc00e800314fa29dc3c4869106321bc40a886f50dde223c2e68957001a043442d8a150fb213bc0518095038a133c2c881b101fe23ac1f38a67000a037200ecdcf0bfe183400dc7a902fa382c01940178f121a44265800314fa223c2e68957154a151442d8087142a1f640388083063e129c2c88a7701fe23ac0c8835c802b2a8400387890006043400e8cab001a36e422e8013021a0a2c036801b0a6e382c0b18017002a108c1818032803b2a9400f893f10b6054a00ac03919e60abc3318d07009d001e0038d2f0069001e61d8cbd007233cc1578663113632ac4818015006a32ac0068db900260b3c22e8303007233cc551801d05e60f1c2f182c10f522a9c70580f502fa001a00ecaa3195600346dc845d06060f1c009800d1b7237342ff8039059e341c02287a9154e382c0be8032802b11bc5504013954200840168021153e004c05c80b703f1004e012802f1846110c6558a9d154e008461d8a9f0006043401c8cf31a0e004c1dc822300e60f8c12385d7002a057c139801f0ca20a8c0158c51189e016431e801d087a15741f287d109b20982017caa70042006c54f4025804230ec01c8cf31a0e0ee401280211876000c01c895300920002012caa51956038403585d71a6223640148040804300346dc802f0062009401e8303004100f60068db9007233cc22e816f036a198c28540259c1a2a84655803d15460094550803d1a5e32ac11d803919e600fc01e8d2f1956382c01c8cf3009601aa01fc1f300d50096611802508862a942e78029092900f65508e0d1c16000c4ab803919e600f461180250886004c55280291a6201aa01ec039003630e4024403180060b5c1b58aa6805f00e4679803100720ee4683802f0006255c67980fd055e04440278aa0806334bc44d82af096d00be0b78c23007233cc68384b7077223fc22185d6802305bc54e8aa11846110c0f5810d0072198c44d8d310d2234bc655846f01de0aa465e815f00561cbc0148aa7050a08a41d8800300220f1c1e0802f153a2a8401c816f1846110c331889b1a5e32ac23780ef055232f41e883d31a6200a455384a5021a057c01586910f120a14001801112ae0334364803f061201cc191402f818a072c26c800507ca02241388632804b009401840218006255c01c8043005e008461c8048806b259c01e806d01220ff2010c043005e259c0268025001a36e401080a9006a00f2010c12d0a6e05940b181db1956259c001888f001a043401c8cf30026309449a84eb06aa1d642458051154a005c010800680a32a8442d87c8809b003c021401b80e6006a024ccab01c233cc68383b901fa175c085402f80860034017804915461e2469780430006043401c8cf30a8a0a7c5508cab07621aec11d806b01c207cc61c83c7045a000c08680cf142a1f640ea808f01a61584049402f954a373c03480a900722a8c6978cf3154232ac0be800f005200bc61c8007078d012e0708c3901b2033a024c03919e634bc612844300d5003e553807b060e003a021c025007200c45528c2319e6110c0358d3100862a843d484448087308c679801280632a746118003007233cc1dc8d07080a00c4221806b0bae34c446c829f002604340018001154e00e424d8d070fb2285454e8cf302be088465583b1099201cc00f83d307820f441448084806300e46798d2f088601aa012c025000600e4679801100d600c461c8aa1195608ec05381f2806332ac0704025800600e4679801100d6308c22140119a620094697400f80062a9c16f84a506821052006c0311546012400681650022003c398400d809200c45518165000604340d08a9d039e2a841e083bb00a207140298031021a000c5518049001e004454e83bb078205940d0893b1542))) (q (ReplayFast.packedGroup 2 0x122402b809903890026002800d00160bcc01c8cf3187212ec07181ff1b72000423b86630a1632f400481e71b9e0ee43d48511007233cc0028c390976038c331815b00760052007c00d00160bcc01c8cf3000a30e425d80e303fe36e4331850b1a62226c181800f00222a8c03085d1008e0f42008c3c7004e) (q (ReplayFast.packedGroup 1 0xe46798c390976038c00084770cc6000c16b800907721ea470580111b9e041c00388ff1a0e175a008c005153e17343c4800d000604342a280f709de) (ReplayFast.packedGroup 0 0x55580010f522a9a000c3c7000a003c006800b05e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040480080000000040800000000000040008080480200000a4100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040480080000000040800000000000040008080480200000a4100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040480080000000040800000000000040008080480200000a4100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 55, 77, 87, 90, 99, 107, 122, 175, 182, 219, 231, 234, 242, 251] 0x8040480080000000040800000000000040008080480200000a4100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
