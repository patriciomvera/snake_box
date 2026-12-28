import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x14267d284)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee1642b853) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3c871) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1822fc50841)) (.fork (leaf 0xe21bc3584f) (leaf 0xbc571238))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1762744d81b) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14e86c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xde1a433863) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x11218d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1a23346288d)) (.fork (leaf 0x1f22043c875) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1ca2d452885) (leaf 0x128e4a492)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1546a1540)) (leaf 0x1722d452835)) (.fork (leaf 0xfa1742a84d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c2364688a1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19e32463847)) (.fork (leaf 0xfa1e43a835) (leaf 0x120890))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1c230450899) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xde1b435863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b635469853)) (.fork (leaf 0x1fa2043e86d) (leaf 0x12681c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc788e1)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 41 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 46 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x14be9028a)) (leaf 0x16e2d459893)) (.fork (leaf 0x108159) (leaf 0xd212414809))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3846f8db)) (.fork (leaf 0x12621441803) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21bc34851) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1776e72a2)) (leaf 0x1f22e454899)) (.fork (leaf 0xd219c24829) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a464869)) (.fork (leaf 0x13a2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x15229c52829) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x15eeb6294)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1c619c32863) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1922a444809) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21dc33837) (leaf 0x122894))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15229451885) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1da1b43584d) (leaf 0x11b886))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1b22e44c895) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3785f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x42004)) (.fork (leaf 0x15a2ac4682d) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 49 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x144858)) (leaf 0x1822c454891)) (.fork (leaf 0xf21642b849) (leaf 0x5209404805))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f236464859)) (.fork (leaf 0x2022043c841) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xfe1c43782f) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b458871)) (.fork (leaf 0x13a26c4a88d) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x16fed85ae)) (leaf 0x1822e45a899)) (.fork (leaf 0xee19c31827) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16e2a453887) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x157ea854e)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfe17c2d84f) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ce39471863)) (.fork (leaf 0x15224444885) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d2344648c7)) (.fork (leaf 0x105175) (leaf 0x121892))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x2b3)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf61ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x16e25c49887) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fe2043f87b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023f4788c1)) (.fork (leaf 0x1762b45582b) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 47 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x150e9a28c)) (leaf 0x1762dc59893)) (.fork (leaf 0xbe16c2981b) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3846f89f)) (.fork (leaf 0x18a25444885) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1aa33462885)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1101f7)) (.fork (leaf 0x1c23045089f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x154878)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21c434829) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622a452829) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd219431845) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x105133) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x15a2744888d) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d63346588b)) (.fork (leaf 0x1021e43b875) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2a452885) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1141bf)) (.fork (leaf 0x1da1c43684d) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc3)) (.fork (leaf 0x15a2944682d) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 45 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x144e82286)) (leaf 0x1822c4568a9)) (.fork (leaf 0xee15c29847) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23846c899)) (.fork (leaf 0x1021f43c871) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1822e450841)) (.fork (leaf 0xe21bc3384f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x16ced229c)) (leaf 0x1722dc54899)) (.fork (leaf 0xee1bc33863) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23c4748e5)) (.fork (leaf 0x340580a012223044010) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1da3344684d)) (.fork (leaf 0x1021e434859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15229c51887) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x156ea6290)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x400708de1b836050060)) (.fork (leaf 0x12e23c43883) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1d432835) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23645c879)) (.fork (leaf 0x1c62ac528a3) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61bc35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x115195) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b634c49853)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023f47c8e1)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 42 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 47 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1468dc)) (leaf 0x1762d459833)) (.fork (leaf 0xf61742d853) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x10712b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x12a22442883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1aa32462885)) (.fork (leaf 0x1e22043886d) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x153876)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21a432849) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2744a893) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e2344668c9)) (.fork (leaf 0x104a07) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15229c44829) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x161ebc296)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1c619c31823) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a23445885) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1c43684d) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1b22844c819) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x5b036)) (.fork (leaf 0x1da2c45688d) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x14968b288)) (leaf 0x10e1b1)) (.fork (leaf 0xf21642a819) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f636c698cb)) (.fork (leaf 0x14621c42883) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1de1fc3786b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1736df2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe21a433849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1a626c49883) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e32c6388f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16e29c51827) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x14a864)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0x1be1fc2f81f) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce38c51863)) (.fork (leaf 0x15222442809) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1e43b867) (leaf 0xce595242))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c62cc51883) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x2bb)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xe21b43584d) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x102151) (leaf 0x2023e478881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(inc h 43 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x15369f28e)) (leaf 0x1171b3)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x116a2b)) (.fork (leaf 0x3105209411822042804) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1aa31442845)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1c22844e891) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1558fa)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1d21c434829) (leaf 0x119802))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16a2744a885) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1c234464851)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1d22c454829) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x14d8ea)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea19431845) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a2344280d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a23346588d)) (.fork (leaf 0xf21dc34859) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161fb)) (.fork (leaf 0x16a2b452885) (leaf 0x127e48276))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xda1942682d) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10d1ef)) (.fork (leaf 0x1762744d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1f23846c8d5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xea15429815) (leaf 0x73)) (.fork (leaf 0x17e2c45788f) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x143856)) (leaf 0x1822c4578a9)) (.fork (leaf 0xee17c2b853) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c236464899)) (.fork (leaf 0x1021fc38841) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1822e4588a1)) (.fork (leaf 0x1de1c43786b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1e23bc68871)) (.fork (leaf 0x17626c4981b) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x16bed029c)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219c31847) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3446684d)) (.fork (leaf 0x1f21e43a869) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1488e0)) (leaf 0x16a2944a835)) (.fork (leaf 0xfa1742a81d) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x400708de1b034050060)) (.fork (leaf 0x12e23c44887) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae32463887)) (.fork (leaf 0xf21d42a835) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1c230450821) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1ac3184b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3b47586d)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d43685d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc708c1)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 126, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14ce9228a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe1742d853) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x10ea1b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19a32462845)) (.fork (leaf 0xe21b434851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe21a432849) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x16a2644a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1e2384688cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c4548a7) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x14b8e6)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1c619431823) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394718a5)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1dc33857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a29451885) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xe21b43284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10f1ed)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc3785f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x54028)) (.fork (leaf 0x1da2c4568a5) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 44 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x148689288)) (leaf 0x1e22c454891)) (.fork (leaf 0xf21642b819) (leaf 0x11221404805))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x106181) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x400608be1782c050040)) (.fork (leaf 0x1de1c43784f) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a468871)) (.fork (leaf 0x1422744681d) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1706d95b0)) (leaf 0x1722d454899)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d2394648a9)) (.fork (leaf 0x1a625c49883) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1f43d85b) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x16e2a453827) (leaf 0x12be5049e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x15aeae55a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1be1fc2f857) (leaf 0xa213424845))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ca38c51863)) (.fork (leaf 0x19226444885) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a232462889)) (.fork (leaf 0x10a175) (leaf 0xcd593242))) (.fork (.fork (leaf 0x102145) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1c62cc558a3) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2b7)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fe2043f877) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x2023e4788e1)) (.fork (leaf 0x1762ac5188b) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 43 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 63 0 2 (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 54 7 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 48 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(start h 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1478de)) (leaf 0x16e2cc51893)) (.fork (leaf 0xb614c2581b) (leaf 0x420740c815))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x14a25446885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x19a31442845)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc6585308))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1181f7)) (.fork (leaf 0x1c22844e899) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x181efc2a8)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21a424829) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2644a885) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e2384688c9)) (.fork (leaf 0x1fa1f43d875) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1d22c454889) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x165ec4298)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xea1b432863) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x10a133) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15a27446885) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e43b875) (leaf 0x123816))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10f1fb)) (.fork (leaf 0x16a2a452825) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x118a2f)) (.fork (leaf 0xfa1b43284d) (leaf 0x11c888))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1762744d893) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1f23646b859)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba15429815) (leaf 0x6604c)) (.fork (leaf 0x1da2b44682d) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x145e84286)) (leaf 0x1822c456891)) (.fork (leaf 0xee15c29817) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c23644c859)) (.fork (leaf 0x1021f438841) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1822c450841)) (.fork (leaf 0x1de1c437867) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1422744d895) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x14f8ee)) (leaf 0x1f22e45b899)) (.fork (leaf 0xde19c31827) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a626c4a893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1f22043c859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1576a754c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x10915d) (leaf 0x16a2cc1a833))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15222443885) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0xea1942a835) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xca13422805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c629451883) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x158900)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1ac3182b) (leaf 0x11a884))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10d1d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023f47c881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 47 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x14fe9828c)) (leaf 0x16a2cc51833)) (.fork (leaf 0xbe16c2984b) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x12a23444885) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x19231442845)) (.fork (leaf 0x1e220438869) (leaf 0xc458123c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17def42a6)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd219424829) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x13a2644a885) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43d85d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1622a452889) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x14c868)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xda1a432863) (leaf 0x1021e438869))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2744688b) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b63346588b)) (.fork (leaf 0xee19c2b837) (leaf 0xd259d244))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1da1f43886d) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x60040)) (.fork (leaf 0x1da2c45682d) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 45 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14585a)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b216424819) (leaf 0xb21240c809))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f636c6989b)) (.fork (leaf 0x14622c42883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x108a0f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x151872)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xf21a433849) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1622a4538a5) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x15deb4294)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x10aa13) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1922a448889) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfe1e43b837) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2bf)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xfa1b43582d) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c895) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x12789e))) (.fork (.fork (leaf 0x10c151) (leaf 0x2023c4708c1)) (.fork (leaf 0x1da2c4568ab) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 49 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x153ea053e)) (leaf 0x16a2cc52895)) (.fork (leaf 0xba16c2681d) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3105209411021441004) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1111c5)) (.fork (leaf 0xfa1e43a865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1822844e821) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1857032aa)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21e434829) (leaf 0xb0559232))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13a25442815) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1e238468851)) (.fork (leaf 0x1fa2043e875) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1d22a444829) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x168eca29a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xca18c22825) (leaf 0x19231444885))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1da3346588d)) (.fork (leaf 0x1f21e43b859) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x19214424809) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2b452825) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1822fc588a1)) (.fork (leaf 0x1da1f43682d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x114a27)) (.fork (leaf 0x13a26c4581b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3e871) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x7f07e)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 46 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x142e7e284)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c29817) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1021fc3c841) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b62744d81b) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x14e8ec)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xee1a433863) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e23c4580f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1da3446688d)) (.fork (leaf 0xf21d434859) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d452825) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x148860)) (leaf 0x1722d44a835)) (.fork (leaf 0xba1542681d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21d432835) (leaf 0xc958b240))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x1c230450891) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x188f0a612)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf61b435863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1aa34c49853)) (.fork (leaf 0x1fa2043e85d) (leaf 0x12689c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023fc788c1)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 41 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x14c69128a)) (leaf 0x16e2d459833)) (.fork (leaf 0x10c159) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c237c6d85f)) (.fork (leaf 0x14621441803) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a32462885)) (.fork (leaf 0x1021c436869) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1528f4)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21c434865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23a454869)) (.fork (leaf 0x13225449885) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1622a453889) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x14b866)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1c61ac32863) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da394718c5)) (.fork (leaf 0x13623c4688b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21dc2b837) (leaf 0xd0599244))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1c436865) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1722644a819) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1ec3783f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x4e01c)) (.fork (leaf 0x1da2b45582d) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1448d8)) (leaf 0x1e2304588a9)) (.fork (leaf 0xb215c24819) (leaf 0x9211404805))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c698cb)) (.fork (leaf 0x3004004087e0f81e030040) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1de1fc3886f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1422744a81d) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1706d929e)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xce18c23827) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a472869)) (.fork (leaf 0x1a626c4b893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x15a6ad558)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d639471863)) (.fork (leaf 0x15226444885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d2344648c5)) (.fork (leaf 0x108175) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1c629c51883) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2b5)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xd618c2582b) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e25c49817) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe214424811) (leaf 0x2023f4708c1)) (.fork (leaf 0x1762bc558a3) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 64 [63, 62, 60, 48, 32, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 48 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14785e)) (leaf 0x1762dc59833)) (.fork (leaf 0xf616c2984b) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x12a22442805) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ca33462885)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x112a23)) (.fork (leaf 0x1822844e899) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1816fb2a8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1d21e438869) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2644a885) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c234466851)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d22a452829) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1656c3298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xd219431825) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x108133) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2744888d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1d63346584b)) (.fork (leaf 0xf21dc3a869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb214424845) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1171bf)) (.fork (leaf 0x1da1c43682d) (leaf 0x11c808))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x13a26c4988b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1f23646b899)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x64048)) (.fork (leaf 0x1da2b45282d) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 66 [68, 74, 2] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x145683286)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xae14c23817) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1f23846c859)) (.fork (leaf 0x1021f43c841) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x2023045c841)) (.fork (leaf 0xe21bc3382f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b474871)) (.fork (leaf 0x11519b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x14f86e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xde19c31847) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a625c4a893) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1f22043c869) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15229c51827) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1576a7290)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1da2b43682d))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14e23c43883) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19231c43847)) (.fork (leaf 0xfa1d42a835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x158880)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde1ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x3a43c86d0d61a834c61092)) (.fork (leaf 0x1fa1f43685d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213424811) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 42 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 47 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 105 [106, 107, 109, 97, 121, 73] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x14f69728c)) (leaf 0x16a2cc51893)) (.fork (leaf 0xba16c2981b) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x18a25442883) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca32462885)) (.fork (leaf 0x1021c434851) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1538f6)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf21a432829) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a25449885) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1a233464891)) (.fork (leaf 0x1021f43d875) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1d22a453829) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1626bd296)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1c61ac31823) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744688b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a2a452885) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xfa1c43682d) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1b226444819) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x128820))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x5d03a)) (.fork (leaf 0x1622b44682d) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 45 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x149e8c288)) (leaf 0x1101b1)) (.fork (leaf 0xf216424819) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b634c6589b)) (.fork (leaf 0x12622c42883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1de1fc37867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x173ee02a0)) (leaf 0x1822e454899)) (.fork (leaf 0xe21a433829) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23c474869)) (.fork (leaf 0x1a62cc4d893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14a8e4)) (leaf 0x17e2dc59837)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d638c51863)) (.fork (leaf 0x19222442809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfe1e43b857) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2bd)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xe21b43582d) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b895) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c69897)) (.fork (leaf 0x1fe2043f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0x104151) (leaf 0x2023e4708c1)) (.fork (leaf 0x1622b45588d) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 43 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x153ea028e)) (leaf 0x1722d459835)) (.fork (leaf 0xfa1742d84d) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3105209411821441004) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc74879)) (.fork (leaf 0x1c23045089d) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xf21a424829) (leaf 0x119882))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d638c658ab)) (.fork (leaf 0x1aa2744a885) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e238468891)) (.fork (leaf 0x1021f43a85d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1d22e454829) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1686c929a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xea19431825) (leaf 0x15229444885))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2b446885) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1da334658c5)) (.fork (leaf 0x1f21e43b869) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19216428849) (leaf 0x2023f47d87d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1822fc5c841)) (.fork (leaf 0xfa1b42682d) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1131ef)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3e879) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3)) (.fork (leaf 0x1de2c45788f) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 46 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 84 [92, 116, 20] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1438d6)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xbe15c29817) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c236464859)) (.fork (leaf 0x2022043f871) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822e458841)) (.fork (leaf 0xfe1c437867) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16c6d129c)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xd219c31827) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a22444788d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1a23344684d)) (.fork (leaf 0x1f21e43a859) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1566a5290)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xfa1742681d) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x400708de1b834050060)) (.fork (leaf 0x14e23c44887) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae32463847)) (.fork (leaf 0xfa1d432855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a45c879)) (.fork (leaf 0x1c629c528a3) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1578fe)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3182b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x114195) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae34c49853)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 47 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x14d69328a)) (leaf 0x1762d459893)) (.fork (leaf 0xba16c2984b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x10612b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x11a22442883) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c436851) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x17e2844f88f) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x17aeee2a4)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe21a432829) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10e1e9)) (.fork (leaf 0x13a25449885) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c2344668c9)) (.fork (leaf 0x102a03) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1616bb296)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a23445885) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1dc33837) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16a29451885) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xe21b43282d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1131ed)) (.fork (leaf 0x1722844c819) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1dc3783f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x5a034)) (.fork (leaf 0x1622b45282d) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(bitC h 20 0 2 (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x148e8a288)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xb215424819) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1be36c6989b)) (.fork (leaf 0x12621c42883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1de1c43782f) (leaf 0xc057923a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x13a2544681d) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1508f0)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xf21c434867) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1f43d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1ce2a453827) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x15b6af55c)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d639c71863)) (.fork (leaf 0x1922a444885) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d234464889)) (.fork (leaf 0x10c175) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x103145) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c62ac51883) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x2b9)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfa1c43686b) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e25c43817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fe2043f86f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762ac5182b) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 43 5 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 48 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x152e9e28e)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xf616c2981b) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1151df)) (.fork (leaf 0x18a2944a885) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462885)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844e891) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15587a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d21c434849) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1c234464891)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1622a444829) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xda19431825) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a27446885) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da344668cb)) (.fork (leaf 0x1f22043c877) (leaf 0x123896))) (.fork (.fork (leaf 0xd216424845) (leaf 0x110a1f)) (.fork (leaf 0x1ca2a452885) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xfa1b43282d) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x13a26c4981b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xea15429845) (leaf 0x70060)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 46 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(filled h 47 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x146685286)) (leaf 0x1e2304588ad)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x3205404805))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f236464899)) (.fork (leaf 0x1021e438841) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x20230458841)) (.fork (leaf 0xfe1c43784f) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23b468871)) (.fork (leaf 0x1422744d88d) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x16fed829e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xee19c31847) (leaf 0x1722d4548a5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a625449883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1f21e434859) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x157ea8290)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10c15d) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1922a444887) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x10d1c7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x121812))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c62ac538a3) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x18ff182b0)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61ac3184b) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b235469895)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f4788e1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 47 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 63 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x15069928c)) (leaf 0x1762dc598a3)) (.fork (leaf 0xf617c2d853) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c237c6785f)) (.fork (leaf 0x18a23444885) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca354668c5)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1c22844f89d) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x17e6f52a6)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xf21c434849) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2744c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1e2384688cd)) (.fork (leaf 0x1fa2043e87b) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14c8e8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xea1a432863) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a24446885) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b63346584b)) (.fork (leaf 0x106a0b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15a2a452825) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1101bf)) (.fork (leaf 0xe21b42682d) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x17627c4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1c23646b899)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x43)) (.fork (leaf 0x1da2b45288d) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 45 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1458da)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c42883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21bc36851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x176ee62a2)) (leaf 0x1f23045c899)) (.fork (leaf 0xf21a433829) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4648a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1d22a4538a5) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x15e6b5294)) (leaf 0x16e2cc53837)) (.fork (leaf 0x10c15f) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1922a44c889) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xf21dc33857) (leaf 0x122814))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x63e)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1b22644a889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1622b45582d) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 49 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(finish h)⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1546a128e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xfa1742d81d) (leaf 0x14226410819))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c688a1)) (.fork (leaf 0x3105208c11021441004) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x120810))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1c22844e821) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15687c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d21a424829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43685d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1696cb29a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1da344668c5)) (.fork (leaf 0x1021e43a859) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47687d)) (.fork (leaf 0x15a29442825) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1c43786b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1b235464899)) (.fork (leaf 0x1021fc3e841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 46 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fcc104c07f04132a5c104c537041314c4104c2090417079c105cbf50417248c4b04207897a081e25d820796ae081e5f9820781de081e4fe81608403051c100cbfd04032ecc100cbe904032c74100cbab04032eb4100c201040f2fd4103c20704170594105c81f041707fc105c877041721d4105c0bd041703cc105c0a50417082c106c4bd041b12ec106cb57041b2fcc106ca0317ed082e101820b9822082e5f0820b90a6082e360820b82c2082e5108bf684133174104c4e5041301fc298420795d6081e57882078962081629b820598ba14c2100cbb304032fa4100cb1d04030804102c877040b207c102c165040b2bac102caf1040b12c4102c537040b2b7c102c4eb171508065f48201827e08060b28201903e080605e8201909e067a052c0a510a5051e5fe81479766051e5f48147963a051e5ac8147975a051e5748147828e080657782018962080629b820189d62e2a0fccbe903f321dc0fcc87103f320840fcc0f302c1037e0fb80df97fa037e5d980df97d2037e58e80df96a2037e5a980df83f2037e5fe80df9766037e5f480df963a037e5d680df9756037e06f8be483a728840b040df994e037e5f980df8096037e65380df97e6037e25f80df826a037e07580df97d2037e58e80df8406037e01080df83fe037e0b280df8012037e57480df95de037e55280df8a6e037e55380df80de037e31280df82c6037e5fb80df939a037e0e980df93f2037e51080df81be0806410887683ff2fa40ffc81f03ff1e6443b41f997d207e658e81f9976607e65a881f996a607e665381f997e607e65ad81f983f207fe20e81ff97ca07fe02581ff83fa07fe0ba81ff97ee07fe5f181ff834a07fe4fc81ff93da07fe0b081ff904207fe354885283fb04040fecbe503f701ec0fdc1a503f70a0c42341f997d207e650081f993e607e60b081f9904207e6365887483ef2ff40fbcbb303ef2fa40fbcb1d03ef0c8c0fbc60f03ef2d440fbcb5303ef329c0fbcbf303ef2fdc0fbcbfd03ef2ecc0fbcbe903ef2c740fbca0b03ef28240fbc9f903ef27b40fbc1f703f32eac0fcca2103f305840fcc82103f321d40fcc6d303f3040c0fcc04b17c907de5f481f796b607de0b081f7904207de43a81f78da607de08181f780962f920fac16103eb28840facb5b175507be44981ef910207be5f681ef85e22fa20f6c2f103db0c3c0c641eb89d614ba0f4cbf703d3288452441e793722fda0f2cb2703cb2c7c0f2cbe903cb15ac5fe41e3888e078e52181e1934e2fd20efc77b03bf1d8c0b241dd948a2fda0edc73b03b72f8c0edc07703b702a40a841d98b3207665b68bfc83af08540ebc21d02c507565fe81d596b207565dc81d5975a07560a38b88839f2fac0e7cb65039f1c1c46141c59416071650481c59406071608081bd80962fca0ddc07d17e906e62fa8bfc836b17cc5fe41b38d66211a0d8cbed036305dc48841ab92222fb20cecb51033b32bc5a74199871a2fca0c8cbfb16e1037e5f880df97f6037a0c7ca4317ed063648c8bec831720740c5c82903130af45f4418785e20af20c2c89316a5060e4da8bf6830322645a5417f97e605fe4d7817f937a05fe5fa80b5867a0e0a057cb5d170901fe282807f8a1a058a03dc0af00f72f8c03dc6bd00f702d45f0400b80fe002e5f1800b8cf2002e03d8be080130024005cc6b001505ee004817b98d2002a003c009000f319c0054005800a001e631800682e300140b8cc61000d05ae002816b98be001a0b4c00902d331140054003800a000e619800680030004001cc2b0005059e00081679852000a0b2cbfb02cb2fc4604416397f2058e5f78c0682c32fc40b0cbfb1809057e5f7815f97f2300a0a7cab700150536557800a82972ab400541499556002a0a3caa90015050e53a800a827f29cc005413d94e2002a09dca6f001504de535800a826b29a4005413394c2002a098ca5f001504be52e800a825b002c096ca5900110486005812194ae002208fc00b023f2944004411b943a001a08aca19000d03fe50b800681fb285400340fb9426001a07bc9e5000d03ce4f0800681e3277c00340ef93b6001a076c9d9000d03ae4ea800681cf274400340e1939e001a06fc9cb000d037600380dd9392001206dc00701b7271400240d9800e03664e0800481af266c00140d18eb2002a065c755001503263a8800a818b1d2c00540bf8e92002a05ec747001502ee34d800681731a6400340b78d22001a053c68d000d029634580068147134c004409d899a002204dc4cb001102662648008812f131c0044095898a0022049c4c1001102462498008811f1244004408d891e0022044c48d0011021e2448008810b1214004408389020022040c47d001101ce23d800880df11dc004406d88e60022032c00900cb119c00540638012018e230800a80c310dc002405f8862001202ec42b0009016e214800480b310940024057881a001202ac4070009014e201800480a31004002404f87fa0012024c3f70009010e1f88004807b0fbc002403b87d6001201cc00500730f7c0034035877a0002019c3bb000100c61dc8000805f0edc000402d876a0002015c251000100a61268000804b0614004402383020022010c17f0011007e0b48000803b024c002401b810e000200cc0850001005e02e8000802b014c000401380620002007c02b0001) (ReplayFast.packedGroup 6 0x44006c00d17fd0bbe06382ef819a2ffa175cb2516a10b96143823c85c321d45f442df90460b7e1358be885bb066c16ec1b704490b6e4288be68477067c11dc23b17cd0b3e1758bea838702ac16741bf838606fe0df8bfe85b313ec11f42d7909a0b5e31b884e85a72134169c84f05a701ec169cc830265020e2998083810614ba168c4b705a32a845f942cf80960402166c63917c10b2617b82c985e20b2617c82c997fa0b265f482c9963a0b1e5d68bfc858b248c5f042bf857e0af2161c00b058701f415e42c196362d4215fcbf5057f32044c942bd931e2fd2158cba917f90aa615882a8857726d452142b9982e08fa081c8d102072364081cbeb0207095c5f440b38166040e0698102856f2fdc15bc9a3056f28b452342b582320ad6091815e850f0734143c1c102c502ce14380b3820202ce61880b28567095c159c26b10a10ac618782b191a62faa156cbf7055b288c52342ab860e0aae18c82ab97da0aa646d8be882a301f40a842a597fa0a9645982a58f9e0a9645182a5975a0a9658c81648143030c050c0a1021504ae5e8812b959e2e02094c129025704ac0af42a397ee0a8e52382a381d6290a150c1c70543072c5ff429f91a2245a14dcbe905370a0c14dc2bd0537033414dc1c717fd054e5f1815382a60a6e61a815485332f8414cc643053331f431d429797d20a5e13582bc852b26bc14ac9bd05270e9c5fa424184822fa2059c0b302bd0a465af82918b462ff2147c3a917e90a360f2828d8aba2d4a0adc15b17c50a2e5f4828b85060a2e414828b84d62faa144ca1104e90a1e0818287981e041a141c2bb17d109fe40e827f904609f61748bea84f72f940d0427993ee09e64f5816084ef2f8c13bc71f04ef31fc38e4275952e2d2a139c15117c509c65fa8271958209c60a7899284df068c07b426d815a09b604f815e84cf1d9c133c82510a509960968265823e0996289826584a22ff2131c2ff04c70bc4131c30104c72ff4131cbeb04c72d745d6426187062fca12fc60b06550976575825d95d2059212aca4317ed094e15c8be884a32bbc128caf102c9093e4da824f937214ba126cbed049b2f74126c80f1221092e5fb824b9486092e6568a4a84072f94101c4b1040509264018249901a3002123c3c90a5d09160d28be48477067c11d424389d6090e306852e848320745f5423d84062f9211dc1a10477069411dcbe104771ae44234235844a14da118c197046306b4112422d86f608b61c0852e80db2f94036c20300db01b4116c49b02c508ae5e48b4a845310745f9422797c6089e37f871c82771f3c09d42258a0e089627f81628443234448c421f91862faa10cc6a904331afc0b04217857e2fa210ac38b17e504ae380812b82562faa109cbed04271cec109cbdb122108464d38a42841f2fcc107c387041f31641c5420d870e2fca105c4170417104c0af419d833a082e5a5820b826e082e54481648413165c104c5a304132b74104cbcb1711081e46c891880a32ff4028c04f00a301442f9420197962d2a0fec2ff066d07e62f781f9813217ca0fbcadd170107d65158160828f2f940cb413f97562ff209dc7cd02c904d65f38135903a213a099c151026701d45f040bd903a213a052c2f7014b0bc4052c2f9014b07bc052c0a5017903de5f280f7840603de01080f38112058a06fc9fd01bf27c40b040a583ee02965fb80a597fa02965d980a597d2029658e80a581be02965a880a596a602964f680a581e6029609980a481bf2fdc06fcbfd01bf2ecc06fcbe901bf2c7406fc0df01ef2a2407bcb5701ef27b407bc0f301ef02943c140df97ee037e00380df97fa037e5d980df97d2037e58e80df81ee037e5ab80df9526037e54780df8266037e06f813597e604d65f28135814a04d6025813597ca04d65fb813597fa04d61018135804204d6044813580fe04d60b18135974e04d65d68135812604d607e8135944e04d6297813587aa04d6521813583f604d60b08135840e04d635b8135883604d60be8100814b2fa4052c821014b029443a40f797fa03de5f480f7963a03de4f680f781e603de41080f790ea03de052878281bf2a4c06fc12f01bf14dc06fc4eb170102f60f780bd85f202f617880bd85ee02f60fb80bd81be02f605e8be481e72ff4079cbb301e727e40fa40ef95be03be2788bf4817b051c05ecbfd017b080405ecb5b017b02f4077c16501df2fa4077c0f301df2084077c0ef01ef03dc0d240ef97fa03be5d980ef97d203be58e80ef82c203be077813596ae04d609a813b827604fe0fc8ba681df2ff4077cbe901df03bc09fc0eb027f21c409fc13f174d03de5f480f797fa03de10080f796b603de0a380f7817a03de0b280f7976603de58e80f781ee07f65ab81fd950607f65f981fd809607f60fe8207833e211a0fec6b703fb1afc0fecbe303fb106c0fec17503f907fe04b81ff813a14da07bc9f917ed03ce5fe80f3976603ce5f480f3963a03ce43b80f390ea03ce09f80f3827603ce5d380f396ae03ce07980f7834a03de05280f782c203de0708852817b2ff405ecbb3017b2fa405ecb1d017b05a405ec81f017b07fc05ec877017b21d405ec0bd01ef029407bc20701ef080c07bcc1101ef068c07bcbe101ef214c07bc6c101ef058407bc0f301ef03bc07bc0f70413012c104c04d04132e9c104cb570413)) (q (ReplayFast.packedGroup 6 0x4d6212813585fe04d617b813597d204d65f58135885204d65f38135910204d609a842b97ca0692042c261010b02140b1442997ca067a212cbed084b2ff4212c42508532f9c214c0a508532fac213cb5d170d10965f2819e852f2fd414bc9a7052d0f9e1f38bec88032fdc200c40708031aec20044238ef22f82210cb4b084332745aa441f896a091a05ccbe1017319d405cc40701730e2c05cc299017302e420fc161083b24a41a9441180961046105810081170f3c045c047011501a6034841180e22ffa1b3cb5d1711025604a836681632f8c058c07b016302c4208c375082319d45f0440f967a0fc2206cac3081b2b5c0b2440982760e6a1b4cb5b081905660ac8bfc80672fd4019c3c3006714d4019c03306d1101e35384078d760582065cbfd0197087c065c39b0197032c12e43f997fa0fe637a83f9880e0bd214bc92306b104a65fb812997da04a61fc8129866a04a61f4812982ea04a65fe8129881204a65f58129833e04a65f38129910204a61ab8129970e04a6279812996b604a62058129881a04a61ba8129801604a611f8129834a04a60d18129832604a610e812985e604a61a68129850e04a60b1812984fa04a614b81298ada04a2206cbf7081b1aa4206c6bf081b100410c440b84ee102e5f081a088132d745c3440783a6101e58d813e880b2fdc202c9a7080b280c1b2440396ba2e1a094cbf702531bdc094c703025304a4201c16b08070584200c9ed078d0ffe0ba83ff97c608ea1fec6b917c10fee5fe83fb96360fee0758b508513041c144c3f305130a245f943f986a22e1a1fbcbf707ef280c15d43f58a120fd6280816287e7041c1f9cc1d02150fbe5f383ef97c60fbe4fc83ef93da0fba1f8cb9107050fbe0b083ef84320fbe1c680bb81760e521f6c2f117d504ce355813287d70cd41f5cc5306550fa65f683e78c0a0de21f2c0ff02c10f8e41283b687c3062c1f0c29717d50f7e187829687bb2f8c1eec2b502ad0f6e46883db82060f6e5f583db861e06221ecc1e507b30a5c1c743d783460f5e0c983d7850e0f5e1a0823c87ab0f4412a43cd92620d4a1e5cbf70797074c1c143c797ee0f1e0e9838287832ff41e0c2ab07490efe1558bfc877b2fcc1dec3c904c10b9660882e5835a0b921ddc4b517e50ee60cf83b9834a0ee60d083b986de0ee63598be0837f151c0df41d3944e074a1c9c16904a103160438162817f031405fc0bf07210326064839285c32c7417043b795060ede547816486d705941b5c82506d71f341c84137969604de09b8b5084bb059412ec25d06d50ed656e8b8c86d72c641634341895a0d062508162837f0d041b54011837e00460088162876729f41d9cb1916a50c0e465830391b20c0a1d8cbed0763183419543af849e0eb61ea8bf287572fd41d5c9b306b10b4e1698be286170a8c1854291947228da0e8c29103a10b4e1698be686170c2c5f14327853a0c9a152c7cd054909be1378be486431abc19042f985ee0be21d4c29f17d90b5e16b8be684bf097c5f640bd817a2f9a0bfc9b502fd076e3a281da80b301645f1405b80b62f8a0fcc1f917f90e9e002843885db0bb45f542e785ce2faa171c2e317d50e962f78bfc8743231c5f5439d922e2fb21cdc8c117d50e661d68bf4870b0e145f94397974e2ff21cac71f17c50e4e4388be8872323145f5438f909e2f9a1c6c84d17cd0e2e38d8be28713291c5fb4387949a2fda1c1ca4917ed0e064c88bf482e3001450f416d82e227a2000c00102d90dfe2f88bfc86fb17b45fe437b93262fd20b3c00714cd022e0b3808a865b0cb45f64335866a2fb21bcc33317d90cae1958bec86ef1c745f143758e322f8a1b9c63f17c105560aa8be286e321245f3436f908e2f9a0abc15717c50db61d58bf486d705ac1fd436987622fd21b3c3af17e90d965218bf6804f009c5f0436392be2fca1b0c95917e50d7e5fb835f85b2290a1aecbe306bb111c0a9435b97da0d6e39d891686b3262c5fa41d9852207660ec8bea86af2f245c0435581860d56069815e86a705ac4e940b5879202d602080b486a30bc41a8c2ff06a32fac1a8cb5d17f90d3616f834d84ae21221a4cbc917010d1e40e828a83772b540dd434597ce0d1618c8345908e0d1636081608673065419cc1a902c50cc6005833180fa0cc603a833197ea0cc65f083319246262a197c61d065f1864600432797d60c9e0698327854e0ba615a82e886472f8c191c43f0647048c0ab432180f60c8635c832182020c1601f8be081db2fdc076cbb7060903ae5fe80eb81d603b60768baa863f1e0418fc76702c90c765038bf6863702a4080431997ce0c664278319816e211a18ac89306550c4e005831380fa1c62188c2ff17f9061e0c38be886172fdc185ca4706171c64185c71d061703fc10c430997ca0c260d480f6860f2b345c642f985e20be617c830797fa0c1e5f48307963a2eaa182ca21148d0c0e5fe83038b2e2faa180c175060302ac08042fd935e0bf65fa82fd80ee0a5217dc81d10a10a564d78295852a0bee19e8bf485eb1bd417ac6ff02c10566180815991d62fa202fc38f00bf0e4c5ff405b80b6017e030815880b3016402fc05f02b105e60bc82f58e7e2f8a179c84917cd0b6639d82d98e7e0caa121c9b3048726bc12141d196ce2faa0e4c07d05b100460e8801183922ffa006c027001b) (ReplayFast.packedGroup 6 0x7ec1f1c36f07c70e3c1f1c3b707c707941f1c6b907c7063c1f1c82507c720b41f1cbe307c705e41f1cbeb07c70f141f1c18707c704741f1c11105410d7e0c0835f97c20d7e5f2835f835e0d7e255835f959e0d7e56e835f97ea0d7e5fb835f87920d7e5f9835f94060d7e5e4835f894a0d7e1e8835f95c20d7e56b835f95860d7e257835f97d60d7e1af83e38d720f8e1b283e3970e0f8e17983e382f20f8e30683e3904a0f8e29b83e3865a0f8e25183e3881a0f8e132826286bf2fdc1afcbc906bf12ac1afcbe306bf05d41afc3b1170d06065f28181835e0606255818195ba06065fa818197ee06061e4818197e60606501818197920606252818187a206065618181834e06066088181847a06062338181895e06065f5818183020d7e1af83e389662f8a0c0cbe7030306041f1c89907c50d7e1af84b78c1a2e1a259c175096702a4259c33509670a9c08544af97ce12be5fb84af979212be05284af86f212be3068b8688cf069c233cbe708cf3044233cadd08cf2fd4233cbf708cf0f24233cbf308cf280c233cbc908cf0f44233c89308cf07ec233c18f08cf05e4233c74108cf1cec233c0a108cf042c233cbe308cf034c23343e387c60e3a256cbe7095b1084256c881095b0edc256c81f071d12ae56e84ab97ea12ae5fb84ab979212ae1e484ab97e612ae50184ab87a212ae1a884ab86ca12ae1c384ab82f212ae25584ad97fa12b65c884ad96a212b64848334895705e4255c60503f912a60ef84a9904a0e3a252cadd094b2fd4252cbf7094b0f24252cbf3094b0f44252cbe5094b2b5c252cac3094b0b44252c4b1094b14ac252cbc9094b280c252c473094b2f9c252c22b094b2204252c893094b2d54252cbe9094b128c252c351094b0cb4252c17906c9128e1bc84a382b2128e17884a385fe128e1b584a396322ff2241c60f090512664d3849889430bc419b449d801609ca24dc9b517ed12662748bf4892f232c24bc8d1092f2fa424bc55d17f91256077852e88a3089c228cbe308a3101c1ba43a397ee0e8e1bb83a388a20e8a1c0c381070d124e16884938b0a2d2a248c0410165009e2588be4804b009401343e583fa2ff2108c21117ed0e8e1b283a385460e8e1c483a393f20f920d7c77f035f06bc5f0404d809a2f92062c09901890e7e191815e801b2f84006c3c3001b0e7c006c3a3001904fe0e9813f82c204fe5b5813e891f2f8c247c2f5072912361aa810481e7027407943bb87922fd2121c9a704870eec121448b886e2f82244c5070913126c29b44878b26058a1c0c0fb070112160c984858346058a241c4b10a5d078622381e183c22fda23fc8d11239096e12d847e82ab19d40aa42e985d22faa240c35117d100561398015802a055a23fc0c3050511f6465891c88f70a3c23dcc5506d911e65fb84798e820d9223bcbf708ef1d0423a43ff81060ffe1ff853288eb0ebc297425d84ba2ff2239cbe5033d11c65f5847182760e42237cb5308df329c5a8446d813a14d2235cb9116a111a619c8469810e0622233c13503b511965f9846585a211220acc2ab02b1118e0978b4a867f0cfc5f94461887e1186222835488bf0a9c11e4151888e054222ec56103110ebe5fb83af875e0d9222dc82707190a965fe82a597d60a961cd82a5843e0a9609d82a595e20a9222bcbf708af268c22bca2d070d10c626f8431843a08fa0d2cbe7034b0694218c431047511565f284558252115605d8455866611565f1845597da11560cf845597ce11560d28455834211565f084558d721156052845597d61156201845597fa115617f845597d2115640e837088a72fdc229c38908a732941c143ed87da2fa2228c37508a3029c1bb444f97c6113e33a844f84ee113e1ba844f81fe101a226cbe3089b19d4226c6b906e9112e45a837086672fb4199c60f066511261e4844989de14ba123c4af048d0e4e1c9807e8877074c1c4406b843601ae035823e81d703ac21dc2b108772bfc1c340af815e2ff221ccbe7034d10de5fa84378cf60a5a0b3ca8b02cf24ac0b3420d870a083662a820c886b2fdc21ac1d3086b09e41c3443397ce067a0ccc04b033110c664c8370827b04f4158436b86d62faa09ec13d027d10be2b18282885b04d4216c2b502a910ae1a88b8687ff02740b1415d84e60576620815c878b056c1e2cc2502ad0da60a88bf4869b106c5f9419988360402094c129017504d621e81358886057a094cbed025305d4094c60f065502ee5f680bb826a02ee21580bb97ca02ee19a80bb87fe02ee5f680bb97ce02ee19a80bb82fa02ee0ba80bb97c602ee5c380bb970202ee05d812986ca04a6440812997d204a60cc812996aa04a61688129960e04a61f3812981de04a6094834d97fa0d360fb834d88060d361b4834d97ea0d365f5834d86ea0d361e8834d8fde0d3633a834d8a6a0d361a683c597c20f1616783c5813a0b920cccbed03330cd40ccc17d033302ec0ccc38303332e440ccc3e717f902ee5f680bb866a02ee5fb80bb93f202ee4f680bb97ce02ee0ba80bb97c602ee0be80bb87ce02ee5fe80bb834a02ee5ad80bb86d202ee0b080bb81760bca021c0cf0087004c021c15f0087010c107403597e600d61e280358a6a00d61fa8035806a0666040819888572f940cf442986aa041a212cbe9084b0d54212c283084b15a40af413597da))) (q (q (ReplayFast.packedGroup 6 0xaae44f81aa836b2ff40dac2ab0369103e0fb8bf4834f069c5f243e387c60a0a1f8cbfd07e306d41f8cc7106f9014e080805380a6042a1f7c52f07df31c429a43e797ce0f9e03d83e781520f9e211836e87cb1d045fb43e383ca0f8e2be8b50804f0b44013c02716950f6627f83d989b214ca1e8c51117fd0b8656e8b8481932fa4064cb1d0193032417043a797262d4204dc0990137026c1d34117822e2ffa1c9c4ff06110dae62487f685c30b845f442498c36092630b8248869f074416741b38ef206ca194cbe1034d0b26277852e854b00740af425d97fa09765dd825c8197032c152cbbb17f906e604781b9811206e2131cbe304c71cec1ba425997c60966139825982b6096622282b4830f2fdc0c3c6a9030f1cec1e3418182ea06060be837682f30f841c74129869e2f8205dcbc917ed02c605880bb97922fda05cc82505e502c656780b195c202c65f280b182f202c624180b1817202c60c080b197ee02c630280b197fa02c630680b1958602c65c380b183a202c65ae80b196b602c65f580b1816202ee23980bb97ce02ee09480bb814a02ee44980bb8176061e0e281fa81772f9c05dcbeb01772d4405dc1370177079405dcb1b01772c7405dc1df01772fa405dc31901770e3c05dc3d90177058405dc28b017705ac19340b1959e02c605c80b18c0a02c65fe80b18c1a02c65c380b196b602c60e880b195c202c65f280b182f202c624180b1830202c605880ba82d327b40b4c9f902c102c65f180b197ee02c65f280b18e7602c6058816982d2061a058cbe301631cec058c1c5016302c412ccbe704b3224c1f7418797ee061e5f181878e76061e5f281878706061e5a88187944e061e22781879126061e5f08187834e2f9a0c0c60d03030ca40c0c0bb030307445c3416987e22e1a079c19501e706a4079c09d01e703cc23440b9959e02e657080b997ca02e656e80b997ea02e620f80b997e602e605c80ff94062fda05cc16901732f9405ccacf017305e405ccae1017314bc05cc4a701730b4405ccadd01732fd405cc41f01732fcc05cc5330173120c05ccad701732b0c05cc42101732d5405ccbe90173079405cc1810173061c05cc2590173056405cc35101730bfc05cc2a501732ff405cc39301732c6c05ccb1901730ac405cc165017303fc05cc0bf017305d405ccbe701732f8c05cc1a7017109661bc82598a5e09661688259890609665aa8259969609665fa8259883e09665f98259921209660ba825988a609660788259889e09665f08438830f2f9c0c3cbe9030f095c0c3c18703e506065aa818196960606449818182ea06060be8181889a0606229818197c206060a38181844a060603f818197fa060658c8181881e06065d0818186d60606164837882d32b3c0b4cbe502d305e40b4cae102d314bc0b4c2d102d32b740b4cbf502d3107c0b4cbf302d3120c0b4cad702d32b0c0b4c26302d305a40c0cbfd03032c640c0cb1d03032fa40c0cbf70303280c0c0cb4b0303060412cc47304b32f9c12cc89304b30cb412cc2f104b30d441b5416984c605a60f2816997ca05a6567816982f205a657081698a5e05a6253816985a205a656e816997ea05a620f816997e605a62998169890605a627f8169844a05a60b48259881a0966591825997d2096617f8259850e096619682598312096612c83d197ce0f4644983d196960f465018bf684c72f94131cacf04c705e4131cae104c714bc131c2d104c72b74131cbf504c7107c131cbf304c7120c131cb5504c7280c5fb418182b2060647d832c82f32b0c0bccadd02f32fd40bcc3c902f32fcc0bcc18102f32fa40bcc17904c7183c131cbf704c72f24131ca0304c7098c239417997ee05e65e481788787280c13142658e760cb2131c42104c72a0c131cbe704c7077c256417995ba05e65fa817997ee05e61e4817997e605e6501817997ee05e6131817982f20996132833680e701cc07b431b807e0c6a132c47304cb2f9c132cadd04cb2fd4132c18104cb2fa4132c3c904cb2fcc132c265078702945f5426595ae0996561826597ce0996440826584ca0f0e541831196462d5a131cadd04c72fd4131c3c904c72fcc131c3d104c70d94131ca0317ed060656e818197ea06065fb8181879206065f9818187a2060618881818302098e501836483030604131c60f04c7098c1e1cbe307870b645fb431197922fda131c18104c7183c131cbf704c7098c188cbd306232edc188c31106f1098e0c0826384c60f0e1a883c38c1e0f0e0ba833684cb2f9c132c4a902c9098e5708263959e098e25282638302098e30782638a6e098e56b82639586098e239826397ce098e1e182638946098e1bc826384c609960ac826585e20996132836a87872b741e1cbf507872fdc1e1c3c907872fcc1e1ca03078711cc1e1cbe7078706041e1c60f07872b5c1e1cac30787224c1e1c17507870f0c1f1c3e307cb0dac1f2ca8307cb2d5c1f2cb1907c90f8e30784a087872b741e1cbf507870f441e1c3c907872fcc1e1cbf70787280c1e1c90106c906060c083c397ce11ca1afc2ff07cd06be5fb81af8e760d920c0c181035f2f840d7cbe5035f06bc1afcadd06bf2fd41afcbf706bf0f241afcbf306bf280c1afcbc906bf0f3c1afc3d106bf0f0c1afcac306bf11cc1afc4ad06bf0d7c1f1c89307c72d2c1f1cb5107c7) (ReplayFast.packedGroup 6 0x2fb40b6c42b066903565f280d580f6035606a816d838a05b65a8816d82da0b965fe82e597ca0b96172839797c20682172cbe505cb0914172c51b05cb01ec172c1c505cb1b04172c35705cb2e1c172c0ef05cb1024172c3ef05cb079c267416d97ca05b603d816d81aa05b60e2816d96a205b6280816d848a05b628d816d819205b658d816d89fa05b60b5816d8d8205b61ab816d884e05b65c3816d97c205b6077816d97d605b60e8816d972205b601f816d863605b6029816d821605b611e816d856a05b622f816d853a05b6172816d899e05b6171816d83ce11b206ac50101ab091406ac0c901ab2f9406ac07b01ab180406ac19901ab2ff406acbf301ab071406ac58d01ab146c06ac4ad01ab041c06acbe101ab03540b6c6c102db074c0b6c4fd02db2c6c0b6cb5702db05b41cbc951070d03265f280c980f603265f480c981920e5e30683978bfa0e5e304839797da0e5e5fb839797fa0e5e43e8397838a12ba064cbe901932f94064c07b01932fdc064c0c9072f0b441cbc4b1072f22041cbcbc9072f07145a540c997d2032628080c98a2603220eacbfd03ab0ac40eac39703ab2d6c0eacb2b02c103265fe80c9976e032612280c997d203265f280c980f6032644080c9838a032658e80c98a3603265a880c996ae032630780c9833203262c680c997da03265f980c9895a032608380c991b203260ea80c9876e03265f080c9819214e636085398db213f2289c2450a272f94289c07b0a271814289c6010a272fb4289c5190a2721f4289c1c50a27146c289cb510a2704dc289cb810a270524289cb870a2703bc289c4630a270fbc289c1650a27079c289c81f0a270e1c289c38f0a271024289c1a70a710e7e03d839f8a260e7e001839f8d520e7a289c5010a2701ec289c18f0a271c4c289c3230a270d54289c3870a27042c289c51303a514e63608be08a5b1aa4296c6bf0a57074c22940cd806e0336066810a89830b44260c4b509831304100452987e614a600e84108a4f2c6c293c1610a4f091428d45258d8214965f081a08a371aac28dc3190a37069c5f045178206145e16f838e80d301a428bcbff0a2f04740a9433b97ca0cee5f9833b8a360cee025833b867603da28ac5150a2f145c0344523882a148e20c82b48a3f12b428fc03f0a3f1064152451d99062f8228dcbf30a37012c1de44fd89fa058228ccbed0a332f6c5fb45138d820c12287cbf70a1f2f54287c9b5031d1426589818e82ff01140bf450583422f92280c6b30a01129e2538bea8a032f94280cbe1034113f65ad8b8689f313e45f6447f8e8211fa27cc741049913de5f684f79772088227aca0517e513ce142838e80930124174447f978a11fa1e5cbf707972f141e54235836e08d2278c11d17fd0f965e481f686c72fb41b1cbcb06c70f940d5414382860d8a11ac19b046913b65f284ed9822080a273c11102b509061a8824185ee090215ec387057b03ec15e41ad8a820e3a0cbc197035b06b40b144e58bfe2ff2204c0fd0811138e1c484e38546138e07e816088772fdc21dcbc10875138625884e18c1e14da13aca0304e9136e03e823e817302e45f344d58e7613565ee891c89a72fac269c11904f908361068bf2853f0a7c5f643ff847e0ffe01183fe821f043c0af440981e205820b3c78102cd04a6496812887f3269c5f9413d97d604f609e83f987f21022268cbe5033d133e5fb84cf97920e1a099cbe3026701ec0994293910e12ba04ac095052505265c0814982922e1a266ca97099b2fcc266c04b17c9132e27f853684530c7411444c997a62e0225bc80f1239117e074845e880310045f1447197d611c609d8471896e11c2263c9ed17ed13164d7836489872fa4261c2f1066913065018bf2897f2f2425fca09169512f629a84bd83ce063a25cc6ab10a512de08d83a089671cec5fb43bf8932093a187c893061f11ec187c30f077d12be58e84af977e2d420d9c1b317cd12b601f8100864b05d40d8430f864a0c3e0bb830f91260c3e5df830f87520c3e23d830f97d60c3e475830f861e2fa2245c6b9091700fc5f0448793e2121e4fa848793e6121e0e18bf288f705dc23dc32507390f4628783d0875b00fc1d6c04b0759100633e8374875b122c5f941e783ce0eb2082c04b0209025e5fa8097812e1006051847a879f2fdc1e7cbcf05770aec5fb43a597ee0e961b283a5893211d2030c2cf00c30184176437f83a22e12166cbeb059b2d74166c8d1043d09ae02e826b84d60b36166837f80760402166c26b05490b1602582c597e60b1602682c5807e0b1616282cc854b042c152c05305490286050820a84d700fc5f24257874a095e1bf82578ace121a0bec26b02fb095c1b8417782ee05f65f1817d8e7a05f60be8bec801b0f3c00641878d4e100209fc6bf030d030609f8bfc80870304021442d885a2f8a1ebc3d717c906960cf81a487b723641ed42e585ca2f92255c71917c50bee17d8be68947128c5f143e781560f9a0fec60303f912a60258be4879b27e41e643df90b60f7a1afc35f17d90f161e28be2894f0b7c16744a5847a1296157859083eb288c0fa44a38d72128e33b8374890706845f04469979607da233cbe5033d10e624a8438889f067c5f244398a5e10e62e38b8088472fb4211c8cb073910861688421952e12520a6c14d02c90aae5f682ab8e82)) (q (ReplayFast.packedGroup 6 0xab41be40fb857e03ee07d83888273280c287413197ca04c6025813185a204c653e8131951204c62338131826204e6004813989ba04e60b28139827207065f581c1904a0e3a09cc21d027308fc09cc13903830b9c0e0c8a9071d038600e80e181c207063068bec81c303845fb418982c205b658d8b5481c303840b6cbf302db00740b6c02102db224c0b6ca9702db280c0b6c14d02db05b40c4c7130a1d05b65f9816d936a05b603d816d82a205b60b6818997c209ea0b8cbe5034105b65fa816d97e605b6491816d86c205b6316829682d72f940d0414d82ee05360ba839c81c32fdc070cbf301c30074070c02101c30534070ca0301c303840b5c02102d723f40b5c50f17e503862fe80e181c22ff20a6c609003903864da80e1952e038650180e1962e03865cf8b54803b0074070c17501c32fb4070c89301c104c65f28131847a04c60d1828681c30074070c17501c32fb4070c17701c30084070cbe501c30c94070c13101c32e04070cb0901c32c34070c20101c30914070c0e1029b067c0a6c319029904c65f28131803a04c60ba813182ee04c65f6813197ee04c60108131849a04c61ce813188ce04c61228131871e04c62648131826205ae5f5816b914e2e1a098cacd02632fd4098c07d02632af4098cac9026310c4098c19f02630914098c1a302631214098c38f026305ec098c1650263207c098cbe902630a1c098c56107bd04be24f8484803b2fdc00ec12f003b008400ecbe5003b2e0400ecacd003b2fd400ec01d0263224c098c88102632fb4098cbe9026310ac19a401d8a02007603d801d84ea00765f9801d8096007611d801d80fa0076144801d80a60076139801d878a007600e8134825f0084097c501025f2f94097c07b025f0664097cbf3025f04bc098c60302632ff4098cbf7026326d4098c13102d72f840b5cb8702d71aac0b5c6c102d72d6c21a412f825e05ae4498bec829b138c5c3412f97ca04be010812f825e05365f4814d970205360a6816b82d605b63008bfc829b2b340a6cbf5029b01f40a6c501029b01ec0a6c14d047505ae2138bea829b09cc0a6c443029b10f40a6c15b029b148c214412f825e053622a814d83a22e1a097c60f025d052e4da814b878a052e0ad814b97ea052e566833082632f940d0412f804204be300812f97fa04be46c812f831a04be5888b8080ef2ff403bc1d303a901a61f980698186104201ac0ef07dd00ce097803382620dea010c50100432f94010c07b004301dc010c177004305d4010c173004305bc010cbed00431464010c14b004317f4010cbfd0043049c010c30f0043224c010cbe900430e74010c3a900432fac010c03300432fcc010c4b50043012c010c24500430334010c23d0043008401ac229006b039401ac51707c500860e38021804200d65f98035896a00d65f5803598de00d60828035806a01a614e806997fe01a608e806984fa01a62d680698b3601a62ce8069850e01a60df83548067052c019c077006705d4019c5fd00672fb4019c6090067224c019cc6f00672fdc019cbe500671304019c17500671464019cbf7006705dc019ca030067078c019cbfd00670324019cbed0067224c019c3a900672fac019c39d0067049c019cbe900670c3c019c16f006705cc019cbe500670914019c0cd006711bc019c51700670794019c18f006712f4019c1890067269c019c02b00670704019cbf5006700cc034414b80ee052e5fb814b82ea052e5f6814b97ca052e0a6814b9126052e260814b848a052e28d814b829605ae5fe816b82ea05ae28c816b82ee05ae5f6816b97ee05ae264816b970e05ae077816b8a4a05ae1f7816b83ce138a0a5c17502972fb40a5c8930295053603b814d82ea05365f6814d8c0205365fe814d9126052e0ba814b8a32052e5f2814b848a052e5fb814b8a36052e0a5814d81c205364f684fc829705d40a5c17702972fb40a5c5250795049e5f6812791b2049e43e839c806700cc093c3f501010496101812581c6085a06acbf701ab074c22940cd97ca033601b80cd839608f203bc07717ed0326389852c80ef2f9403bc07b00ef035403bc60900ef071403bc60d00ef2fb403bc89300ef17f403bcbfd00ef146403bcc6f00ef140403bc0c900ef033403bc5c300ef130403bc13f00ef08ac03bc27300ef055c03bcb5100ef04dc03bc077024b2fac092cb5d024b2344092cb8d024b118c092c125024f2fcc093c529024f049c0a5c2cd02970e6c0a5c825029904964498125848a049628d812597d604965ae8125971a0496468812597ca0496092814b8d82052e5f081a0824b2fac092cb5d024b149c092c1d3024b073c092c707024b05c4092c825024b052c1db40778a0201de122807797ca01de03d8077838a01de5fe8077827e01de1918077824a01de08880778a5201de5f9807780ee05ae0b5816d8d8205b618282a480ef2ff403bc89300ef146c03bc45700ef002c03bc52700ef074c03bc3c700ef2d6c03bc17100ef0e1c03bc73100ef1d0c03bcb8d00ef052c03bc1e700ef269c03bc95300ef255c03bc3b700ef14d403bcbf500ef145403bc07702db0ac40b6cbe102db0dcc0b6c8dd065d035606480d597ca035603d80d59792035606a816d85a205b6258816d838a05b65a5816d912605b65f6816d88560cd206ac0c901ab03540b6c89302db) (q (ReplayFast.packedGroup 6 0xd9e249836783420d9e21c836797c20d9e1b382e48233015c08cc89302332b3408ccb0902332fd408cc213023310f408cc3c502330464105439f80ae0e7e142839f86e60e7e2e4839f82920e7e449839f904a0e7e1c7839f863e0e7e5f081a0873708ec139439780ae0e5e449839786e60e5e0b0839380ae0e4e1dc839397e60e4e025810086d3015c1b4c89306d32b341b4c23b06d10dce5e48bf682c30cac0b0c28502c305841b9c39306db17245c04161850a05861c9816181de058614281618b9205860a4816186da2e1a0a1cb25028720840b040d19582034602b80d197ca03460b880d197c2034649180d18286034618f80d186de03461c780d18642034624e80d082872a0c0a140d197c2034656080d184fa034618f80d181a20dca1c9c0570727224c1c9c46f07272fdc1c9ca03072709d41c9c493072704dc1c9c4390727079c1c9c1af07270e1c1c9c273072703c41c9c00b07270cc41c9c07d072701d41c9cbf507272f841becac106fb0c7c1bec92306fb0e041a2437b80ae0dee083837b86aa0dee5f4837b96460dee13e837b903e0dee0b8837b871a0dee28e838e86db015c1b6c89306db11bc1b6cbf706db280c1b6cbe506db124c1b6c13706db06841b6c24f06db2f841b6c38706cf0c7c1b0c05b06dd0a1602b828486bb2fdc1aeca0906bb124c23b41c397ee070e0e281c3896a070e23b81c286832ed41b3433b8a420e4a175c48705d50cbe1498bfc864f2d945c1431194160bf202bc43317c9015602a805780ae06d2187c80f08f903165f580c597d203161aa80c5818a08f2036c28700d9058e0b18536860b2b0c182c40d060b0edc188409797ea025e04b830589be08fa181c175066d024e04980f6851f0e9c0c64247840a091e5f982478836091e123828f89b20cea040c081051d08461088bf285fb079c1b242ed85ee0cda112c07f044b089403b42e583ce133a0b1c3f502c72ffc0b1c50b02c5013e0278106804300845f4414b82962f8a15dc2bb074902de46c80b6842f085c5f54257912613020f1c25717f904fe65581e2819303245fb413982722fda021cbb9027d003e0078042838f2f5c0e3421d843a2f8a099c6a9026501c60b980708437086c5f541cb849a072a0b3cac902cd0b36154847a82a305445f142c18d820f3215ec9f909f9058e2818162838f2fdc0e3ca09038d06a65f481a9850e06a622e8162832b203c23f410385fa2f82079c0d3085d03162ce8326816f06a405bc195016f040c05bcbe9016f0aa405bc0f3016f0b3c05bc0c5016d0a5e4fb841c852b05a45a8424d8c0e09365d98bfc81172fb4045c74101172244126407180e2022a103cbed040f21f41034131801604c2146c73b051b19d4392428997ce0a263b180b8838f071c5fb427d958209f656a8164839707440e5c5af171100e601c81ca8437047410dc21b05d9030659c80c084f7058413dc1690581096e5fb825b8452096e20d825b87f20e1a0c4c1690311085e0eb8217842e058a10ec16f09cd085e2cf82ce83c705a40eacb65170d016e360805b8d56102202cc05900b7016c1f841cf84b62fa20e5c415085107265ae8b8c838f26bc23c401d97ca007600e8432816f0f6c05bc099050d029e0b080a7814e02de05b83a083832fd40e0cadd086d00c60f4840680432fac010c30d004309f4010c4d30043048c212401d804200765ec801d80420076018801d803a07060bb81c182ea070658880fb97da03ee44981aa803b2f9400ec01d01f72f840d0401d803a03ee01880fb804203ee03d80fb8d7203ee0a880fb959a2fd2070cbed01c3224c0c64031803a00c601880e18c1a2fb2018cbf700630384018c01d00630084018c07b006300c407dc0fb038307040e3c9af038f2fd40e3c447038f01f40e3c4fb038f05440e3c29507f9070600e81c181c2070601881c181f607060b881c197c2070635c81c18d56070636081c180f607060a881c18a0207065f281c18332070644981c1838a070609881c18016070615e81c182c207061c381c181e22d42098c15b026309cc098c43f0a5103ee449814c80630384018c01d00630084018cbe5006301ec018c0fb006326bc018cbf50063111c018c07d006300c4098c27302631ae4098cbe1034100c64d7803197ea00c6223803183ce00c6449803197ca00c6025803182ee00c60ba803182e600c60b780318a0a00c6126803197c200c60e480318d7200c627d8031812e00c61ae803186da00c600b803197ca00c60c98031868200c60d1803182c600c6154803181ee00c61eb8031847a00c65f48031802200c6047803191b200c6181803180620df207dc0e101f7007407dc0fb02631404098cbe50263012c098c07b0263014c098c10102630714098c417026304c40e0c8d9038323440e0cbe903830e7c5f541318bfa2ff207dc01d01f703ec098cbe902632364098c5fd17f903ee0bb80fb912603ee01080fb82ea03ee12680fb97ca03ee07080fb809603ee0b880fb97c203ee35580fb826203ee0c780fb91a203ee0b480fb97d603ee07d81c180fa070621883d682632f94098c02102630074098c0e10263224c098c177026305d4098c24d026305c4098cbe102631aac098cc8302630aa4098c04b02632ff4098cc77026304c40e0c18f038305a40e0c0fb038307240e0c3d7038302740e0c28d0383) (ReplayFast.packedGroup 6 0x6645f2405b80ae016e449805b97a2016e5ab805b97e6016e08a805b80b6050e0b8814397c2050e02b81439126050e5e88143828605261b7824480b72b3402dcbf500b5040e2048b8680b701f402dc05700b7224c02dc24500b70dbc02dcbd100b72d5c02dc10300b7126c02dc44700b70e1c02dc1af00b72e1c02dc15b00b7016c0a4c26b17c1050e02b814397ee050e4da8143971a050e02d8386822b067c5f2410384e6040e38983ce81e3008419540d185be2faa010c0570043224c010c02101a301ec068c0ab01a30dbc122402180420caa034cb8100d305245c6404d914e2faa010c021009b2f94026c057009b224c1dc403b97960582010c021007708a401dc03b009b2f94026c04b020100f608a82be8043008401ecbcb007b00f4026cbe5009b0584026c057009b224c026c201009b0b44026cbcb009b04dc026cb51009b119c026c021009b00ec026cb81009b2e34026c447009b172c026c43f009b01a4026cbe9009b0a4c026cb25009b2ff4026c04d01a314bc068c23501a3079c068c2e501a32f84068c0fd01a30d14068c2bf01a3053c18f404d9796013602b804d912601365a8804d964a01365fa804d97ee01365c6804d935e01361c3804d81fa0136122804d83420132010c02117c9015602a810880430084068c19f01a300ec068cbf701a303bc068c36901a312d4068c41f01a31254068cbf501a30714068cac101a3079c068c1a101a32f84068cbcb01a3015c068c89301a32d44068c13701a30b94068c1af01a30c7c068c0f101a3055c068c34501a300142944021833e00860688021807600865e5802180ae008644980218206008625a8021892a00860a18021845200865a88021826e00820a1c03b0287012c08041039796040e02b81039126040e5668103957a040e5fa8103887a040e081814380d2050e5f48143903e050e1c9814384520672068cbe501a3015c068cbcb01a3224c068c0ef01a300ec068c04b01a32fdc068c27501a308b4080403b97e600ee0a1803b807603465fb80d180ae03465e580d19126034623780d1807a034650180d197ca03460b080d1970203465c680d183c203461c380d18342034607880d181fa0346122804d868a2f8201dcbe50077050c01dc05700772f2c01dc89300772fcc01dc46f0077068401dcbe10077013401dc31d0077080401dc1370077108401dc02100772fdc01dc1e700770c7401dc05700770bf401dc73b00770e1c01dc273007703c401dc00b007701f401dc37d17e900860f38021834200865f080219796008602b80219126008601d802197ee00861c3802183b200865fa802195820086160802184fa008618f802186de00861c780218632008602d8021904a008640f802183a600865c3802197d600865fe80218b72008616f8020809b2fdc026c1eb009b03bc026c143009b015c026cbcb009b224c026cbf3009b11bc026ca03009b095c026c24f009b0a54026cbf5009b0404026c04d01a10a565e5829580fa0a160d7827283d72fdc0f5c0ef03d706840f5cbe103d7050c0f5c05703d72f2c0f5c89303d72fcc0f5c46f03d7280c0f5c25703d7093c0f5c13703d70e1c0f5c0f103d707640f5cbf503d72b040f5c31f03d70dbc0f5c34503d7016c0f5c00503d72e1c0f5c44506f5076602b81d9888e076612281d986c22e1a0b0cb8102c32e340b0c4eb029307642e64143833e2f9201ec32b007b00f45f2411980b62f82081c245071d00f602b803d850a00f61b9803d823200f61b6803d97ee00f6449803d82c200f65f9803d970200f65c6803d8b8e00f6081803d97d600f601e814384ae050e0d08143883e050e21c814386ba050e1cd814397c2050e5fa814383ce050e0058143857e050e160814386b2050e08a814385ae050e099814397d2050e03481438292050e1918143941606ba099c8210267050c14a403d850a00f61b9803d82c200f65f9803d80ae00f608c803d86da00f65fb803d970200f65c6803d820600f65f5803d912600f6155803d826600f60f5803d97ea00f601e82d394160b4e20982d3935e0b4e0d783dc8557015c155c0a5066d07ae02b81eb912607ae1558148826701f41cd41038b8e040e5fb810380ae040e449810386e6040e5b1810396ca040e099810382d2040e249810396a2040e08181eb83d60b4e0d082d387920b4e17282d397c20b4e5fa82d385821022099c13308b5040e5fb810380ae040e4498103833a040e4128103871a040e1c7810385a6040e6418103820606ba155cbf705570aac16ac74105ab12fc16aca0905ab2c4c1b241498096040208cc0ef02332fdc08cc0570233224c08cc28502330dcc08cc16102332fcc08cc397023300f408cca0b0233124c08cc137023304640a4c3690293052416acbeb05ab11d416ac4b305ab104c1ee414986e6052602b814991260526249814981de052623a8149883e0526259814997ea05261698149904a09f208cc0570233224c08cc28502330dcc08ccbf702330e5c08cca0b0233118c08cc13702332d4408cc201023300f408cc0ef0233058408ccbf30233172408cc14902332e1c08cc1650233074408cc39f02332fac08cc36702332b3408ccb070233046416acbf505ab0e1c16ac1af05ab029416ac4db05ab2e4416ac3c505ab014416ac2d505d10d9e02b8367970e0d9e0a483679126))))) (q (q (q (ReplayFast.packedGroup 6 0x4061b7824481f7125c1a340f397ea03ce4d7803c80b72f9402dc19f00b7016c079c01d01e70dbc122405b97ca016e01d805b80ae016e02d83b881c306640fd40ad8d820a5a054c1d50689027e03e809f88621212045c13501170e1c045c00303a501861228061833e0b6a02ac1a300ab064c10b403d807a2e32028c1d100a3165c5c4403b848a00ee02b803b912600ee407803b97a200ee192803b80ae00ee5e8803b959e00ee030803b80a200ee5fb803b8076015602a808b9126022e13a808b97e6022e407808b813e022e04580a9829202a61ab80a9971a02a65fa80a9888a02a621f80a996c602a60e380a9895202a605480ad8fee02b600580ad854a056a054c7cd015322cc054c19d01530e3c054ca0b0601022e04f808b80aa022e0458272813f00ec04fcbf7013f015c04fc893013f2b3c04fc80f013f2f4404fc4d5013f02a404fc09f0fed022e02b808b97a2022e567808b80a2022e5fb808b8076022e04580ad912602b640780ad801602b603e80ad847202b63fb80ad97ea02b61da80ad80d202b645984f281170724045c4e506ad015602b805591260f9a01dcbd10077015c01dc8930077203c01dc3250077014401dc05700772fac01dc0a500772f4401dc89300772b3c01dc80f00772e3401dc1d10077015401dc08b007702a401dc36b00770b9c01dc145007502a602b80a9912602a638b80a98cea02a61b780a986522f9201dc0570077224c01dc36b0077129c01dc2cf00770e3c01dc2810075022e045822e80ab2f4402ac05700ab018402acacf00ab2fac02ac0ad00ab2fdc02acb8d00ab074402ac35700ab014402ac0a500ab224c02ac27500ab2fcc02ac0a900ab0154070c27301c30964070c44701c32fd4070c1c701c312a40294055971a01560e8805580aa015a056c057015b224c1f3409f91562e32045c05701170074045c1cb0117129c429405180ae01460308051912601465678051901e01465e8805181f60146070805183620146028808b813e022e5fb808b84ea022e04580ad97e602b625480ad87ce02b608080ad941602b610080ad826e02b654480ad827602b65f280ad8fee02b60988356813f015c04fc715013f1c4c04fc7f7013f228c429405197a20146407805180c2014602b805181c201461548051912601460d8805181f60146567805197d6014604f805197ee014613a8051811601465f9805187ce01465c08051971a01460e880518152014605680518952014602880f384b2015608a80f280a3014402a41158282045611982e681e72e34079c1d101e709cc079c23301e708e4079c4a701e70b3c079c069015f0a041c740ad81c202b607d80ad851e02b65cb80ad845202b652080ad962e02b626681008153015c054c01d0153170c054c853015309cc054c233094d027e5f5809f80ae027e389809f813e02a616f8852813f1c5404fc36b013f0d3c5c6406180ae0186030809f8ef2027e5f0816a80c3018404fc09f0153182c095406180ae018603080a997d202a604f80a9901e02a65e880a9840e02a63008bfc80c3027c030cacf00c32f44030c061015302a4056c603015b182c05740a980c202a605480ad813e02b640780ad97a202b611080ad97fa02b62fd812a80c3027c030c60f00c3015c030cbd100c302a4030c80f00c32fac030c1ed00c3027c030c01d00c30acc030c061015b2fdc056cacf015b022c056c1ab015b06c4056c73b015b050c056c0ad01e7041c079c2cf01e7034c079c23301e709641ab40a99126015a030c0610153027c054cacf015302a4079c60301e7182c079c34117f902a603080a9813e02a605480f391a203ce3008bfc8153015c054cbd10153203c0704061815201860308be8815b16bc1bf40a980ae02a643e83e680c32fdc030c09f00c32b3c030c06101532ff4054c5fb06ad018603080a98c1e027a030c09f00c3203c030cbd100c3015c030c20700c302a4030c2a900c30184056c5c3025501865f58061986a018604f8061803a01865678061901e01860be80608153015c054c80f01532f44070406180c202a60798be880c302a4030cbe100c302b4030cbeb00c309b4030c2b500c3018408ac36b022b08cc0aa409f80ae027e449809f901e027e5e8809f864a027e5f2809f813e045602b8115822a052e18d814b87ce052e5f0814b8332052e5f9814b97ee052e0e0814b80fa052e0a4814b84e6052e0ae814b86420a320a4c447025504565e8811597ee045627c81158e82045625b811585520cda04fcbe5013f027c08ac41b022b08a408ac3e7022b2fdc08acbf3022b04540a4cbf3029305240a5cbe1029707040a5c1510255027e04f814b97a2052e5fb814b89f2052e3a0814b832a052e187814b97fa052e0fe8be8829301d40a4c0a90293056c0a4c2730293017428f409f97d6027e567809f8832027e20d809f8452027e20a809f8a46027e5fb809f813e2fca0a1cacf0287106c0a1cbf302870c740a1c419028710540a1c52302872fdc04fc115013f052c04fc9b5013f027c0a1c0a902870cc40a1c42d028707045f0411597a204565fb8115936a06ba02dc05700b7224c02dc05b022b01ec08ac0ab022b0dbc122405b81e2016e02d811583322f9202dc0f100b7045402dc05b02872fcc0a1ca0317ed045654b811597e604560cc8be480b703c402dc05b022b) (ReplayFast.packedGroup 6 0x24618b811680e72fa4039cbf700e72f4c039c05700e70054039c14d00e70044039cbe500e712c4039c07301232fac048c4a101230d6c048c0c5012308fc048c0c301230914048c1fb0123067c048c1cd0123056c048c38f01230b2c1f0407397ca01ce0088073896201ce0b5807397c201ce29b8073802a01ce5fb807397a601ce02b807380e602465ae8091848a024604880b7818602de0cf80b78a1a02de1b780b7863202de15880b78d82074a048cbe5012312c4048c489018501ce5f28073802201ce258807397fa01ce24480c2802b2fdc00ac05b002b004400acbe5002b12c400ac537002b0054039c8d900e72ff4039c48900e713fc242405f84622f9200ac011002b2f9400ac4b1002b14bc00ac537002b00bc00ac1e7002b0aa400acbf7002b2f4c00ac057002b2fa400ac16b002b2f8400ac0d3002b091400ac01500bf2fac02fc05f00e701cc048c56301231574048cbfd0123237c048c5170123024405bc177016f0c9405bc16f016f05cc05bc125016f0a8405bc2af016f047405bc0b701ab2fcc06ac0d501cb19d4072c6b901cb06bc072c0ed01cb0adc072c29901cb092413c40b787ce02de5f280b7820a02de05b81b281ab015c06ac0ad01ab070406ac0d501cb000c072c13502a502461f3809197ee02465e98091802202460408091812602460838091821a024623b8091809613d2039cbeb00e7015c039c01100e70914039cbe900e72f94039c4b100e714bc039c53700e700bc039cbf700e72f4c039c59100e70144039c09300e7031c039c08100e705cc039c0e300e7080c039c07301230a84048c29d012307fc048c09901230474171408180ae02061f3808197ee020613980818e76020633a80818d7202060ae872480bf015c02fcbe900bf2fdc02fcbd300bf282c02fc41b00bf105402fc52300bf06bc02fcbf300bf02b402fc1c100bf017c040c55d01032ff4040c08b02a5017e5fb805f97a6017e505805f835e017e02b805f848a017e1f3805f8552017e02c805f8122017e28b805f81ca0a0a00ac057002b004400ac0d3002b091400ac3e7002b2f9400ac4b1002b14dc00acbe9002b05ac00acbe1002b033400ac52f002b079c00ac2a9002b2fdc00acbd3002b125c00ac8d1002b2ff400ac4ff002b016400ac591002b014400ac073002b038c00ac093002b031c00ac1c5002b006c00ac1af002901665fe805989fe0166288805980ae0166122805987ce01665f28059896201665f48059819a01665fb805997a6016650580598836016620c8059882a01660d7805997e6016603780598382016602c805f887a017e038805f82ee017e0b7805f81f2017e02f808180aa020604080f681a72fa4069c2a901a70044069cbe501a712c4069c05701a70314069c0c301a70914069c19f01a707340bc40c58a6e031604380c3847e030e0ff8484815f2fd4057c00b015f06ec057c9330755027e03e809f97ea027e13e809f82ca027e161809f829e2e3200dc52f003714dc00dc01b07a1024e06980938186024e2308093826a103a048c2730123015c048c41901231054048c06f01230964048c43d081d01be5f4806f86aa01be0af806f851601be0e7838e80b703bc02dc4eb09910156505805588360842028c28b00a302bc141404597e601160228051867a0ef2026c52f009b14c4026c06f012500ee5b083b4805b1574016c30d0505004602b801191260046008802d97ca067a008cbd10023015c008c05b002305dc008cbf7002300ec008c011005b09d4016cbf3005b2f94016c02d009b0c94026cc35009b0534026c04b009b0144026c245009b0684026c319009b0e3c026cbe1009b1b04026c055009b2fa4026c3d7009b0244026ca0b009b05a4026c105009b030c026c0d3009b013404fcacd013f2fd404fc07d013f04d404b404d81e601365c6804d80fa0136218804c81231424115405597a2015642c8055830a01565848055962601562718b8c80a30dbc122402d80ae00b65f283b880230044016c01d005b0dbc122401197a2004602b801180b60046166801182ee00465fb8011807600465f2801182ea004661a8011829a00460b7801182e6004608080118a0200460b8801197c2004664180118d8200463558011871e00460d180118326004607d801197d6004616f801180a200465058011940600465f98011897600460258011820a004611e8011802200b6047802d855e00b602a802d97d200b60938bfc80232fcc008c04b002312ec008ca0b0023086c008c1930023068c008c591002327b4008c011005b0af4016c8d9005b14fc062401197fa004610b801180ca0046048801181120046008802d870a00b601683c080a3015c028c2df00a305c4028cbe100a31314028cbf500a301f4028c43100a3027c028c12f00a306a4028c17b00a3049c028c81f00a32ff4028c55900a3014408acbf3022b106c08ac04b022b08f408ac091041901465fe8051936a01460b3805183ba01460b2805183ea014655e805180a206d207dc19301f7068c07dcbd101f7015c07dc05b01f705dc07dc17501f7053407dc2cd01f72fdc07dc42301f70a7c07dc49701f720a407dc18b01f703ec08acbe9022b2ff408ac1a9022b07c408ac1f3022b039408ac0c3022b07e408ac4a5022b07d408ac383022b05a408ac13f022b001408ac53f0849)) (q (ReplayFast.packedGroup 6 0x2fdc000c00d000301f4000c07500032f84000c01100032f94000c4b1000314bc000c0af0003019c000c537000300bc000c0190003079c000cbd300032fa4000c00300030534000c001002b005400fc01f005b2fac016c4a1005b0e74016c741005b0914016c02b005b041c016c2ef005b142c016401f97fa007e0a6801f80ea007e5f0801f80ce007e5f2801f8962007e02b801f96ba007e122801f8056007e00f8039858e00e6286803984a200e6016803984ce00e62808106803f015c00fc427003f079400fc591003f06b400fcb19003f209404f401597ca0056008801589620056244801589961212000cbf700032f4c000c00300030534000cbe900030034000c07d00032fd4000c07500032f84000c06700030044000cbe5000312c4000c52f00030064000c1e70003002c000ca0b0003106c000c41900031054000c25b00032fcc000c92300030e04000c001002b2ff400aca27002b091400ac345033d000606680018a6e00062978001805e000628880018002005618b8bfe80072f94001c011000712c4001cbe900070334001cbf700070034001c07500072f84001c52f000714dc001c02f00070064001c1e700072f4c001c003002b005400fcbfd003f007c01cc177007303b401cc2a30073091401cc19f0689007e5f4801f801a007e03e801f97ea007e033801f8016007e01c801e808f2fcc023c3b901c1007e006801f80ce007e5f2801f8962007e02b801e80732f9401cc0570073021c01cc245007300ac01cc02d0073043401cc10700731404162402d97ca00b6177802d8a061212015c07b005702ac1b7401f91a2007e5f5801f8552007e5f4801f8b22007e122801f80a2007e28b801f818e0a6a00acbe5002b12c400ac489002b132c2424003801a000e5f280038552000e181800397ee000e03e800397ea000e03a800397c2000e03380038022000e25880038a5e000e00c800383ce000e29b800397a6000e02b80039416000e20d80038832000e20a800384b6000e02a8003835e000e5f9800382ee000e47e8003815a000e000800397fa000e27b800383a6000e51980039732000e5f58003800600565c380158a4600560af8015887e005604d80158646005607a826e800314dc000c52f000300bc000cbe50003132c000c511000309bc000cbff00031164000c037000303a4000c01b0003000400ac113021d00365fb800d80b600365fb800d97a6003602b800d802a00360a6800d802200365f2800d89620036297800d83ce0036016800d807200361f3800d848a0036023800d97fa0036006801f834e007e5f0801f8102007e00f802b848e00ae223802b815a00ae5c3802b96b600ae21a802b904212e200fcbf7003f2f4c00fc011003f070400fcbf3003f106c0e1400d808e00365fe800d80b2003602b800d802200365f2800d8962003600a800d805a003601c800d848a00361f3800d8a5e00360f3800d8a6e00365fb800d97a600360a6800d871e00361b7800d86320036411800d8a020036070800d97e60036006801f8102007e360801f8382007e223801f886a007e06d84fc801b015c006c501001b2fac006cbe5001b12c4006cbe1001b13b4006c03f001b0c6c006c089001b00ac006c10b001b014c006c0c9001b148c006c197001b0964006c273001b07fc006c099001b07dc006c2e3001b2fd4006c01f001b003409a404780b2011e5f580478022011e5f280478962011e00a8047805a011e01c804787ce011e29780478a6e011e5fb804797a6011e0a6804780be011e02e80478a22011e017804797ca011e19d804785da011e01b8047808e01ce1ad807382b601ce10e84f080bb2fdc02ecbd300bb015c02ec14d00bb2f8402ec08100bb2f9402ec1b300bb038402ecbf300bb070402ec44700bb132402ec0b100bb1fb40c6405980ae0166008805997ca01662588059802a016601680598072016612280598a5e01660f3805997ee01665e98059829a016640e805990a60166280805981c201665f9805980ba016602c8bfc80bb004402ecbe500bb12c402ec02d00bb091402ec0bd00bb14dc02ec48900bb13fc19c4039802200e629b803997ca00e65fb803997a600e602b803982d600e65f08039818600e61228039833e00e624480398a1a00e61b78039863200e63608076805b0044016cbe5005b12c4016c52f005b079c016cbf7005b2f4c016c057005b0054016c14d005b2fa4016c073005b0f9c016c039005b2fac016c4a1005b0e74016c35b005b1d04016c273005b0384016c093005b2fcc016c10b005b041c016c03f005b282c016c415005b2f84016c0ad005b0704016c08b005b04d4016cbfd005b09a40164039802200e6039803997ca00e625880398a5e00e60f3803997ee00e65e98039802a00e601c805d96ba01761da805d97ea0176123805997ee01665e9805996ba01661da805997ea016602c805d87ce01760a6805d94060a1202cc447084d00e602b803980e600e61f3803997ca00e60088039896200e65f48039819a00e629b80398a5e00e6017803983ce00e65fb803997a600e600a8039829a00e65fe803980be00e628880398aba00e65f0803983fa00e61ce803986b600e63a0803984e600e60ad803981c200e6049803980ba00e65f98039821600e60838039807201660e08059808e016602c8091826a) (ReplayFast.packedGroup 6 0x141c19c40138002004e008801380ae004e5fb801397ca004e12b8013802a004e0d3801397c2004e0078013840a004e0098017848a005e0158017801a005e5e98017838a005e17580178456005e09b80178526005e5fe801789fe005e1848017806e005e025801797e6005e0568017951e005e00b80198032006e077801b89d22e0200ccbf700332f4c00cc0110033093c00cc1af00330f1400cc11d0033044400d401797d6005e4658017903a005e09d801788e2005e0538852802b2f9400ac00d002b015c00ac001002b091400ac38f002b207c00ac36f002b004c00ac00f002b2fdc00acbd3002b004400ac257002b005400bc447002f13a400bc41f002f14bc00bcbf3002f079c00bc46f002f280c00bc305002f063c00bc1db002f133c00bc1191719005640f801597a6005600a801797e6005e1e48017892a2e0200acbd3002b280c00ac3051701004e1228013801e004e006801380ae004e000801397ee004e5e980138022004e0788013829a004e009801590b200561c78015833e2f92009c185002711bc232400f801a003e02b800f8002003e5fb800f97a6003e5fa800f802a003e1da800f83ee003e00c800f801e004e00e80138bfa004e429801397fa004e4108016801f2fdc007c05b001f0054007cbf7001f2fd4007cadd001f2f94007c3ad001f0004007c011001f015c007c257001f0064007cbd3001f0ed4007c00d001f14dc007c52f001f079c007c00f002705dc009c1750027049c009c38900270ebc009cbfd002703f4009c16900270cec18c400f8022003e000800f80ae003e5fb800f97ca003e12b800f8a5e003e29b800f802a003e5fa800f95ba003e1d6800f87ce003e006800f801e004e0e2801386760cba007c057001f0004007c00d001f2fdc007cbd3001f2fd4007c015001f0064007cbe5001f0044007c3b5001f2b74007c3ad001f095c007c537001f14bc007c021001f2fac007c01f001f00bc007c1e7001f0744007c3e7001f0dbc007c319001f0e3c007c501001f207c007c02d001f0f0c007cbf3001f0f4c007c00f00270aa4009c39d00271cc4009c01300532ff400bc293002f2d6c0b4401383ce004e244801389fe004e2f480138bd6004e009801782d2005e01e801797c2065a009c1e700270744009c22b00272d44009c13700270b94009cb2500270594009c0fd002700cc009c1910027035c009cb7900270a4451a400f97e6003e02b800f9046003e5f5800f89a6003e253800f84fe003e00b800f8052003e088800f8246003e5ff800f8416003e084800f801e004e0098039819e00e603480398092083a016cbf5005b0ed4016c03b005b09c4016c0e70265008605e802196ba008619d8bfc803f029419b401980ae00663be801597ca005600a8019803a000a00ac001002b004400ac057002b2fdc00acbe5002b095c00ac05b002b003400acbd3002b03c400ac177002b05d400ac127002b2ff400ac4cb002b1224242400d97ca0036000800d8022003602b800d97ee003612b800d803200365e9800d80b600360b5800d97c2003600f800d8efa003611b800d801a005600a802182ee0086010802d803a00b6224802d8a5e00b65f9802d83ce00b6501818e80432f94001401580ae0056000801587ce00565f4801597ca00565fb801597a600560e28015810200565a88015887a0056049801588860056223801583ca00562648015970e00563f68015816200560e8801583da0056147801586c600561f88015809e01ba006c057001b0004006cbf7001b007c006c16b001b2f84006cbd3001b2fd4006c015001b0ed4006c2c1001b0034010cbfd00432d6c010c6ab04f5007e00c801f80ae007e008801f97ee007e000801f80b6007e5f4801f97ca007e12b801f819a007e00f802180fa0086035802180e200860fd8021800600860d180218326008611d8021803a008610e8162803f2f9400fc001003f004400fc057003f2fdc00fc257003f05ac00fcbe1003f016c00fcbd3003f2fd400fc2c1003f003400fc015003f007400fc6ab003f2ff400fc0f1003f14bc00fc27b003f05dc00fc1e701d900665f5801980ae0066000801997ee00665e9801982d600665f08019848a006601580198032007e5fe801f91a2007e5ae801f829a007e1fd801f803e00865fa802188e600861b780218152008635c8150803f000400fcbf7003f2f4c00fc00d003f0ed400fc01d0041006602b8019800200660158019802200665fb801997ca006612b801982d600665f0801980b600665e9801987de00660f38019802a00661e4801997e600662378019940600660568019835e006600c801f8d56007e0c7801f82ee007e0a8801f8206133a00cc36f033d005600080158022005602b801597ee00565f2801584ae00560b5801597c2005602d801597a600565fa8015801a005600e80158a6e0056265801584de0056025801597e600560e08015804200560bb8404801b2f9400140018002003600e800d97ca000e1228003833e0dba000cbf70003016c000c01100032f94000c4b1000314dc000c00d00032fdc000cbd30003015c000c0010007000c00ac14d002b011c00ac075002b2f8400acbe5002b015c00ac0ad002b091400ac19f002b068c00ac193002b0c6411240038022000e5f2800391b2000e5fe80038912000e26584848003))) (q (q (ReplayFast.packedGroup 6 0x7600e802f910200be5f4802f97ca00be017805183de014617f805186a201460ac805183420146205805197d601465fe805184ba01465f080518dfe01460c38051817e014626880b8808f224c023cbed008f000c18a40439052034201dc41b007500f6306803d849a00f6000803d80721152017c02f007b00045f6403b83062fca01cc1d1170d00ce0368be4805f015c017c003005f0004017c175065500765f1801d82ea00765f1801d80ae0076001801d80020caa001c6050007000c00ecbc7003b18345c04003805e000e5f58003803a000e5f180038066000e5f28003800600e65f28039959e00e6566803997ea00e60528039978e00e64498039910200e619a803997d200e60bb8039862600e61fb8039886200e601c8bf280670074019cbe300671ae4019cbe1006706845f2402f97fa00be5f2802f978e00be00e802f97c600be5ae802f860e00be5fa802f880600be5c6802f8c1600be2e1802f959e00be0d0802f97c200be01780338d7200ce019803b912600ee440803b866a00ee5f4803b82ee00ee1fb803b862600ee5f9803b812e00e602583d680670ecc019c267006900be5e3802f971a00be564802f957a00be00e802f97c600be0ac802f814a00be019802f84ba00be065802f817e00be17a802f8d7e00be05c844e803b2f1c00ec057003b0074017c02f00732ff401cc0390077056401dc0a500772fac01dcb5d00772e3401dc47300772af401dcac90077097401dc245017100be000802e8073000401cc175066900d655e8034806f282c5fb403595920592018cbf70063280c15d402797da009e17f837880370bec00ac6b917cd004e01b80138062004e5fb80138002004e200801397ea004e5ed8013802a004e009801b81de006e2748b80802b000400ac01b002b2ff400ac031002b2fdc00ac5fd002b098c00ac7e90691004e009801597ce005601b8015806200560008015880200565fa8015803600565fe8015807200564078015804e00565f28014804f0f64013c1e70079004e5fb80138036004e5fe801397b6004e01c8013901e004e4498013806a004e2fe80138076004e01380128077203c01dc037007700c401dc001007700d401dc01b00772ff401dc5fd0077100401dcbf5007713ec01dcbe500771224242401b8002006e5fb801b8062006e131801b80ae006e01a801b806e006e01c801b901e006e3f4801b9126006e5fb801b97b6006e00d803b870600ee5c6803b808e11aa01ac031006b2fdc01ac001006b098c01ac7e9099100c601d803197ee00c65ed8031807200c601b8031901e00c60218031804e00c6018803597fa00d62fe8035808a0d92018c03500632fdc018cbdb006300e4018c0430063009c018c1a700632f84018c03b006300dc018c80f00630144018c04700630114018cb5100630074018cb1b006300c45f14051807200f2021c89300ad00ee5fb803b97b600ee3f68b80806b2fdc01acbdb006b00e401ac80f006b2f9c01ac893006b00ec01ac01b006b010c01ac357006b009c01ac1e7006b00d45fe403b97ce00ee449803b97ee00ee5ed803b807200ee000803b808600ee013803b97fa00ee5f1803b97ca00ee245803b97ee00ee5ed803b807200ee01b803b807601460f38364807717f401d404583ce01160228be4809f07a410c40478c12011e5f280478962011e0f38045877e01160de804c80870004021c04317c500f65fb803d97a6006a01dc80f009900e601c803b9126015a01ccbf7007300dc01cc0390077011c01dc4670077011401dcbf5007700f401dcbe900772f9401dc4b50077012c01dc2290077013c01dca03007727b401dc2610077000401dcbe7007708a401dcbe30077100401dc03b00a301ec028c21900a32f84028c10500a30014028c34306a9013e01b804f83ce013e5fb804f97b6013e0008048807b203c01ec047007b011401ecbf5007b2f9401ec4b5007b012c01ec03d009f013c028c04d00a31834028c3e517ed013e01e804f921e013e022804f97ea013e01b804f83ce013e000804997c6012633e83a2807b2fdc01ec037007b119c01ecbe7007b00f4024cbfd00932f94024c0470093012c024c80f009312d4024c23d00930114024cbf500932f6c024c39d0093108c024c2a900932fac024c20900930004024c03b009311a4024cbe1009317f4024c013009306e40cb4045808e0116233804597ca011625a80458452011601b8045800201165fb804594060116022804980762f82023cbf3008f280c5fb403b97c600ee5f3803b8d7200ea01ecbbf024d00ee5f1803b8cea12aa01cca0917ed00de5fb80378e7600de0008be280672fdc019cbfd0067289c075402f97da00be629802f82ea0cd2016cbf7005b2f8c016c9a7005b19f4185402997ce00a65f180298d7200a613b8028805709141b84029848a112a010cbe5032d007e5b5821e8037000400dc1af17c500665f28019912600665f3819e802f19dc241401589120ce2009c4ff0027135c29b401197c6004617a8376801f04b4007c11f001f048412e400d926e0d4a000c0570003224c000c001001b0074006c00d001f067c5f2400d86de0912000c00f00030034000c05700030004008cbf700232f4c008c01100270054009cbe50027095c009c2050027004c00bc177002f05d400bc127002f2ff400bc4ff002f) (ReplayFast.packedGroup 6 0x96005802597e6009603d802597c2009601b8025888200961a58025837e00960208025804a0152030cbc917ed015e008805797da015e44980578026015e0438bf680a7014c02bcbed00af004c02bc01100af224c02bc08717ed014e5f5805380a6015e178805780ba015e306837880ab2fd402acbf300ab0f2402ac21500ab025404240318a0200c60188060807705dc01dc0ff0075014e05d8038809f2fdc027ca03009f26d41c3403d97ee00f65de803d81b200f606e803d83a600f600a803d800a00f606d803d83d200f6044803d80ce00f6229803d806e00f6504803d80f600f65f0803d97e600f6020848c80772fdc01dcbbd03d100ae01a805680232f9c028400f97ee003e5e4800f8056003e027800f80ba003e306800f8656003e0bb800f8022003e007803b802a00ee5f5803b85e20de2008c04f002300ac008c05300231834008c0110077017401dc32b007705dc01dc4eb00772fdc01dc00b007700ec01ecbe1007b066c01ec1b7007b00f402ac1e700ab0ab402ac38900ab288402acbfd00ab0bfc02ac2dd03c5014e015805380a60156034805597fa015617f805580ba0fa2029c04f00a70174029c1770761013e5fb804f979200e2015cbf700572fb4015c02b009f0144027cbe7009f01dc027cbe1009f2f940d0401197ee0046008804f97da013e015804f97b6013e028804f80aa013a008c05300232fdc008c0d90023036c008c091002301bc008409180ba02461788378802300445f54053849a014e306805280af005402b408f8082023e050849080a70b84029c11b00a501a606e806981b201a65fb8069935e10ea029cbf700a7014c034c17700d300ac034cbed00d301a4047cbeb011f0bc419a406995ba0c9a02dcbc917ed014e029800e8073134401cc03900b7006402dcbe700b7016c034403980721152046c129067d0046029801081030564040c2f90101022e5f6808b805606aa017c02f123901b60368be080a32f940cf401f97d6007e00a801e809f2fb4027c0130355006e00d80508093013c02840018002012200bc01700a10046000801081130004247402d800200b2043c21300a1020609e805080fb000424740778002128a03ac00108a101ce000848e80e300041ba406f85b20142033c00104ed0196000822680c70864028406180020e5202bc0010715014e33e8050807719dc02840358cea0142018c73500a100ae39d805080531aa4028401d8d72014200ac6ff00a1003e00083768007000c007c051001f0684007c19f001f00545f04003801e000e001801d97d60076028801d833e0076122801d86de00760d2801d8032130a007c001001f0144007c003001f2fac007c02b001f003c00ec177003b0dd400ec035003b00c400ec1a1003b068c00ec19f003b064c00ecbe1003b2f9c00ec043003b0074014c1a5005300a40d44031800600c65f58031806200ee178803b97d200ee0d28050806b014401ac00b006b068401ac19f006b005c01acbe1006b2f9c01acbf5006b01b42184031866600c600c80608007000c018cbe7033d000e0cf8003801e000e5fb80038056000e00e8003979e000e201800397fa000e30180038062000e5c0800380060e32018c00100630904018c8b500630e54018c051006305dc132402b80a200ae307802b896200ae015803197ea00c62778031859200c65fb8031889200c65f9803185b200c607f803197920eba015c0510057183c015c02b00630b645fb402b800200ae1ba8066801f003c015cbe7033d003e028800f8076003e27d800f8c16003e02e800f97ee003e018800f86f2003e0ac800f84be003e0bb800f8342003e5f0800f8d72003e036800f8626003e11f800f8056003e0d1800f890a003e0eb800f813a003e111800f97d6003e270800f8722003e5e7800f904a003e40e800f97d2003e17f800f801e00d601a8b8c8077000401dc05d0077097c01dc17700772fd401dc4330077128c01dcbe1034100c602e80318c1600c60318031893e00c612f803182ee00c601d803197ee00c62c88031979200c6018834c8077017401dc60b0077127c01dc0650077097c01dc1770077156401dc08f0077023401dc08700772ff401dc0570077014c01dcbf700772f0401dc24b00770aec01dc1e7007700ec037c06f17e5014e5fb80539406014e5f980538096014a037c04b070901b6000844c80c70144031c54100c72f9c031c16b00c72f84031c6b900c70194031c06300db0174036c25f00db0914036c1a500db0dc4036cbe900db010c036c28700db1584036c25300db038c029402b805601b602e806d80da01be305806f814a0de2015c00100570174015c25f005705dc015cbeb00570e54015c8b50057067c015406d97ce067a014c05100530004014c1a5005300a41f6406b80ba0de2034c05100d32f94034c6b900d32f840d04067802e014202ec05100bb2f9402ec0190475016e122836e80b302d45f940578c12015e275853680ab224c5f3405397ca014e11e8053893e1212028c00117c500f60db83fe8003000401ecbed007b05d401ec03d0655011e5f6804785ee011e2ff8378805f0004017cbe3005f1cec5fb401d970600766588b868037091400dc1a10037067c00dc01b17c1000e449800397da000e001801d9592007655e801d808e00761bc801d82ee0076449801d97da)) (q (ReplayFast.packedGroup 6 0xe440801a800300bc000cbe700030174000cbed000300c4000c60d00032f94000c00100070de4001c15900072fdc001c003000b016c002c4eb000b003c002cbfd000b0064002cbe9000b0014003c091000f008c003c00700130024005c9f900170954005c07100170d4c005cb550017079c005c2430017002c006c245001b0794006cbf5001b08fc006c01f001b068c006c08d001b010c006c399001b094c006c0a3050d002602e800997da002601880098c1a00260028009805e00265fb80098006002602d8009801e00265fe8009848a002600a8188800f0174003cbed000f00c4003c60d000f2f94003cbf7000f003c003cbfd000f000c003c05b000f00bc003cbe7000f0014003c023000f0244003c379000f0564003c3b1000f0064003c0e3000f0a9c003c23d000f0914003c1a1000f068c003c193000f12d4003c01f000f2f84003c033000f2fcc003c009000f001c006c027001b2c6c006c00d01110006017800197ce0006007800197fa00065f2800180ba00065f6800180620006306800180320006001800197ee00065de800180020046008801397e6004e25a80138efa004e00a8013802e004e0158013803a004e5aa8013963a004e5f480138122004e0098bea803b00dc00ec17f00d9005e5fb8017977a005e12a801793f210ea00acbe7002b00a400ac2f3002b208400ac827002b2fa400ac09117d500465fb8011940600464da80168003003c000cbfd00032fdc000cbbd00032f94000c05d00032fb4000c03100031834000c01900030044000cbf3000312d4000c04b00030114000c04d000300041dd401180060046007801197fa00465fb8011977a0046017801197ce004602e801197da004601880118c1a004600c8011940600460168011802a00465fa801189d2004600e80118a5e0046041801185a20046011801196aa004658e80119636004658c801197d20046048801197d60046008802197c2008601080258012009603e802583be00960128035924e0d4a00ec02f003b2f9c00ec00f003b2ff400ecbf7003b2ef400ec019003b00b400ecbf5003b280c1ea401797ee005e5de8254801f0174007c02f001f2f9c007cbf7001f003c00bc881002f0d7c5f4400f80b6003e5f2800f80ba003e018800f808e003e5f5800f8032003e001800f801e005e0328017802e0076168801d896a00765f9801d94062d2a00bc031002f13ac00bc02f002f2f9c00bc035002f007400bcbe1002f2f9400bc05d002f2fb400bc60d002f006400bc05f002f005c01cc53b007314dc01ccbf500730c4401cc13900b1003e017800f97ce003e01a800f8052003e001800f80c6003e0b4800f801e00e65f48039964a2d42007c05d001f2fb4007c00f006100d6017803597ce00d602e8035806200d6023803597d600d6122803585e600d640e803586be2fa2018c03900632f245fb402f97ca067a015cb150089006602e8019803200ae5f6802b82ee0faa00cc1770033017400ccbfd00330ec400c401f85e6007e00f8022804f209c013c81d004f2094013cbe9004f0594013c005004f2c64013c16916a900961798025851200964138025903a00961db802582ca00965f4802596320096002802581be2d5200ccbb30071000e5f2800380ba000e0018bec801b27e4006401397ee004e5e4801380a2004e5f380138072004e00980198c1a00665e4801980a200665f380198026006600c8025804a009e440802797d2009e1af802797fa009e05881c8804b0144012cbe7004b2f24012c013004b01ac012c027004b02c4012402797ca006a009cbed0027004c013c893011500962408b8c804700a4011c063004705a40b640198026006600c802380d6008e154802e802300d403a400f85fe003e2ff800f80ba0de2003c0ff16a9001602e800597da0016002800797d6001e01280078c1a0242002c025000b001c002c05d000b003c002cbf5000b13ec002c011000b00ac002c01d000b2f84002c2b9000b008c002c1b7000b009c002cbfd000b0014018cbf3006300ec018c60d0655009e01280278bfe009e17f806a800b0014013c011004f1404013c01d004f2f84013c08f004f05dc013c041004f003c013cbf5004f0cf4013c079004f009c018c0250063036c018c049006300ec018c03d006300dc018c44100a900ae012802b80ba00ae06c802b81b600ae039802b82ee00ae306832a804f2f245fb4025807200965e48bf6800f001c02b401581b2005606e80158a562fda003c0bb000f0054003c039000f001c012cbfd004b017401340158176005601c80158bfe00565fe8007804a001e5fb800780a6001e00a80078022001e00280078062001e015800797c2001e047800797e6001e029800780ae001e01f800780ba001e003804f97fa013e2ff804f85fe0cb201fc0b1064d001e030800797da001e00280078022001e0298007802a001e018800797ca001e015800797c2001e01f80078166001e01b800781b2001e06e800796d6001e0e98007870e001e3068007809e001e0f380078932001e19680078a66001e17f800782b2001e04080078562001e0038067828e01fa015c01d0055009606c802581ba00965fb802583a6009602b802580c200960298025802a0096007802597ea009606d802582ee00960c0802580760096044802580ce00961c18025807a) (q (ReplayFast.packedGroup 2 0xe16880038056000e0018005800a001e00a8244800b2fdc002c255000b131c002c9f90181000e017800397ce000e02e800397da000e01880038c1a000e1bc8003814a2faa000c05d00032fb4000c03100031834000c379000300bc000cbe700030004001c0a517d500065f28001805e00065f380018002) (ReplayFast.packedGroup 1 0x2e800197da000600c8001805e000601880018c1a0006007800180b600061bc800197ee00060ac80018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2210000010000000100001000000000000020001000000001101202002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2210000010000000100001000000000000020001000000001101202002000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2210000010000000100001000000000000020001000000001101202002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 37, 45, 48, 56, 60, 96, 113, 168, 188, 220, 244, 249, 253] 0x2210000010000000100001000000000000020001000000001101202002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 18 ≠ false
    have hv : Q7.OrbitH7.ext p d 18 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
