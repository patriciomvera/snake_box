import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc21742681d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x107145) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d239c63867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc758723e)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x102a03) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb6d66234)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c436869) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0x1021842c851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be36c678cb)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1541a815)) (.fork (leaf 0x1da2f45688d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21e434867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x85)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x10e615266))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1be17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c234467851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de39c63867)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de344678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbbd702de)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61d439833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10813f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10e195) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd9dac248)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb2d5e2ba)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a895)) (.fork (leaf 0x1de1bc35867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10a13d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a228448889) (leaf 0x140850))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd259d338)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x72064)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc357f2fc)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c457891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1722dc5a8b3)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14620c11803)) (.fork (leaf 0x1762b45582b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x120810)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ce39471863)) (.fork (leaf 0x1021f43d83d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8d6a236)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346588b)) (.fork (leaf 0xd619c31843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb0d5a2b2)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235462855)) (.fork (leaf 0xe21bc3384f) (leaf 0x131832))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xd0d9a244)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de33c6384f)) (.fork (leaf 0x102169) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x4f01e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11e80c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc31853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12689c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1d232463889)) (.fork (leaf 0x1021842f859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x10e1dd)) (.fork (leaf 0xf21dc39837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x107147) (leaf 0x1de39c678c7)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c45682d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121892)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c658c7)) (.fork (leaf 0xe21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e478881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043c861) (leaf 0x126645274))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x20238440861)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb024a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3346584d)) (.fork (leaf 0xde1a433827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1d239464869)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x108153) (leaf 0xd45a1246)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3a473867)) (.fork (leaf 0x13623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11f80e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x12781e)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2ec568ab)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66891)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11620c05803)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc7d8830e)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ce394718c3)) (.fork (leaf 0x10817b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb7d68236)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c428831) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e334658c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x129822))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc33837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x122814)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x87)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea394628a5)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x134838))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232463889)) (.fork (leaf 0x10815f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d42a835) (leaf 0x11762726c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b43582d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b45288d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3446788f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452825) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbcd722e2)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc31853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12589a)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c48821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11a804)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5382f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101153) (leaf 0x123816)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61b435863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7506a)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc4581300)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe05b9370)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2781f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x115623444))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15e2444788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba15426845)) (.fork (leaf 0x15e29c4782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b63346588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb1d5c2b6)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de37c6784f)) (.fork (leaf 0x107169) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x10d197) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232462889)) (.fork (leaf 0x1021842e859) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1a233c668cb)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466891)) (.fork (leaf 0x1da1b43584d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c45682d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcdd94242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21a433849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x20220438841) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee1cc33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846e8a1)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb5d64234)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc4782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16626c49883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd55a3246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc3584b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3a473867)) (.fork (leaf 0x19623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc658523e)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x102145) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622b454831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x146685286))) (.fork (.fork (leaf 0x109159) (leaf 0xe25bd24e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba1542681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11462126a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622bc568ab)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61ac2582b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1de39c71867)) (.fork (leaf 0x15a2444688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc758730c)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba3346284d)) (.fork (leaf 0xde19c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x104a07) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11b806)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c436851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc558a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842c821) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1378be))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d239c728e3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a433849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x18622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578ad) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19231c62889)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21d42a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ba354668c5)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43584d) (leaf 0x130830))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125643484))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbc5712e0)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10a13f) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12581a)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb355f2bc)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1b43582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x73066)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc3d802fe)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c457831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e638c59873)) (.fork (leaf 0x1722644b889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe05b924c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x18620c21803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2444788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de344678cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f42e83d) (leaf 0x13a844))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb956b236)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1d439853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2644a815) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb155b2b4)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x14227c1081f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x109151) (leaf 0xd159b244)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e31c4784f)) (.fork (leaf 0x104169) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5602c)) (.fork (leaf 0x16e2bc53827) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39863) (leaf 0x110619268))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c4578a9) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0x1021842f851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33837) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2c45688d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcd593242)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21c434867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x20220438861) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdbdb035e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xee1a433847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629c51883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xb5563234)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239454869)) (.fork (leaf 0x16625c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109153) (leaf 0xd4da2246)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3182b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11f88e)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x104159) (leaf 0x12789e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17e2ec578ab)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc8589310)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021f43d86d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb8569236)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa25449815) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x124898)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xe61ac33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc738e3)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be33c6384f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232463889)) (.fork (leaf 0x10aa13) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21dc39867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x104147) (leaf 0x1be35c678c7)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121812)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023fc78881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da394718c5)) (.fork (leaf 0x2022043f871) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xbd5732e4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdb5af24a)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1c61cc35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb4561234)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2c45788f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23a472869)) (.fork (leaf 0x12e25449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x103153) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac3182b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc4d82302)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x145683504))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xe0dba24c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe17c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x13683c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17e2ec5b8b3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc5582b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e2444788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c6584f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3d877) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba56d236)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61d439853) (leaf 0x133836))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd95ab248)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe619c31843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4c821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e434839) (leaf 0x138840))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb255d2b8)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x15a29416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16228448889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c4784f)) (.fork (leaf 0x10a169) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc357f23c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc54831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13225c4a889) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdf5b736c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b234464889)) (.fork (leaf 0x1021842e851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba36c668cb)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x17a2b45288d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xce595242)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21a433829) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdc5b1360)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1bc33847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c62cc51883) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x202384688a1)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb6565234)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437851) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd5da4246)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1962ac45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc6d8623e)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x103145) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c456891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c6c46743d79462232a1eac009139e28ac52a43d194ce01fc14b80ca879b253c4a881cc8797221443f81d6878728c453b43b7884e0e5e29084f8870f246c4918a828703148c5208a6c86fb23641be437f9222242c54141ad835a22ec1bec8dd03ad0de619b81ca86eb29b42908371811608f21abc66512a219021a8c0fd01fe07521a2cac70e710d0650f8a130a010cb65368247156a090a195c08b146a29b20d6ca6f116e06b445d4329875e0eb40e543278822240a192c38d07260752191c1db07aa0f1403643219dde3bfa13ac2751a910c7e13a8d46863b09d46a2431b84ea350a18ac2751a81039e0738c5c8627039c62d431181ce3162187c0e718ad0c160738c5482c7058c62742fb82c63132179c16318950bb60b18c4885d7058c6234221844230c2174c221185d0b9e1108c2c85cb088461542e3844230a2170c28b179d0b761458bcc85b70a2c5e542d985162f2216bc27717590a061408b9c85a70a045cd428385062e3a149c2831719096e5bf829304b62dc2168c29316d90b3e53285ea858329842e742b394c60c4a156ca6306210aae52f82fa828f298c0a3412d94be04b2152c7f914e10a8e47f8b2112050a865398a31101a265a14fc333091d0a6e49088fc85331b7457786da852b197c36d42878dc21934356427d83b617142df427981ea29a213acd3d000234fa11cc07500d908ce53586af0d5a21241b0804114cd08c61b1803306d5088661281dd184d058e6218c45028b19ac3368a6d028a29ca073cc5103c2314a005c00b18162fea005c29501ce0a2c5e8828917860a1c5d982811746058c1188233047209d4110800b1dfa3bec599400b80162d02110c221169d09d613c8b58847309d45b3423384722dda118c231170d058e13e8b9481cf0a2c144827705020a0c5f28be717a62f545e78bbf17822ed45d78b9d171e039c12d823316de2dc45b58b5f02c62d72073cb7f16f2039c534429597d22fda149c29316b607645ae429384662d7a145cbc503be2f1a144c277050e2ec213bc289051609dc12d823317022e0c5bd8b6f16e22dac5af816116b90a2e1418b9085130a045cf4287850e0a0c13e8b92850f0a045d042839712000c5c54281972e076c5cc427d846209dc5c24231847208c45ba423984ea08e45b2427584f209d45ab427984f209f477d8ef9166109f60058b3e84f308845a642778462096c5b94231847208c45b1423984ea08e45aa427584ea09dc77c8ef7165d09de0058b3c84eb08845a5425b846208cc5b04231847208c45a942398472096c77b8ef51659096e0058b3a847308845a4423384622d4411982391de63bc4594423980162cda119c221168908c611882331dea3bcc595423380162ce2118cb470443298c5a1400b94be2cd2004c00915ce002a10fc00915ca002a10bc00915c6002a0fcc00915c2002a0fbc00915b2002a003c0091596002a002c0051526001a0f0c0051522001a0efc005151e001a001c005151a001a000c0011516000a0eec0011512000a0edc001150e000a0ecc001150a000a0ebca6514c229fa0eaca6314be29f20e6ca6114ca29ea0e5ca5f14c629e20e4c00b14ba00220e3c00b14b600220e2ca5300150706526800a837f292400541bd9486002a0ddc9e1001506e649d800a836f24e400541b5926e002a0d9c821000d06c640f8006835f207400341ad9036001a0d5c817000d069e40a8006834b1f7400141a38fb2000a0d0c7d30015067e33c8006833b19dc003419b8ce2001a0ccc63f0005065e31e8002832b18ec00141938c6e000a0c8c5ff000d063e2fd8006831b17e4003418b8bea001a0c4c5ef000d06162de8002830316ec00141758b72000a0b8c5b7000505be2d9800682db16ac003416b8b52001a0b4c5a7000d059e2d2800682cb168400341638af2000a0b0c5770005057e00385750009057600385730009056e003857100090566003856f0009055e003856d00090556003856b0009054e00185690001054600185670001053e00185650001053600185630001052e0018561000104ae001855f000104a6004855d0015049e004855b001504960048557001504862a98008823b152c004411b8a62002208cc52f0011045e2968008822b14a4004411389860022087c4210011043620e8008821310640044107865a0012077c32b000903b6194800481d70c9c00240e5864a0012071c32300090386190800481bb0c7c00240d5863a0012061c31b000903061768000817f0bac00040b785d20002052c2e70001028e172800081430b84000409f85ba002204ec2d90011026e16b800881330574002409782b6001204ac1570009024e0aa800481230544002408f829e0012043c14b0009020e08e800080d704640004069822e0002033c0a500090196051800480c702840024061813e001202fc09d0009016e04d800480b302640024057812e001202ac0930009014e0358000809301a4000403f80ca000201ec061000100e602d8004806f0164002403380ae0012016c055000900ae0298004805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x29ca227c44f14e5131e0fc84c680bb000c02e448d891a29d2243c48714e9122e2458a748913122453a464183ba1902120c24114d9090e1218a6c847f08fc53642df800e0b7a122c24514d9123e2478a748cdf25b4538466d92de29c2335c6ab14d519563528a6a8ca31ab4535463f8d4e29aa31ec97114e118ee4fe8a768c73002452a463793ea29da31ac96714e1189e4ff8a768aab27ec53b44fb93ee29da079c0f314d103c60788a6888bb13ec53b445783b616fa173c0090aa90b6e22b845d15010a0e1738283183230446078a67020a29a2141c2db17f2189c5338be917da0a0c5e980af17a918ce0f182bf051d18c6700855d1c0518be3ce8b070f410cfe19e833f039518b6381837c8c5720341eb453b91fa2c7c481446999261ba464a4443888629c201cc0090a761552015c039005611a207bc0f714d116060ec88290b36160214ac6e10529180e3018b7c85b70b6c60145f78bee3b0a314c5f71d81189e16d8c048be717cc5d445e58bca2ee21cacdb1072a36ca312cce50eda339a311ce0111be380a310c36301c60d9230fcd230f96348230eccf319ea33946738cd91592334230dcdb1110e36ca30cc75714d9185e53380c7154e031230ac7ad0f3912c64ea84b114e518360a184508c170dac54b83668c1329d42158607895e1212204c409054518160a087c114d912162468ad1090913561bf8902889b236c46b8a82872f0e5c53b443794ce033c54b80ca85bb29b4125824485af080c10081ca8567135453b428b8cd21b4a144c0e7045d09de1f688df14dd08862268a7282c707642c040e7886e29aa069ca7308a21124070880f056502f653686610ece1d6a005c6050c0e039c0b182811882088416e82d7001609dc144828b1842308c5f480d317a6303c5d280bd14cd034e5d68bc10c122f4c6078bb501a629a2304cbcf177a2f345f18bf317f6301a16bc2d717ba2fa45f842dd97d20b745f98c090016308a303c5f118d5181663e8c6c85d317c4634428185d2181416d8c0905020b745fa4605983e0b6c6018bfa85b70a045f48bf08507096c5ec428184b60b5c5ef425b85b6181430382810506180c12d46078be62eaa302c5e51775180e5bc859f16f5180669780071a6117fe6b680051add17f66bd88331af917ee71989271c6117e65358a711d26271c74a45f794e23afc2888ebc8beb3b7c10f8ee085c33b9c0048ee885bb0b5c5f182e10bca0a245df42d785ba17d42f982d68beb17945de45f3974a299c0408ba68be329ac62f868918c117be6af880f1ac117ae127822d00f2299a2f4c23d14d9179e0e6882f11f909ce672827319cd17965da808d176d17866d58dbf1b8236c46d98da515aa36722efc1d703be07522edc65f0db11766444888f03ad174e0a2808d0ea608f20cdce7908b639ea0b7c6d7033605bc0eb45cf94e225b458a896e83371b4c0cd86d68b9b0e9c1ce81d48b7b29b409d857c848f091c536429f94ea12b414f45bb8a2229c227fc4ff14ed16e63548a6a8a2328442888a768b33092c126825103aa0e642cc8a808b6f07940f381ca8b6728344a189fe8b631ed453545af941a29c22d6c0d503a916ae2498497150116a654082b90496090a2d3c80d11a516961a881d5007603422d1c51304a208b22d0c1410479167615480ca8b33124c1cd836a8167079c03640b1816202cc0e54597886a10cc0e5459394de1fd44878a0d0b090cbe002811b02320cba2c8ca6f11762c5445e458b864a0d922c2c8b714dd15fe4b48a708367234c0d988ca8afb0934122457b847a090c0478579849e07522bbc7b514ce100c03f80c68aeb0a5c154879c8ae739e44d68e7a8ae323c447a81d68adf1bc4541422f84562a74117456d88a62acc226456b923a24a454145698c1e23f22b3ca6d09ee139411e426399ca098c67345659bae22946ec4563892a073434287a28ac320ac0e6455f905623fa2aec8eb11ce075a2adcc99195d1566672825319cd03e607c8a688aaf1a043d2455394ea109c25685328aa322fc5374447901a274c223454f94ea109c2a5c4af0a6515264698af311a1120651284808a8f266c58c899e8a8b1a1429fc6490c8114ce2428a748a6329cc51883cd133514be75381f91d5106ce0c581b28a5b20244cb452b904e2412294ca6901f70b1c07d451b81f629a207aca69154603d2046c08d14d114566e98de88a1738f40fb8e3e89d33b24274450795ae140227ec76114d90c6625e8318842f085c76944e9842e3b4226bc9a7134a2a0a26ac503158613e2264c99d14e513165398999164e267224dca310935130e32781d689831ffc46844bf8e1a1902248ca3d0921052625e814889531a043dd86e30db5129637186e7150512864ec8484893f21ec57788788937203446542179d9a085c7674499895a29ca24ac7250e460732248c6690ead12065178a8288f7248446844778da62c0c36a42ad855a2044539447594d61a9c58186a488db288c5168a8288d7201443841b38366075a12ccce504b2339a234c143095e070a223c873163a21c2221c7f5141a25a20d6c1ad14dd10f653983cd054110ee490890688731c6c53b44378caa29c2046c08d0bd229b2211c4fd14ed0cd619a8331039510860eb83cb0ffe21e21bcc33906f1107e5368a350ead10760a18448883729b409b824688332024465441191a2)) (q (ReplayFast.packedGroup 6 0x144427d48118fd6170a3fcc4871572123a164c2b705922a023fbc2f50d211fc653b850f03ea13fa3f7ca6f0a1e01dc1ed47e783fe07f40e547e180e6031a3efc431085e072a2b6c56d14e514462888a708fbb250c53847db806a05e433947d994ce0104202890f018e01fc53747d7929625340e647d592961f4e40286a6880b244c2028a6e8fa31a043d687a28f9f1a34308879a8f9b050422447c780f61a5a395ce591cd50c767268e2906391ca67028e168e4f177c6fb47219bba37da380cddd1be11bfe6db8dca8df70b646d046f99b1a3682300cd8d1b4d17f630085fc8def33ac67f46f399d6341230fc54319a917fe65f8cd48bf332fc66d44bf897e32ba171c2e3191517de6398c8a8beb0b8c64245f198e632122f7c5ef0e56381a2f7c5df0e5237ca2efc5df0e4e377a2efc3150e42373218ac2f30c3e36e2179c2d90bfe368a16cc5df05b20bcc18a8d528bbf17bc6c742d98ba20b643808d168ba316a437f8d008b53151437d8cec8a8b150c37c8cd68a87150c37b8cc08a8712fc3798cb08a832b0c2868a6d0a1216a225fc3050be2326a182c2e3060a321a11cc1db00260ca411c42e385d60b8c63a433582ee05ec30a8a6a805f003c00681d9009a0cd401744139266104a25ec3a7111a22541ce85de882f1a2c4a381dd0cca192c25f43fd83ba2534391854485ab291c2e840bb85aa02ea1fdc41707f90eee20b83ba8757105c1d54301897a0c0218bc54307f50bf62a1831685a3150417e425b84b62ffc16885f9182d0bae12d82eb0bea3002297c52f0bed180e30185f68e5f14bc39747c38c061cba3dfce771d0d1ef673a8e868f6f39dc74247b19cea3a123d7ce531cc91e967298e628f3338842f247959bfe384a3c9cdfd1c251e3e6ff8e108f0b37f470847839ba637aa3b5cdd51bd11d966d68dc28ec336bc6e1475f9b5a37123aecdaf1b891d6e18d8d9884eb342c13a47599a1a09d23abcce319ed1d066708cf68e6f338c67c4735996e332a399ccb91999002e0058ca684b71ccc12d8bda8e672f5c5f742e19dae0b82189ced505c10bee76b8eda85d33b5476d42818502323a169c2811919002e140800b19210a0e1698c7685031ccc174831305f60a0c1408c3e8e670b4c63d473185a631e2170ced905c1085e76582168bef3aec2fb472f9d7217da314ceb70c511cb675a86288a5f3a4429746039d1e14ba2fdce8d0c0517ce74585f28bcb38bc2f2431f9c5a0c7a285ce2b0a1617ec71b450b8a16390a395cdef0e53376c393cdc90e4336d430fcd9f0bff17bc6c5431b9ab60c6a188cd5906210c3e6aa830e8bfb354417945ef862a17f42ff8d4f0bde358a2ffc5ff1ae117f62fe8d7e84eb347c13a42ed9a3a0bb2172cd1905c9180668a82d8862b1c0418a86011a26187c69246018c0234ca380ccfd0dff33a437dccd30df332f437bccad0de7325c2f8cc83060b0b8c63842eb982a0b42171c5f90be20c141758c3718260b8a2f8c5f118c517e65fe85f597ae2faa149cb6b05250c865b4829285c30c8417085f51dc90b861708eec86430c842fc85f51dc517e61708eea8a5f14bc75285f91d3514be2978eae8c07180c75185f91d31180e2978eac8be717cc75085f91d2d17ce2978eaa8bcb17942fd8e3a8bcb142c723431f863e17ec71c431f8a16391218ec31d0bf638d218ec50b1c810c6e18d831d0bde35aa18ec5ff1af10c6e2fe8d8686230c4418d85ef1ad10c6e2ff8d76862317f46c2430f861e0c442f78d66862317fc6ba430f8bfa360a179c2f3061e17bc6b2430f8bfe35ca179c5fd1b0109d613a82f30c3e34b2179c6011a750bb618f82ed0c3e34aa176c6011a710b9618e82e50c3e34a2172c6011a6d0b6618d82d90c3e349a16cc6011a690b4e1698311050630ec17942d38be2319a168c2d1061e0bb41728c3885a317c4632429385b217942f982d305260b4430146f18082299a216c42d14e6252453846ef9d3a12c474f46dd929a192c38986408b5b389c71285ad1c4a101471345ad922629ba2ccc24f0b310bbe000836b046216b4177456f91b6235c2b7837c8a47148429185a714e515ee2bd8a6c8167076c04580b2823f07740b9813d023d170e000882f100e1f822dfc1db0b8616fa2e3c1db0b8e16fa2edc6e10bb501b60ed807300d91b560ed80a9011601b22d7c2f514de0a942d788b88a7f077429f45b38b6629da2beca6d026e15f2364ca3114e628d451b841d14d911060048a54850f0a1c535423d94da1104222823c86770cec14d46c594ee283c4a589f686af07741ab43b7876e29da242c48514e91b0e307870f04f903d607a80f8814f077c05345018a0229da27cc4f914ed140e2818a768893112453946c18ebe29b235dc75b14d91ab63ae8a6c8d571d6453646a98d5e29aa1edc3db14dd1a9e00087e08d4b25ac53846a3933229ca350c9a114e51a7e4cd8a728d3b0014411469b932e29ca34cc99f14e5153610f854c8d2f032c5334693917229ba1eac92907a90b3e04682ce828f05140a3469180020bba33ec8bb14dd16d600185b48cf707dc4a0467983ba047a1ecc3d914dd0f761ee8a6e87bf0f7c53743e187c229ba212c1f7084919de0f0867c8ceb076c03640c5818a299a067c0cf14cd031e0638a668193032453340cd819a299a339c1d9005d19c62258a7288a7114c539445188a2) (ReplayFast.packedGroup 6 0x299c08d85ab08060f945298616821b29ac086810f02262a0408d89670d021e7a086ca5701ce043253cc40307b5299604d88550f961f0416e409b8e221c6c53682dd0496026c1164a6390621252530c7b5018a00ec5334a5f821e044c54049eb8f960b1c4d0c9a110a904365358a71138e18bc340847513e627ac3cf86f10afe259c17c811b06c204342d54a5d94d605140348a5d083e29c252ec22b0452046c04785b1013e29743098a5514d12976317868113e61e7c3028a7314b7274c1504a599242169a52bc9210a75295653384930b56100c50383e5019a294e01d81d494a3107c53841338266291453647cf8c262464067441f80d205145078711148628044a18a730c0a050420f8a6d0bc61f3c3eb4a4f8d021942526c7c10f9d290e51a8a311485292e4a18a4994622802523c9431451246648c8a66948b1f043e84a4394e6278c5364a3781ba041c538894308a528be03f8a66945701f41ef40af815e29a2514ca31140128866ce8dbb1b7a186c6c486f8943f29dc4798554942f28cc31b4a11941e29c2505c229012608b2504c2f706d5281e0808103150104d609181350cf127f65358a710ca6271c31f496d8c9229c23f8ca7712da10d43f8859692db29dc28785010a0607cc19447f186521fc2175c25b05d6253c5fc49678f961f04122436186c22b441b449318a1e0f6a44ec4051266241a2fac1e103ad0c8653883211ce61efc4cc889c897f1bbc6408a6712622fa42fa855b12ce12fa3ccc3211139180e19086028b5b16b43cc431d92da16b418e45f3864217ca285c5ad0a151cc637787308bfb23042fe42d98dde230414982d91b4d0c3e460830e8b531bbc14985a91a090c4646083108eb723043ad42d38dde0b4a141c6ef05050b8e14986ef05c50a0637782808bbf0a4c46086ef0bbe37c2179c6ef11820a4c17946fb85261bbc46086fa8c3f1bbc149861e8a8b1bbc1498544862b0a4c37788c1062a372a4fdc2930dde17d22e8c6ef052617424fcc2930dde16a467f49f58dde0a4c25f43058dde0a4c18242eb8dde0a4c175425b8dde0a4c12d45438dde0a4c2a18cda8e6b002c39a473380161cca393c6ef11820a4c39347c386421f0a297c3210a5d1cbe190872e8bf70c842fd47af92da1eba3d2c96d0f490c7e2d6831e8bcb16b471185e493db25b472749e592da39424f1c1410cf1278653989df828609124eec17d02fe072a4edc48b1576123a3bcc55919e51dde3bc877703ad27664c684251501275607281d48b7329ac3548af90b7112f66d884bd1b65272e53a84b702f214ca4e0c7cb0f8229b40f4832c937b33941388ce693630e4c01d8368935f29dc38d8a350c6d268638d8a6c933f1774466499d92862054336499b8fae25a40e649999d023a0c2b98e691cd9265e3f981d6932739e42038e7a93230a4c377830508d2156a4c7c365131b0e3c1c88a8092132484484498580fe02042c248ff905a243c47f497994ce032454e80cc92eb085c39684e912d525ce3558b090c3125c64d6846514e525be03f8a6692d329c450687eb0afd002e3778c6d12d2002a4b6ca751c9210b472546ef9866039c61a43218dde29d2149c2930de20c824b5cedd05c125a6141828092cf11a46374951895a1122203c9bb1372075a1ffc3ff080e2a024a7cc11020a303a4a4c80d1345250653589c50ca611d249fc30b0d2124f6370865d053124ee29085048c9b29ac370864d050e2ba435449398dc2075a0c5c8cb117a234c0c581d68fc71f8c353493799ca1dc4673493588d2327212dcbe904b524c61908041052524b66c88da48dfb324c37e8c94925739e44dd8e7a805b1a5c01680c691db23b4536492994e608845678450924f396c736492585d20c4a431c28b0cd2218a44dc2170c52226a48fccbb19850676536865d0db6067427e491b94da1974360819d0db5246607f8a688ae333943b98ce6832338042b88e02831b06440c6867c83df15440c7858483db07b40f781ca922f02240534901820a16d243bc875162e21da479ca310a4e29ca478c001039523be1a880cc91db177446781910d592396469818b1195238632c86438c861902431c1670db50446536876710c5042e6088c0f021604440ea48c98c820732463c68914d523166fc8e0c80df01bc33a48c38bc60732460cd4b05f2353245fc4ad091d0c361868690917b1ffc46981b110f522e645c837d119d22ee1e581d70ffe21ea45ccaf30bba222a0b6c63f02da194245bce5f115739c474048a784ee075244ec7c30bf6085c396889b85d213a418948998ed2075a44bc1450891224e33f8683039922466618cd88ff31fe453a488f831617742918a6c91170df40eb87ff11a5221e536865d0ece1b02442ca7703e2220e287845c910329d40bb84b70a6521fe4498891150521f65388a6b0ca6271c33645578f5a155a17cc2a505f229ba43cc7ed0b8521b61208ab10485218e33086c090c31eb442dc6810f4d21663f9863490ab1e6c58287a08d1b1a3434581cc90a71a3c243484994e22a0c26b89bf0cdd151e2a38a7290870af414741a790e221d40d3816e90731a1c34281cc905304fc33c4823846220864e38a6a903f1a1429f41af8cda06bc2bf481d928a251c0e6481b8fd21a9a40cc9451021205e0e585b7023d20564d489ab03ad204e216842714e2283c27d45118a1e))) (q (q (ReplayFast.packedGroup 6 0x23c04c845108fe19e2087c7110e36043a18bc4d309de001c18b8a0d14e10c5e537840914de01fc1ef430394de100c03f83de854b077404d42a194de100c1f04185829a04ac0c24113838a2894240891d09a902e63528a70813704ac2f3400783ba044c00387250bcd001e533853d022613c427580b9000e0a8429e811309e2137c269809b017229ac42a87cb14de077404186890f3a1f0447783eb0bd202342e385e6854329ac33c8605028a29cc4e9880d098904ce5388a0d12861a92087c61314d902e60038113013629bc29e84eb09be13c41518405121e29ac5338a6f14e2283405c810f0246299c42a806903aa00ec31789670f6a29a41078616821f0cec08640b990aa29c4073806908e2271c33689430246112406e862f12ce0754534820f01fe2982003c09b017227a4538813314d6026c537890f14ce101405c853d022627cc27884df09d6134c4f4810f14e2250c034885502461a044b3857514d2083c30b803b0676075407280068267254c1fa410f94de29ac08786890f3a23bc3da82290102237c349895314e1043e535860514e62c8c53840b994d6044c19d81130a7a13ac27880b900d2020c3028145021d02060408a668237101c00181d4822f01a40478133045d043e53989d3054102e6181853d022613ac27881170cf223bc05c8a3108f2026c53785350a6e134c202890f14ce08bc086811b054a1c6c5368a090496075401d8365021e0e8c540430382260a8a152ca01141a29c208bc0b91016044c04d84df09e228c4537812314e228345008725092a20e453788ff14e2269c4d280e7054a29bc5388a0d1342045c15142a583aa039407682a3080a0dac1b48a671042010431f877b0f560f541bf41858f5a20e43ce4117880a299c01d8a690a62083c105861681771c445098a00817329c4539880b0226026c537853d09a613ac26f84f101720a943fa80070cf211e423f844908a2037423281d50462101415140b994de28340c283f5024629bc46f8a6f121e299c2028a0d002e003c0098693010202e40738107022e07542bf803b1042208c1b282ab021e0c5c17f40b988a2088423880dd03aa1a0401d823106ca0aac01b830312f2031405d87ed017106165378a0d14e6077433c847f0d12112422888ef01ba11944d989b703aa000c20388f50aa21a4c53385cb07d61e7c22087c90f3e1e8c0c28611039911063dd837e800f044c04d8a6f0a7a14d429b84eb09be048c508844908a2037408b89b3136e07541518405122208c4533803b06c2297c003837f0ad6275c3e4844113e22152508c471054610145338231021a07521faca6f11be154218bc31707e9282653684d309e2184c53346a58d4a2be431e49a18e3628cc50046058cf2278c30289a09017044c0a881dd0bcd162e199858a8c27048c126822e883f00ec4bc4113813618440ee860f039a29bc46f8a71141a29bc3f5855111f21f52086c0e501da182a04dc1dd09a613bc517809b0c22183c53381cd0806202c538882f0fa9026e04d847d08fe0434517853d09a613ac26f84f1022628bc29e8a6714d629a4201801d00360d4453081dd0c5e1c942f341138c26299c201811314222824538841f024619e2504c1d514a203740838a71148e0882089c11303aa03b450489210a75295640486a68fdb082c2d8881a8f9b283c500461383ba1c942f3c29b1242049e41885e681370434517853d0a6a14dc26984eb09be13c4277809b0906049a1b3c61312320ac2093ca6b013620cc0ee83670fda29ac093806914d61c44477861314ce29a43e681d506a20ac23f6c679083e29c21b3c36700d229c43f6829a86cf19e41148a43028a16c41b389f30e3629b44f18a7314aa184424a880913a61a6a52ac83305350d9e419829b0c22183c1b386810f4528de4a583f68fdb18443078a67039a1f5c15786a70fda1f5c35387eb14f10abe40482ae9037259c3d1871b0a6329b41228aa304810d9e0ee81cd028a18141b38a730a620f3451486a712ba29c23e6c0dd146e29c42248a0f1451049e08987110266048c33c4113824619e4047822a813729ac0938a670136044c3d683eb00d6122a089c1270c22077430781cd14ce0f243d18a710fae0d9c2018615105e1a9a04dc61103ba183c0e689f30e3627c453687cd01360fdc538409b8c22077430781cd0e3629b43e68a670806202c38d8a6d0c22077430781cd14ce1a9c47d88d31196122c1f883e904ee02340418241013609340898a809017185453847cd9012202c3e68a728227044c0ea461585f21fac1ed43f79056206a1b3c809101629cc30284488563299c01d840301990abe4058448824f0f2409387110c29049e09387b5045201ac2454127891618bc38d8a6d0d021e7c3e589f1010601ac04d89670bd208a408d824d011a295431789f114ba00740018681024e295c089836714e20abc37882b10b720fec370855d07ed0d9e1d1836694bb2a041f48921119d29560ea83ed1242233a1e4c68909150d9e1b283c906cd23be38887ad0c5d0fae154822882270e8c201803b06c90436517853d0a6a14dc26984eb09be13c4277847914ba19e45358123021a184c308860f14d2044c5348a670c26040414e84368227077453380e714e2271c4cd840314aa0f6c1f5835911dd043633c812314d6299433c8a6914d604343d687b5045a) (ReplayFast.packedGroup 6 0x22542fa41278b0e049a0cdce791cf6066c11844c5885613124edc9db14e9175638485c10baa115a225ca7301aa03bc2254ab98e1a191c34286408583020416042ab85f20aaa49ac9350bef1cc42fb4ab794ce03f41e847c78f8e299a07bca69011203da53fc70914fd2a365468a6c92e725cc5364ab3828a19a412382bf14d92ac6518862695230ccc2d5854d15212abe51a8554955b10a4555c42b03952aa638884fa954f24e42dc45a784860cb45398a3f0b4d2a9653b859708b92a862cb8690953f283453b4a9d901a29ca49fc429127d2a6e70e831e9533299c01a80cc952f1f7c49f41a78b36069a54aca35119d2a4e3258640952326341b54a8f8dca1b62546c2bf06592a2e32b8642951307ec49d4a8783e22a1614b822c94ff171434140af815e299a53ec5ad0f4929e61d083a51501133e53584cf0a7a29d24ccc9990c4629ba18bc31706c5294653480f71536146a02ac05500ae08b23daca6700f210da267c68114f21e6c27684cf09b629a452e87b514a229b449088fd14f720bc418896894f313b426784db0d0229a452e87b514a21f045364a659c12297e4f68e190a15297601080190f3e1e743e58b0f0af6295e0448a6c94a3008400c8579045a01e453345b180c216c2524c9690f3521b6010801914da15e4044886c948f26cc73d4a4390da29b2031c06100ce08b202dc05b00c608b2519c021003229b415f857a92731b9449c462d9926325437e862c92d31c6438b81cc8b63019c02c822d0b6225a2517c8af116615fa0cfc19f03ad28a6010801f003215e440849999c020fcc701496b94e2395472d8e730f7e1f0c10b896b09d21cb44cc85fa944b248429d4a118b6228263cf8b0f0f390e966d883a51b650e866d983a11b6127a66d88ad51b651ca6394831c93371a043e087a292d31e7c3ce87cb161e090a2b0c82d0ac124de0828a668ee729b42ee8773122f1ab457e86ba91eb03b40ea48b794da333c312882999b233ba410ca6717d20baa131c9e5116d09661318259150120461a889168af309342bc47ed931a1fb23bdca67015a0f42070c44901c211423bbcec707023b12248c49114d91a0e2f1845686630eb417a8331127d0c0e0bf800d067200d4181461d806a0d8a2d9c1cd092a183c3cd45818202040c16d835089d733d430e8ccf19b1120e51885b287ab24cc29d4303839602c433942dd926e15c40eb423188c22a02093c6830b01045e672877719cd044e09388fc821f0f345244033806600dc062409b815202ac0e54007800e29c2041c4011501001e27784f109be13ac269853d0a6e14d4003810f14ce020c1ea809b13de27cc24182dd14d5026e27784f109be134c29e8007021e299c041809b09de134c0038a6706061c6c51a8a008137026c0ee86110c1e044c08b81cc81371dec15181dd0136039c034895b05f208c44b488ad1336125422b808d0bd21f2c42a8a6a8ef720440ee809b0f96045c24a877a90230a8c20281dd0136039c03483030bd2023408b8495039a280422b8a2d037a18bc2bf808103760f7c1bf87ab14d51dee42a8a6a87ab2c8c18181dd0ef60774308860f02260f523bdc09b14521dec24a881104610f562e181cc862f101448141b593ca397a041c4ef09a6001c0ee80830c22183c08987d7022e0732041ca67021e14f426984eb09be13c4414862f10420fac03f808114de29ac42a87ab0f661f240da882107d601fc3e087cb14de077404185e9011a0f542f341b5862e29cc4d289a709ae13541bf81b50b2120a639281dd0bcd20863d68a6a901701fc2c947ed892616ac5038401081a1092181ca0d06051dee43c809b09291a9656683de8d3f101c40a8a73028224a2302ca73095e11222e5ca73095e11422e3c463135a29ca087c10f14cd1666308860f039915ae0788aa701e5157e04688ca898b05cc41441858c220612240c0e70c69043e08789f313de001c29e85350a6e134c27584df09e213bc240848314e2250c16e8a6a89030774240812b0c22179a16eca730c5e01a403581dd10aa048c3e587c112ce29a416e8a6d0bd2083c128808d067613142518a810546179c490840108ae233c45183de898b1144224848b01c216ac0ea835108022982241c6110c1e1f5c5384481821e27cc29e84d309be13c4240808314d6120c307862f11de21541f587cb0f82020422085e889071f5c5384481821e14f427584f10902183c18b8a73128629c2240c7d714e11106046845687eb248446543d58c1e1b0c2e383ea862f1814535410f89de001c0ee810f0c22183c0e684d30226045a152c71b054328d45004117905e201435341138c22077430781cd14ce0be411887eb14e1043e53383f5062e0a94003853d0a6a14dc26984eb09be13c4277810f14d601a418b81dd054a001c29e84d309be13c427782a101ce29c405c866d0fd626fc4e18495039a280442a87cb022e1ee408941178bd2023422b88ad0545043e53588ef045e0f5408781170cf218140a28a73148628a434f88090929045e0418483022e101415143d5846229ac477890f0abe12545008a430d1229c43ce87f5130a0faa118ca6f07c22a7c1ee41178cf211e423f836b046216640ea8a6d01aa2684224410f8a7a134c27584df09e2043c08b8a0107aa1eb4091879d0d1219e21fac31705f202e453543d58c26048c536822f1466)) (q (ReplayFast.packedGroup 6 0x1d643ad840517d21a0474484e509de371c3bb86231bae385465d85f90a8a33c468482ed13da04741d68a6f000229ac08c809d01de042c53840ef93ca0eb4537809d013e362427b8ca915de32040008ded14d611a41698cb517aa0bac6368935196633242f8855b198a337c2758cbb0bf22fec5f48a69129e15146788d0905da27b408c8a71141a292c7348a731caa1ccc39b87590eb61a0474484e509de371c3bb86231bae38545368cd10b622b942ac85a9064a17342e882e51b3a36cc2fe8d911b521d946df86f91b4a14546e88dbd0dfe1e146f28dcf0e0229f46fc8de10e5238346fa872b153638240da8a5f1ce2396c3df8e6d1d0603ba08ecdb106d21d8401d851514e239543c28a0d1496042c53e8a731cd229b466885b115ca15642d481d50ba20b942fe8d910c0217846dd8dd11b9e37946f08df91bea38347048a9b14be06d472d8e711cda1efc74185fb0a5e085c49284e90c5217cc73e8e7908c639ea085caf915d503be73f87a8813f243c295409d8002030405b83ad1bda2bbc5358e8914ea375c537809f14e203bc04e8a71141a298a04ec18313ca39a4640846905a613dc6548cb50e6631b41418c89193a32cc664873714e2283472a849d015e2f4c27284ef1b8e1ddc3118e15028a254411084491b3a11cc2558599029e253432486630cae027422181af0b9e29b46688d8912e2171c66e84bd02161de43ac875b0eca14543c28a7d17d229a45fd89910c3e02245518cc503aa33640018cf11a120bb44f68da91b7e37446f28df91c1a2a6c0da8e710f7e263c67d8d0305ca36446d28dbb1b9e37846fa8e0914be396c7368e830bf614bc10b892509d218a42f98e7f0e561ca438086ff0df217f437b89f9022e32ea077ca0d14c629ca04fc92114ea13bc1d680a3017e0304000848f096204740008119017e13bc060848710a602bc0008a6b013e100458a85990c1e29a408180ef055209ec2b1897912da010435486b107fa29c2077c103162a0eb4537840109de030405f8853000202dc0518a6b09ca13dc21b80c9010200ec5388a0d0c922be45258ad70b26051430582210a620e6404c80ee823b29cc3158175023a203425889210b3620c4416837b10e1047608e81cc813b05145388a0d093a139427b814b032a253432486630b9e29b42b38241136626dc23087cb013a16ac0fb8a0114d228b415f8563030f1eac3d98a82830729c41fe8598823b199421e4119962a1252077c05f03a9027e1d68a6f14e2283427780c1017e123c53a84a3095622fc577848710a6000405b8a6b09ca136427b8b150b32183c531894d15ee192457c8a69140205145368531144628b41108b1d0232028c05f801700220004154827b013e060c2b18a81030e1eec358821f023a0eac3548651046621fc574882301dd2c7658e840b15e12c762a68af08753165437286d681df03bc1d4416f909a05ba58ccaf105110c5e5128316962b052c09586110bcd298e531861115fd046e2e3811a9627016c3da4b118c2223fa586ca6b0dca160c2dc4b0994e625442568b038122114a580c4ad08a92bfe24a8a4a905b29bc305890f105a241a514c079145125464a88a7295f3052c0a7867f0c92198c56b4af7929a14fa56cc14507f916c653684e509b213dc2d88a669467022451945b195b201e42d88a2914d12bbe53a84e5075a29bc05b80c100022bdc0608a7509ca0eb453780b700022bbc5388a0d14c62bd257bca6d15ee29b457c894314e12be64d08a0d14e12bde302814514d61c6c53883fd0b322bae51a89210546179c2f18aeb0d05298e14d8a6314952bd653981430c0914ae490852a95df29d42cc860f0c2212545388a6b141a0ff40878aee95e309441258a8095df05143024aed81122942575c8a3119d2b9e2eb85be95cb29b4126889b827614c23d4c5fb0be6226a175cbe905d51c563d487bb0f451c4e389871503992b8e3708676913714bc44d4ae194ce03f43da40838816020a56dc6630c8112ee53984bb08392b661278079150d279668882a91a1d0a064f28281157e3222140c28119412afe6498c95157e320256bc7d711912b5631a8b230afd2b4e114809f045507960f2842b13c52b465608226959f0c1c348441d94e6148420e488394ee0ca444148bf884e22fa566c09b04712b2e0ea857900fa2b2602d806300aa029a563cde51d0237e47388e0d153606d255ece67132a39a2421c1e310852aee3118e08952f29ac370864f0ca126d603f8228933b0df40eb880311a5265e5388a0d102a2674099864f132d2166672826d19cd1d5e50688588e6f1d5c39b8ce519ce33746688ac9199d263e14b81f1051d216653b84fb1622189a3d7c0af0f391a5653886e70dc61a54370837f03ae26d442c47a58b56263a2d6c5ad0f5d17962f287ae861f17943d242e585ca0c3a169c2d3194127961408ca28f5f27943d7450b93ca398218dc50b1c0a386a188c31111820c6c6cd4a418622365a4f6c3111b29142e28589ec863f387c18f46af8de21aba293ca410a4e29b2154c2a914cd287e00a8a969023008440849f794ce03fc04d80cc933b267453849eb8fd629c24f0c521143d24fe16189ea90f328d45368a3111e627823edc94510f1183653b8a0d128627da2fac3390fb510be53985210c1908e60068238867b0cf449f4331885e0cc2118c88d0b9a) (ReplayFast.packedGroup 6 0x15c1224b3994722ce25cac7cb057e1e6a5c9ccef0de52e165c281f687330e642bc4b919bda37d234ec37d102a1a740eb4ac7892a02fa2d4cb29158d0b962d482e48d4320543504b8f8bba23525c6c3ad08b91e667338a7314e239542b987989717156c2fc4b89924204725c3c08d08f5164648984030b211bde30f85590ded1a7640187f30d3925ce3348972965f36f45974b85970233ba5c1cbfb04b52476485891d120d2e063128cd095272a4c2fe4b7f874217f412c86f696fb142c7384a938c521bda383c707152517be6d88db3043e17ba510cb2f13d2288215ac2b503da0a3a5bdcaef0ab233ba5bcca0712f12dde68382ec96eb39e41bd8e7a96e732745954b71953638240da8a5f12d52dbe6dd8b2e96db243c2cc82a296d701fc1f1439987322bc25b4c5f10ab52d9e0f981f503952d96499890696c727b4172826296c3375c131423f958208fa5afc55b1989247e0468a428c53156c2ff44e98c5213a237fc91f0dfd2d7637c82310dfd2d6e6c98da495532aa41204b599bea2d5e6dd8b2f1bc12d56136800505b92bbe6628ccf116e33645774b539bea29925a8ca0d14012d3e68182e4969b156c6628cd880e301c433a4b4b95361ec40da8e711d0222ae2fd89748ba317442fe47998f6206d4455879896931f0449e4b1b9cf22c6c73d4b478dc2193c3354a938cce2a4a025c04b015617d2205c2bb04f10a9e0008598805f00d40174183854e102c0c14b45815a0a5c3194b4386a229425a0c519167f14242804b3d8df21bfa384c7070e1207322b5c56b14d12cee2dd850284c333941308ce696731f2431c4b378e36266a3fdc08903a91f8e3fd87e290ff36c443f8db2966b198c3204b33811a232a4cfc8dd133d2cc65138a82958b166c0b147d38fd61f4a4f2caf10489265609e81ca924b092c12348c194e21fcc49248018fd61f523bcc8f30a42189a136cce504da339a399ca73102a1a842a388010cc2075a396c031158916c62d886fe8ddf203c34845ef911a075a18ec72d09d1098e6e3899504c50a4e6e387330ef2279418e88c105261bbc2f78e1692d726544b54321932a0c8225fc7330ef212fa4c8c7790e6626423ccc9950f311bfe6e386fe85b31de439989e505b116a639987790b511e0e6e387828a2b371c28a42e38e660b8a2efcdc70e661de44f285de85e71ccc3bc82f28b631ccc3bc85b08c3f1ccc3bc861e8a8b1ccc3bc854493f71ccc4fd45d18e661de42e849f98e661de44fc49f58e661de44fa43058e660c1212dc73304b5156e3bc855a8a871de439985428e6b1de439a400b8ef2002c65b8ccc8e4f371c3bc873313ca1c9a10bc995042d13a64ca84e8965f371c6e74b2d8ef232d2595c77919652ca66e38dd0964320343504ac5808619ca281ca770a062b1422e4b1f947e232a264ca730cbe26ac26448998ece226218ac7791b8e1ccc17986ff14c60c524bac9950e5e25d258ec559199d2c6e1bd81df080d155e381855695df33c465d85fe87570eac574ca0d00fe29ba134c26915011bce37982e4955305143694aa381d60f62547ca77141e2aa247ac10700cb02640ea403780ca00dc47a46fb8fea1bea531c9e91b3926564ca8a731d8a28fc76349959d8a149c763476d99be13aa138c1450a4e265449442618eda0984536426d84e209b40ea4779995207ac655471d94da334466e877883d71c740f58a6c936706d47384985905e20c40e6496d82ba056440a8a7086c71bc41b1493586fe154230ec4030c39249653889a90c79247e37c891b8dee17f244aca71135202e212ecce504ba339a416ccbb0ab2330c41448218e6629a45fd894f06091ea624e84888eef1a9c0e6476b8af2091a3acc8210e672f4c0578bd483ef331466c81f68bdb27b46d442d5959a072a160c2c105aa17b2381c70d0e1e073237dca6f121e154234cc177108513262648b1b0d3117366d885cd1b651a6e1728cef1a0508c66d882311b651a56057840505450f865338979019e10144c2406187b601841f042e593ca0b922fec9e50bf90bb64f282ec8c5727943ac427593ca09d2179c9e505e516c64f286fa862b279418a456f8b76189a2b1c40314dd153633186dc8a5729d4213848a88e7149c500443d82861152131cd911b5617843ae8dd10ed637943c28df914fa38343d88a9b04c61e62216ccf309d6189448f43ab8b76283c114437b8b8e25c40ea4341885a29d218bc595151d0bae1c085210d450b4e51e85e3119508ce24e85ce833b29b40ce8af31235069e41881a68443324c3818c94843f36c444a8db283ef156467741af8d0229aa0cfc49d0c69046e4b8811a832b05b40cf8650831323740c488d0830714342a6411d9062166c438411994e61a6c59186a28217243c413890681df1c1452240c191ba062446740bf941a292a04fc6a915d2194204eca670002030405f80a3075a29ac4908a7509ca13dc2778a6f013a1a0458a811912062444485809f06821eb443087bb0f9203bc4858911093a27f41438a710ca619440b686e70d6215bc34a846d15ae175c46740ef862e010453886530b721b8437286e70d6215bc2368ad7119e175c445409f93ca0eb45378aef000202fc0518ded14d6046404e8921120629a44a78bfb013e3624640846905a613dc6548cb50e662f541758c6d126a32cc66487370be2156c6628cdf09d6)))) (q (q (q (ReplayFast.packedGroup 6 0xd24533890f1b1210141c086231bda39545388bf712f20e2c081810101fa03fc0908bef0b562dd45398e670a3220345778bfd11a52ffe112845c97fb2d3c2b2826296772cec1514a47948e39e259dc0c105660e0425b8a7114ce29a402880af0c22183c0c1804b16762ff420288f717f214cc247817306922fcc5fb812107152ff6490890697f3146428b8a6d17e229ca5fbc80f0142232c0e5808d17eb07d40364b7994ce0d2c1c88b7897e7299c1ac849316f12fc65c28bc8967729a453384b714e22f8406082b305f2123c1aa835912f2040c08089850c922fbc5398b85103a29b459d857e97df147428b85aa87ef184430783f6959301e45644bed9d12098c5f68b4e839f0a740e7484994e221244e18a71109228642bf4bed905a31b42794beb83e607d419f4be78552031a5f2c2a90c2d2f8e16883b497bf29b429081430bd12f6653888a106fa193c31a4aed8a4210f24efca6d0a42277a4cbc7ad0e061e7222ac0eb01861152414ccc310522d3a0c1c4970305196e1ac897889e717dc2348b7286f7375c5b78af8839f073c16f40c181820294533842714e629c45d88a6d14d2014427a843509e6026c5cd85f50b2d0b0e15480c4816729a42d780b2826714f405682c28183196c06080af0c22183c0998bdb14e104ce1998a6714d20be425b8a6d058e169c099892114e228341bd82f9079a170c57f437b8fae10bc25d80b901d6203c1bd811b06a200ec0c488dd0b2225e22d7c0c301c60e2a2d3ca6901fa2bb2060ca670cb62f640608a710e3622dc4a68aea818329a449f805114da07a406080fd049e022451480f311be24cc2d340c1896e29b449088fd018203ac2178bbf14e1030625b8a69066624fc0998bdf14da29c4060852114e602fc39287230bcd03061998a69015224fc53681e90afa0754192800300762484481840506ca12745f183331462265c06088dd0b5e22325f1c4bb01422232099ca6d03d20be4126857d10f214842668a73026629c45918a0d01760a242bf8be1938e123a5efca6900a20d440ea827900760c9c202897897b3243c151465b97b21844307865b14e22f6e38d87d7116d196e533861109e2137c2778a6914da21b45cd800700962f740e58001158e29c2321c65b0c852f66534893f14e22f6c5ec8a7097b72f6c38d88b7129a2baa5eec4bb173602840e54bdb94e60ccc27884df096e29b4436857d085e12ec0a1800701d602841ba81d5039605e4396809b14cd2f6605f87250e46179a593c6890a65223625b89cb0a661ebe0b981ca858705dc161898e8ebf155459384fa81ef29a407e80f6851b0a343d7421f9b3a1d943af8db11b66087c6d4888d13da0b74111ccef05d9081610282110845081e111820708452f463ac8bd0896312c453a482194ce2fa44104bd79b7e1e0a5eac91b0c4a2e9a5e9c61b1b112f462fb8b72832305540c84bc19782383257cce55165a37e43c98a7d15f12f3e2f188d48deb0df437a844c8eaf29dc3eb875685c30b74001826c842f085c1704b6395de2d8a58bc8cf162e233232eca6d0f821c1432e4bb584d2246a5c0c6f317020b9245dc2ed0621221e704831e90ef29046d4476788022bc236ac1ff0da91976536865d0ece221a1e5c3cb1176165443b4af3882e0732464c68d119114362868bb489fb2bcc27e43f7903a0fdc0e64bb1941a2ec25e6cb1515fd0a2e346828b03992f2e4908b150ad21f5c3e981cc8517166c3e0828a979318443078599103a1fac52a4bc7815e2b845344b218e0a226439c431394e628c459042e985d20c4a5e2ca730cd201725e1c80302312e964178ba513092f065dd8df8977f20c44178ac6916f2834150488789fa2bcc44346ed916e2d3a375c6eb0dda2a0a4cfcb17133d2b7656e845c977b096c2f84bbb9b7e2cb25dccded0e012ede287807f04592ed62848a06967f145c59f4bb39cba39b474185fb0a5e085c17084e90be639fc72a872a975b105c5d6454d8c1e1664346854c9763250c4d04baf9242042a02eca73147a203408c4047808e01725bdccbb198617e45bd4bad903216625d5cdfb1c192ea63078908974f32ec2a2891b163a27e25d2c59914fd0e7e46e88d087332bc41cf8398974705042984b71804202242bd427394da0b1c1ba426999ca339c13982688b5316a42fd4b618f7e1f0c10b82e1063a17ec7408b299cf2046c73d4af99bc22dc2566c32916c11c7e0098015159918ae0a9871f15f10c0e008800f06050c46315831084eb09d4188475b8c561d6a17dc2750eb5085e10b82fa85d3085c174478396521e0a5cfcb291bcd2cb65948de485030a0459642ed9a120bb2595cc9f16552d1e5cf8a6c8fdb125c3f640cb8552032a5a0cb4714d52a2e5a08a76917f22fc53a4a1f8022287a3abc75714ed204600f88108e0f251c383402f815600ba33fc67f15151abe07386ae970b1c5c4a38667103d04b6073812c91eb2e1457746f780ce23d20fbc1f715dd17f637b85fc9213243c484440b94d2281c2058a80974329b438c85e30f8212425cfccd10e3a07dc5b1cd071a060bb45b14b9d83ea01cc1144b9b80e61b525ccce0d1bda37e2059c35104f101de03b80b280e3021403849f993f217f25b8ce0d1bea2dc25b0cded16c12d2e53e8e0d169522ae2b98ac71d023acc4554b9787022cca4b9ca6d147a1f044b940578bd2) (ReplayFast.packedGroup 6 0x29a4533894f17d2081c6648c6d1322331466f84eb00161cdc5bb831109da38541ca86231bda0f146eb80a31caa2d94193860f175e21744c28d8903ba27b40e58761007e14543c28a7d068e2ebc6c48e15081e24cc3118ded14e215245c288dd06ed0c0605183b103960ee409f830108aa0aaa26eca691c2a2fec12d87310502002c533894f17d2081c6648737026633ec02586231bda02cc1e28dd71caa29c40608eb309ba29a420780b30182109c051888d0092109c5338183053e22341aa8bf303ea131a26eca731cce15cc5d788191b123a2426e82fb0b2e31b40ed8991168e2e144c28599053513767448a6703063854207825b0e620a04005894f17d2081c6648737026633ec0518eb3096e31b44c88cc519be13ac5bb8311111a123c4f6826303ea01241aa8bf3169e2a2c57744c7884e2cfa1e9c45f08150dee5348a6d148614a407f8578868f29b41638bde81670ccc05941d183a2131a103c4f318d904860578599170a0d1a059c3950242188c6f6853d19f6385456f8a7117f6096c3988281001629a402880c11d6612dc5338be9129e012c05981210a7a081c1b240b394da33442ac81e9058e2e6c3a08baf1242362417d80b314da156412d87310502002c668874105f60b1c0f4894f072a39545388eb3002e0bd45ee8dd70ae63a2463684f31322332438e81f716ee2d3c4f68d910ec2178428a8b2d0f0a2be46fc8a7d16de38343008a9b123606d42ff87b719761f0c10b831d0bf63a047388e670a42277c10c84228167205c0e580e700d207740b9812318da1a040e184f313221ba4664871d03ee2ddc5a789ed1b221d842f0878306f629a41638051015e1664059881907a50dee48188fd080a20c44178e890916265c24e8359197619442ff82a91236185c300807f06f50f4e1c184ba86cb0a6c53d87c110a9081e538860f040e2e144c28bf0840f048430780af14d2299c025894f17d20e543118ded0a7a33ec70a853515be14dc72a8a7117f6096c3988281001601440608eb3096e29cc734836511f62ebc4c2885d1b120774744854918da237427989911992331439b8cdf09d60bec5bb89ed0ec2081c1e982f5039607d40368b970845081e6eb85150f0a29f41bb85af068e0e2c05081cb040e07d40388b4f1b2217845968df91c1a2a6c0da8e7116c10dde7348a731caa29c41c1840d0976066c57787b1169e1f0c6c882170bc216a418e419b8336299a1b2ca730242183c30880af14d2299c025894f17d20e543118ded0a7a33ec70a853515be14dc72a8a7117f6096c3988281001601440608eb3096e2ebc490891d1b12241c48884050c6a04844908907080a24445d78d89123a29cc3078611015e29a4533804b129e2fa41ca86231bda14f467d8e150a6a2b7c29b8e5514e22fec12d87310502002c0608eb3096e0e0c20683770976333c63684f3132233246628aef0e6e33742758b4f05f62ddc6c889ed0bc21d843c1878514fa1aac2cc89691072077432486bb01d60bc4229844f039613741c08517028a01cc0368bf3011a036c1b288cf0c32167437888db0f721f143be863e8d7704840608eb30a6e14d470a8921120e29a42068baf1b1214f467d8adf070612ec6678bfb04b61cc4140837718da13cc6648cdd17d2299c4a78991198a13ac5bb89ed15de2d3c6c885e11caa188c6f6800b0e6e0bec1ca87610f061e1453e86ab0b3207743088969080a02bc02587991242241c2028baf1cd229cc3078a670c4637b470a85350a6e3954538800105ea166441c8dd70c922cb46fc8e0d153606d473887bf12fe271c1b28e8900761aea4bfc921120e10140578a7100f2006c00f8b751d020d2c4ba4799839607d4039806d01b616744cd46358b5e0d1c1c5880f014231b42a484f31322237446d88df1142332466282070e6e337c2758b4f05f62ddc6c889ed0bc21d843c1878514fa1e64355859912d220e40ee863512fe2fda31ac0a114e6299c0258a7105f20774342864917ee072c03c8635070207d403881390236172a4bfc9bf14762a0c4bbc1870f721e8a3ccc10308491df64df8a828d5724847348a7314ce188c6f68e5514e220142a48e8911ba15945968df91c1a2a6c0da8e710f7e1f0c10b831d0bf63a040cdce791cf6066c355811a8d771f0c10b831d0bf63a040cd8b750d570a745e3434b9d1217ea03cca6706a225e4378803b0c7e075403c80ca840f2bbc5bd81e9173614841038816868f29cc533853515be14dc1a3834b16f225e428b83510272117c2e54321934a1eac3be8781103e25fc4bb88d30c721132134c3a5176904865348121014a10d42138a7314ce012c04d859703ea2e6c0368a6d011a28f4490880d119504861998a6714d204cc67d894f17d203045fd825b0e620a0400584b718da13cc4c88cc9198a1cdc66f84eb16ee0c4459d890f1b1227b4090848e84131aac35d8b0f14d904861ca876114ce243c6c484050096060c3118ded1c2a04cc67d82b31caa29c40288eb3096e0d241ac849312423a24299817317fa026c05082f50716375c090840d0a2a09a43c28a7d041207a41cb85030a3212ec73387a50ae60a741318617169e08945bd420994ce0acc72a8eb3199e2bbc5a78d910bc22cb46fc8e0d153606d43cc832117de396c14e8a5f0c2e38246fa8de116de180448d85ff197608245ff4bfd86b2)) (q (ReplayFast.packedGroup 6 0xee450f8dd716ce220a131ca73084e012c25b8a6d03d21074163814304e60c2418589df102e15e4105820f00761f3a004c921120e002429a853714d2183c538861117b63acc5398e1517f6096c39882810016253c5f4820719921cdc213813319f6012c3118ded0092098c46e88df0cb207742418dd71d1231b44c88cc519be13ac5bb8311084a2d3c26e8baf1b11196630789848b530b3417344dd9cd2395453889ed07720ddc0018992884b03bc5bd4377872a1d847348a731caa29c46c885e10f061e1453e83b916ea066c1bb80fd071e100421244838a1e01fc241426390ba1522004ca690c1e29c43088bdb1d6629cc70a8bfb04b61cc4140800b129e2fa41038cc90e6e109c734813319f6012c3118ded1caa012425b818317c22c9c6368991198a337c2758b77062216a446e88d911b6235c46f865903ba192438b811b1d1214cc0758b4f1482209c6c482631cd229cc72a8a71080610046eb83b91cf6291c0cd81950012061a131c9b10996098c56684dc8cb3183c4c245a990ba152226ec5a91bad132e5ba84dd05522f1a075ca73084e2bbc5bd80eb0f5a0ab2241c40306520f8a08dc8d911ba183c538861117b602bc53981dd0c921c5c2e7881f032a051432c82a90f5a0df45e380030236113c228880f06120c2c0ea8b67039601cc24184cb14150e061c08517119e023405945bf916622bc05c44819472061a193c435111907965388a77141a0aec5368a69058e0144487834d14e6050c3fa84b71182203c1858309146e166424a81cd064e27840ed856b0b9604840468089038616fc08d809709020d440f286ba91830aec5368a7314ee2bd436487790aaa1c943eb430d861a0e0446947af97be25f44c08b328f33156439882811976331c66e8cf316ee27b4759800b0e6e0bec25b89cb0a662fb40b988831bad1df649084108eaf1eb432986508e0f29c432789ab0b9d1bf651e837d171e1a7237dc5c90e711b7e2e48b208d77026c13c46ab942a236c37d46358a3e103c17345af92721b7a075c75109761d3c07545a98a1e2daa1dac2a90769137673d8b1b12aa05b2263c6e50cd5130e0c386a889070acc5cb8bf4826b04d4221c30903a90ece4078452873f29c440a866d1182130a1bdc98d0b560daa024c33300910dc62bc8ac903a90c8e2d5848a860329c44e28649129a110a024c68100910aee53b871b155d0aae53981430b9503ae40788ca8093012453340c381d6030a052c2c706e1012602480a5069a29c2110c6fd04422672052c2bb009229dc539814314d20b1c02582ab0682029426389af14e2022c50685b70ef217a2155c921096e0be402482bb060229dc534804b14e2283424182af11fa13741558a771206101453884b714d2012c506848306b20c8c391872502250c8e1638a770aaa15d443c861700e60dea155c48b02e6048404d808b17360c8c1d98be305550dee1078816855f29dc5388a0d14d20b1c0288a73028602bc308860f0b4e1d5c3eb80b909f61de424a892906f60abc490811b011a0e7a26eca7714e2283405086c90aaa1c8c3928984898f029455542b7856e2492241ca7703d616dc2aa80a10d91030e061867088ab297c5ac8e0887a72d3c1dccd910bc236ac596875d1bf21e0c3ca8b4a876b2b441f5434d890629da180c0eb01860b4217fca8115e20a7411642fd812a089a168ca730286113a15dc04914ee29b451a871b0aaa283453842ad82ee1e8a137ca7117c228743298ad484d7183c53f41d1930a0a6a090c1790f5d03e624e848a818309bc13581d4816729a45038a8105762942024c3330c4602cc1e280a31caa29c45348051018212dc5338133060216bc15582ff05a20bf41da81d109b613b41d88049007e0dec09084b714d2014418085af14ce02cc1e280a305560b441da80c114e2395431182ff05fa07441d88049007e03e41a8810309b613b41bd853515be14dc0998139069a172c5c288190771048653982ad071620640908364869b11641e941d1896e29a402885af17f6096c39882810016299c4a78be9040e332439b813319f6012c6f68dd701463acc1a68a67030629a402884b7076207d4024803f098e15ac07c82cd0576040c1a8840b131a16ac0e8434d94e6399c156857307160d341a48e891b12123c63682fb0b2e264401f8e15198a15ac66f84eb058e2d8a0e8c45903a10c065fd825b0e620a040058a6914ce253c5f4820719921cdc0998cfb00960e543118ded01660f146eb8e5514e20304759840f081a385426e8adf0a6a136c276830114e6399c2b98e8918da26446628cdf09d62ddc188845503b62ebc40c8d89107227b43b085150f0a29f43d887c3042e0c742fd8e811ce206d454d8e0d1bf22cb42f08d91169e07dc5bd8cd10e0e0ee222ac0a314e212dc0e581dd02e6122c24988190b320d9453682c7027a27921dcc59906c904de09b8248860302cc26e84ed09b614d456f8a6914ce04cc67d804b129e2fa41e28dd714e22fec0608eb3096e3a24636899107720c040ed8049007e0e0c22a80eb15da114c5368b8506ca26145e44455870639545348e150c4637b45fd825b0e620a0453382071992331466f84eb00161cdc0998cfb16ee0c441ca890f1b1227b43b085150f0a29f4202840f14e201441bd836511f22fc4584837706a2077c529897887732fec12d87310502) (ReplayFast.packedGroup 6 0x73c406860b1d12124c094808d17be15ac733840d07722bc475984df148504a653885730c4637b472a88cb07ae3acc1dc8e670f5e261c05c40b38a6a14dc5348a6d058e07a4028877d011a15ac08d840d06f604a412582b70166290c09e809b09b60c320d2ca6900f229b416381e900a212dc102808d0ad6046c206840f034a0a74080824b05be0adc0d48532840b01e45fd825b0e620a0463684f319921c745368559001633443a08a69026633ec5bb8311033e066c53880090ae6253c3118ded072a395425b877d1c2a14ec4818d890aca227c5f489ed04de26443b08cbb105a14542ff8b4f0f0a246c6c88a7d0c0217845b78b2d1bc237e46fa8e0d1c122a6c52f81b51cb61edc739881910623a2445541d38a6a060a0e7ca6d058e07a40e7419f833629a403c8a6d058e00240288a71009212dc05788fb11f2074c29b8adf0a6a067c046856b0a52046c102840d0202041405985ab131a07e41e4880d0c16234c4e283f7106a20ec51c8a270c9219ec0c3863e833f074c56f800914d2183c5388611103a066c47d807914da012c25b877d11ba236446d88d7040a022c1078a6900f229b4102808b03a614d456f85370012183c5388611103a0b1c05785a7033623ec0f4804b00a201240ee81cb033e0e441c7832504c629b40f4832506de081c2be42638afa1464205419f8d0a29c40cf849d138a182a107c59900021fac20c8121102e28e424580e71092127411986810f560652103c4db0d2108160e9853515be14dc0048a690c1e29c4308881d033623ec057807914da0b1c0288049096e15ac294811b081a04044c685ab101a182c1e489c507ee067a0e9c00914d2183c5388611103a066c47c88fb015e01e453682c703d2012c0288049096e060c0e9808d0ad614a4206840f0202041408d80b3131a16ac0d281f9101a182c2cb89c507ee20d441d871f0d0a19240cf867b0c7e1aac24088d283a712dc534804b001201e40cd88fb03a6183c5388611103a29b416381e9084e050c13987af17c2173c0738649054e205a0e9ce670c1e29c4308881d015e29b416381e919a204cc67d8bfb04b60144024877d11be074c2cb808b173615ac29484e1081e2464080857b04860e34128880d0fda182c4e283f70d0a067a0e9ce150c1e29c4308881d11f615cc3118ded1caa12dc5938be1033e16642b087eb1012362413783d70f31046e53681e90a32046a0d2c5ab091d067e383837d11ae236c53886490b9e05b44d287b309020c820cdc1d300f229b42ac8bfb04b61cc4140800b19a21d0453482c714e200242b9813319f6253c02586231bda012405786111792169c5f4815303ba192456382071d66332438e8b770622066c53682c703d201242908bdf15ca02344908907064a10443d7890f0c16227c450819e8337399c10285351c2a066c046877d11be120c6eb81a51242241a102ca7114d200245e486490d0a183c308881d00f229b402584b70306066c046808b0efa165c46e88d911b6235c5f085cf134a06543d987ab030e0e1c51c832083a7248447e41cf87220e4c1c683250af215f428c851f131a281c0e741a59caa243c6c48c6d13da26440fb8e8907a5066e0578a6914da0b1c0f48051009215ac2948933113a10342078101120e243c1bd8bf9023709441214079924201e2075c013002e0c9a03cc079001229c45c2880d05a6261447e407994e200245c2860f130a2fc2004ca690266012c0288a71096e29cc213800900f229b40f4841d085e0b1c290814304e6203c184830b17be277c2be81210396205c490808d0af2094c128820f06a2070c073868111a2232c00186e903a623741be869f0cee119c365846f10aa1e7c1dd89f114c2081420183b080f329a4004813306c900263408a690c22183c538819b1d1201e429a853704c600244878d89026633ec5fd825b0e620a044a78be9040e33240248c6d1322331466f84eb16ee27b4005873705f610144d888f717b63acc5398e15084e37b40d28a690c22183c5388e8900f214d429b82630012243c6c4813319f62fec12d87310502253c5f48207199201246368991198a337c2758b7713da002c39b82fb080a26c447b8bdb1d6629cc70a84270c4637b40ee8649084a2d3c0758549101e3624534813319f62fec12d87310502253c5f48207199231b44c88cc519be13ac5bb89ed00161cdc17d89b11d6629c45398e15015e109c734804b00a237b472a84b706ee3acc0578ded1caa29c41c8838f02360e041dc8dd70a1e0cc41948b6708450dde1c5860b06c2103424e84930de2046c1c0863f0772114c5848dd70b0201fc06541a58b3206942a480eb084a2d3a075c90f1b12188c075419b94d2098c00488f90c1e29c40cd87d31071066e5348263001223e4538819b14d2098c53886490e2e2b6a0cdc7d30b31046e58d8155033503ae46e88df0aca0dda03cca6904c600244878d89026633ec5fd825b0e620a044a78be9040e33240248c6d1322331466f84eb16ee27b4005873705f610144d888f70c1e29c43088bdb14e638542138e690096188c6f68e55096e2f84593807909963a24299817309ba2d3c5bd870501d501e625b8a73084e2c9c5388be114d2098c004840511ee23e40258659015e29cc53886490e2e046c2e7881f0a920514407844f08c6119403c46598fa6166226eceb3159a))) (q (q (ReplayFast.packedGroup 6 0x3e616385a681971eb459b8a5701571eb43888b370fa21f2c121406f895e2a72012ca6b09a6137c278853d14d215ac53482ef037629ac27784d309e2299c03f8441004a11045338a69037613bc26f84f1074629b45cd806f14d20e8c22082ef0376032a037c301039602ac490853a804b248458a840307b60394012871b146a14b404d83c903b61c7c037808d03aa233c4658003100a15740e6883911c100965338351080601fc27784d309be13c429a853715be29b41808b9b0136072c0668697004a00a40208031004e0aa4105821b01ea07542988109082621b41f7841505fe052423a8147094603e22b5c96f012514b651a8b151242077400383f30a92233c40288c28793299c1a8840301362a640e5430189be13c4003806900ce14c2065c0af14ce01fc53584ef09a6137c278853d08060d9c1ed830101ca1f2c1a88a9901961a041b587a287471104533807f14d20bbc53584ef09a614f456f871b07460ccc20183db01ca0d443e08855015e0334065835907921e8a1d1ca350e3612c42568a730d0219a429683a28883299c03f82ef09de134c1c7440b89be2b7c08380dd07da15b45188a58819f0d44535853d000e07540e580310086033c07a82a90815024e34080870126206c15487ad04590c061c783db01ca075400c80590af50bbe18082ee873700ec2bc40ab94ce02ac03f8403037a00d40178a99041611e407e8531010e162a1b5c71b14da13bc26f84f11736072c0038069049e14c2180c39b162a1252177c39b14d20c0422082a914ce29ac18084ef06d615ac0ed80750daa20e453682ef15d515ae0dd81cb12de06f2220c53d0c5d102e59b8a6c8737201441786a7115e10ea1b5ca6b0a7a0c0442a87cb09a6137c278800700d21a043ce87ad00aa29c445b85e8860329ac307859910720bbe320814503ba29a453381bb09de137c278853d05de2e6c3318a6c85df072c17782a90416259c3d142ef94ce01fc53481bd94ce100c01a8616837729ac27784d309e214f456f80150002005c1cd82f5037629c450681bd002e00440008a6b09de134c278853d0a6a14dc56f87110e4a1c8c38d84951072166453688ff0f3e0cdc154896f0d22282c1168a670732100c241836901ba00ec56541bd90aa2804057860f14ce29a441c87a305521eb44b78a3106f210dc5058a73159e0d420ddc7cb14d60e6c17a80170002005427784df09e214f456f8a670ad629c406a86110c1e16643c4878d14d22b5c1808a01028a1d2c2f4853114da100c1bc808d0112024c34882ef101e127423d88a90afd035653887cb14d60bd4000833705461a44202890f1216244445a8a2f0b7e12740dd882306d603542058a01038a06f454181870f721e7441c84410af515ae5068a7087472cd452687c10b650e6e53382f509de134c03f840307b50e66126824f07320e6c1d181d48a53050c16382488a33184430783cd0b86073202fc05f0701021604485e880df021403744eb941e1f5c50044dd94da132e58a8bda86570cac38f44c381c20752240c2a30c1e07744c2843a88df03bc5364467941e292a12fc81104ae097c540444d8e2207343eb864b11911096020861688171c9439185e687bb1eec3e4844c87af113449a43d3828a25ec30243bb8e3629345ed43b99206229446943b18f5a29aa1c8c07d00c60f8a1c7ca6f0d4a0f721c0ca6f00ce1a941c0438b99861c7466f842c870f29cc4e98bc48703019c02f83dc86ef1d643988c8916e633142a188f5039d0dbe74085fb12e90d9653586810c990d363878456864f399c4be8e68864b15145c0432199a227e2186ca6917f6253c4fd42f394d61a0425284c285cb109c30242df88d229aa169ca770e36285a168c71b0c6d0abe53b8a310c6d0a9e4068b1e84df29dc29e888484c732ec5368cd10ab20bca107c2a3120e081e4178598840b2fa45338a6917f6253c5d341e583d229b40f581f11335073e3ac873119122dcc2f8855b16f632ec2a282e5163a1bca0d4c9dd168906962c485b880130ccc00440918242024204bca77141a025a0cdc8271211025e3eb84fa80e301c40e54091812e02440e1407196ce026c0384199815619ca0c1c16d073d012653b84fb0c4e07ac43c400994ce29a40258a71001229dc506834d057629cc5368143058e01241a0842b0852189c3bc85b7033e072a024ca71001229dc50682bb14da0d34539814314ce29a40258049096e060c0cc8a7114ee283415d8a6d069a0074490819b124200745388a77141a0aec536834d0fea0abc29d419b9362244c4818611055e183c3f5819a8333066453b8a71138a0c0458881e483330664125824f04a209342bc832501c20c24305852505a21bdc3f6419994e229dc50682bb14da0b1c43c86270aaa06644a587250b32179a0cfc32b0bd1066e3eb849509f5060e53b81eb0b6e155418586c8825314543c240b38e3602fa004c00914cd01e624983910c1500260cd885f033e29a403c8a6d058e012c028804900122b7c21984350b2e060c04d808b0a76240c294856b023610140808103081e0dea004c19f00f229b42ac8bfb04b61cc4140800b19a21d0453482c703d229c40048573026633ec4a780510c4637b472a8049034a14dc29a8e150a76240c6c4840517d20bec636899109e607dc664871d05da2d3c4f680b311be159444f88a11452) (ReplayFast.packedGroup 6 0x18653989d30231010e29e8cfb18da0a0c1408a6b00c211a46408c8916e6332401288ef19760e2c5bb82a3121e36244f68be90eb217c42ad8b7b169e36442f0800b0e6e0c446d5875d0f06299c4a7868109de134c26f84f11c2a2b7c6f68b150c460a6c19d87851d1220bc24a88550aea1f045fd820514da334413186010ab22e6c2f58b2f062a001c5cf8de31bf237d47068e091536297c2f2850b008629cc7348ae51ce21efc5d987290e02375c0cc807f037a27bc18081cb0dde37646eb892114ce234c46f8482808702fc53840318e460d5a012c03100c200944e986110c1e0f34535868100861c8c3218665062e24844068a3106fa234a021c59913d61462018c6110c1e00941e6819914dd009602180d3008629bc29e8a67080602ac00380af14d613bc26984df09e201fc1ed83df01ca0094065803114da2cdc06782a901261692012ca6714de183c30884d309e20a2401287d714e1034e5358a6f0c1e184453887d70ca60092065ca6b0002166453880d507f902ae537853d14ce02bc535868109de134c26f84f101fa01ec3e383df0552019c02c8b37048602ac14480250f9627cc3d1404394e614f453584df09e2248402180190042034c07780cb0af229b2069c1df00420064057853d14d6018434084d309be13c458982a9166e29b404485790a6227040a287a3053227c437286e11115010e5398baf060e248429e8a6b14ce183c05786110d0213bc26f84f10a6a14dc56f800706560db45368a710fae06641cd81cb006a0e8c39183fd0cfe051429883b90006007407f80430e5a0df407a847f0892203c1c1847b01a6174c18c87cb082a1e8c20982a90802299c057860f019229a41dd8ae506a10ee60a28a730af2038423884a30ece18821d1c98517950e6e30786110fae29b40008599092a0ff433f81450a620e6c5068a67015e000c01d80ff06fa25e420285910aa20be43f9869103ae203c0c4439b8af20e061788ace86db183c3088bdb14e10cae533860f0c222e6c5368bdb14e10c1e41983370672299c277830700e207745e58a70860f299c27784f1000e0de41958a7083271c443e840ed94ce00ec07f80c8817323d45bd408586ee2d3a030c06114de2b7c53384ef09be13c402580ed0102064c15188a3017229b404286d5039600041838a71017e29cc57a8347101e2e1a05cc06114de03b40c982a3114602e4407836b9242152205cc06114de03b456f8a6b03260a8c45888ad09be1c6c5758a71129a0ff450083d30171064e0c9806114de183c3088bdb14e1064e076808100c229bc56f8a6b14ce012c27784df09e214d429b8a6d0daa02140e58001060e29c45d78192810b29b416384df09e2001c09e808481db03b4000830714e201845378a0d0b2629ac076800115be299c26f84f10a6a14dc0c9836b029e115c0468aeb068e2f34539436b95be29ac29e806114de14dc29a84f109be299c07685930326215458a8001039a1b2c1fe43078e4a1c8c2cc85e68327283419b80010c22183c2cc87d707fa19245008145146229cc2e58605101e0c1c05088b714da21b41d18ae5058e174c0ea839908f6000c30588dd080e08ca076c06114de29c4533804b032613bc26f84f10656072c0ee800710da12045e588f901d90cae0ed8b9b09b9065e04683450e721cec521419395be299c27784f10e360dac5368b9b102d01860cc80610c22183c3eb8a7080c313bc2698a670096100c030800700fe064c030800714ce100c025819913de13bc2698adf032e076c0e5837905ea1a441ed880f12420ee20cbc199032e01845338403033227cc53584d309e214f434381850f3a0aa450586170076102c0ea41978fae29c20c9c3e305ea072c0ed819280c301840c9c19914e22c543eb406194ce01ec201804b14d606644f9893f09e2053c03082a3116a115c0468a71128629cc5758bde80c3076c27784d309be13c4030838f07020bd402c8a430a5a072a06ac19703260352177c92109350a3603f8a668457248423541bb9c16297a0ccca6909e2134c53580d501ce29c4329864909de14d429b8adf033208ac56981bb14d614f427884d301aa039c538865301ae2cda0ddca6d049e0e64003824d049e0944533814706021b5420183e306f20bbc000869116da03741cd8360833301fc53340ed8d06179a06bc2a912de08a206ac02514d1033e07783eb166d0096533802514d613bc26984df09e214f453884030376279c4f8832b00fe035411587ad0196001c1bc8a350a62051455c86810c5e02ac14685990002072c5258a99006a29cc06b80db15ca066418080cf08f20f8c076836c874729b4163887881ab06ec4f884d314e213bc06a824f070222dc53640d589e2299c0dd832b13e2279c53584ef09a6137c29e85350a6e2b7c0038379146a29b4125824d04a20e640a382ef00220bd4348848301ba15e41b380d510a90c0653382f505ee026c0ea835105610bbe1bc8a670806026c0e58a99006a040c1a885ab05ee0db20ddca670806134c0128a7114d613bc278853d029208bc03f83eb0376280450683db07020bd40038031166e29b2018ca67049a00c20ddca6700fe13bc26987250e461c6c4c28a6d049a093c0038bcb028d052638887cc828f299c20183db05ea00c209bc24d026d00c636a83df07b6072c07281d5006227da084c4050545)) (q (ReplayFast.packedGroup 6 0x18fa43dc87b14ed01ee533809b06a201ec54c46219bb21c84310416982d221c21e5c827079522b65108b6e893729d429e849a9157143c282c423000e109c28248a98a7a06a237ccb6f165e298c37c48a787ca075225cc07f14150b9e20784b905cd21ce4398a6e913b29bc4398b668ac7158c1f7489994ea05fc2a944bb94e60c2c25d4875970613ca383c7070cd520de41b884110e9168e03f85a291270ea457e83168b870d5c2cb4587896e00241cd832914dd02d6535814d025627142c385c280ef02d403b488f8a4e28c427c488d982224dc6074771815e1dac3cd45258ee2094c5364039857e12b42078525007121ee213856086df06d41b745a194da14842d04873880618f20f6c1e9068d01b60f6806c833f149c51a819e90bf274c539485b990211a42c0484b87162dda27fc307053d108e27f8adf08452126046847a907f128c2558a80901300640108aca8fdf051429381188b27164c2ff44e38682149c271856a8f531ea453a476190121dda278c4f1082512fe5fd8a6914ce253c25f411d901a274c08e43f5901a0fd23aeca6f075e1fba379c75d0ec2298c6d4469194e628f45e186f28be31d642f8458199122dca227c58114e1052e0a5814f02a61c8c227456f866e1a42116c07f045a2edc2b74033806600ec1b042af92860aba321c7c110b5187619c861c8aa329bc2a889130c8520f63078611040e1aea071ca0f13c2119c5394037806e0d4407183d8906b290c554480b8102202a416c4b1095e1a0436b482395aa29c2408c79111f9200e2cc829a8fff248440288ca8ffb1ff43f287768feb337467947cd911e233a3e3ca7703f615822d7c6810b5d1efe65d85590ba11ebe488890b09491e6620289028f1b20544d1477d8b762ba41ed477989f2042c537476b94d202b4533476787ca1d8e17b83d88ebf28cc536416982d221ea379c1d7113217743b1466f94ee19b42e785bb171a29ba2b0ca770a4213e21c6c4b30719147e0e68561019d0fa670083e91c050e3628f82e6814f29bc031807d00be029a1b4c38d06d118f6537807f0a1e0fba2c0c63d15f619ba130c34114ee0abc13044a78c3e1564379441b849a106a246c4b10919117e41f883d0c7d116653587ad1281099e2c0845908be281a132c985124221c2060c0c104ce030413284a684cf129c13381d48e97231c299472d91262cd2130c81314e5045e130811686df39c43db836e86d30bdc1b44707960a1952378c0af11f91bbe417822a8dab1f0452441178c4a045c536800304ba07522c6c6e50b1a1b62360c5dd11ba2352351ca73147a203435146bb839a20143bb439783d61c441cb46ab94da198c3e0889909f91a96318800308251a7e24e84b109191a1e1be87ff06d519363268a768ce71f5c54744918a4e28d427c419d94da12442ee8a3d0cd2067443181d7102a200c4d14659879a0aba32bc07f01a919363eb8a0f09f5129e25384b51501192e2bc85288c8b09dc1ec46438d260204063458394ce0a5c34b41638b06163c0b1463b90f2232a1c4c611029604ac2f3438586b2185a11fc23f0bd103c61c4838501e1189e52f86219772382a2fdc07f04520eac28786268bd7177446e8a35133e2a522f0ca7715ba13fa2e1ca6b107218fa215ca75085614ca2dfc2c700a2070a269c52109a507fe0fe81ff067d164e3ac82788b172644535458594ce026c57045278a4e28fc53945718ab215c4536436386660d8a177c08d05dd15fe140828318d90fe653788df07f10f5e1eb8a6e8307060c535437b86660dea269c4d314ed0c9619281ce856b227c5ec429185220ad21bbc9f506ed02164fa80848aeb223453a416f909605ba07cc0f914d10b961728a72819f251406740d78f5a035a075c0eb14e901e61998078856f0adc536450793a22ce2218c43103fa278a27cca770a0e13e22b6c91714d915ae4ff8a7686af0ebc1ab40318d1600c227eca6d09fa1b022a5c1e71735104e2098e0089e713cc535452d956229da28dc041018d144e1638a68863f0c7c7048e0b0c463764380450394ee29d43af84fb14e60d042a543ef87de29ba168c2d114ed13c60f0863089bf285450c8a8289bb24e414c44d391e62784592863685a72d9c2db82d28937277429944838ebe29da240ca3111a511fe41982ce88e320e44cb446b94de01fc1ed83df141603941b8444f8cae1914464444194e6114c55a844e882b0be41ed44139c062664453440b927219aa203c0630b490fbe17a83da849303f43e3406794de144c1f78a2a80b3019c02c824888031e7c585879a87d729ac3408a9687a71dac53643c994ee0aec59289ae87771f5c53b43b9941a13ea1cdca7502e610d4242436d9542072a1abc0750da90b4e1698a6c83632484518880d11c906ae0d581b110e50cae5c88e0e863316ec287863a860f271c53842cf94ea127424342c18b76283c281429396e611a45354279990229ac636846916d1098e58184488333128c2558a06828f146c13c808d126628d446540f5852e143c0f889b481ab07c42878a0a81a7238c4748a82819f1fa452a4007800e29a2065c2cf05821612055c40501d9024e2ef87290526010e3118dd8804b29b42bc81d5045e021c29840078a7a29ac27784d309e20094477804314de001c01287250e46179a003c8550c5e1f04154896f14da17ac5058007028d) (ReplayFast.packedGroup 6 0x250c5358a6f14ea12b40e081a314ee148428085bb17c21d2c046898b13062c8c0ff88230fe6075c49c82950cee1f2c1298242856b0d040d08a6b14de29d425681c103462f843a5898b130e260c2c688f906fa29620ffca6b14de261c327837d14b1068e0d18a7483830ccc53a41a1834225144a3859903a106864748317128629dc0f4894314ee29d4474808d14d214f40c08945128e166447d879b0f961d3c0fe879d034226244c5898713062c8c1a083470f9207fc19f8a6714b20a8c4708865036e070436c82b514de0cc4194809b14d6009c2bb433f928629dc53a88e914d214f44a289470b32060447d808d0f361d3c4c189871316262429087c90f3a06841498921068e23f448188d3038206dc43286d9056a143c53743178bc629b215ac8db0dd61bd20ffca7514ee02340ed853d030216643cd81ff095a122c24e874f068e1f2c0fe8a6b14ce00bc49088f70546234c5378317056907f60fe85a083ff1f2c19f87c114da07fc2d048fb960e23a40c08945128e250c53b8a750a7a166442a8a6a83db178c0f68a6c91f329ac5a081610bb523de19488f28eaf1d5c53548d594fa235247ac6bb0e39095e15c82570112090a3e3ca770a7a1f1a195c8b3050239546ec8cd104b61aac2ff871d19b21c645bb88771b222eec6d28df916de1e546f08a7d06562a6c0da896b14be188459e8559123523ce29081e9115523a64c383f491c717c431448d59caa1c847078abb15362352470c92111f923560da8a5f12d50f2e49083ca9193333c314461994da1f0430c45e9811a178c5348a6d057e07ec2f448c784a6193c57148bb94da178c1fa489f90660ccc49081689097003438d879a908729b4668855919b2088a415c711000e193212dc25b16e62cac55f8bbc901322cc6448b2b10b631bc5de47fd94d631b42348bd0867b1cd419e45198bf21aec39b871d0a311eae6e08b2c8f4f37045cf47839b821e0a379ca410de51df65208daa8eb327b4379473193da36aa176ccf105d91c666788b4e8aff15fc66347078afe3322005c57f00150a061408cc68d770a0466445f98502002a2c5c58b0bf117fe2c585fe8d57162c66245f78eb217da343c7590e61096e12d85f6894f1274258848e86ef1ff40e642ad86ee129a0bdc17b055900ce0198a668cb3196453b428b8e321c5c1454615930a1aea2adc70d0d550c961bb83248a87209c5d444f38d021eec3d587a6826305cc09844e5803e2022157c2af14ed0ee61dc8a768837106c53644bf941a1df2124c24914cd108e0af86868747054404b42e394b629ca149c42314ed052e4a6814a84eb02341fa40b984ea02e40fb8a7714d204cc53a4279908e211431f427597d233ec3ac8731050229a45fd82e3129e0a4c1d1827904ea1c145bb86150b16291463740b997d21d6439882811902322414983a3097e185466288bb017232045358c6d08d229a45fd894f0a85033e41580ce84f30e8c13c43f799120b7c5b941f783ee1c4453587590e620a0467d8be9148a0b8c1fb829304f10cf639b84e483ef07dc534427984ea0cf45bb41f784f207dc308860f0fae29c20fbca6b0eb21cc41408c6d09e60e8c3d6871108d2190c668833d06220bb40fb88210ab509e65388a0f0e220a845358bfb04b61cc41408a7514da33441fb870702ee216c13c47078e0e2d1213cc27919921c740fb88ba8e0f29d4538853d151d14665bb827489cb212c13a433d99921c7215dca6b05760a043ac873085f729b466885590e810aee00588c7113e14643ad833d19760bec28c8a750eb6139438382bb14ee283c538433d999e0cf4421489f87ee1d6c2168cc9113d231e66387370eb60e2c3ac84f318d922ce12d8730913f1d642798c6c90871d642798c6c8e0f05dc14b853d0ed6210a272c4e519921c1a30accc90c291c1e25f8615998a1db228cc3a309cb1d642798c6c85f733ec17d83f701de32ea216ca6d19a215643fa441994da333c31287f487ef3344536800b0ab21d021d1c00b19921cda19eccc919ba10b2171ca6917f6253c17143218e0e29aa0d8c80d0901068e0048a6a818336c46d983a1073a0302059c5450165027e04f8a6a801b0034533418b93a60c5a0a4c66507f9043e04e833c819705a40c5403193a60ea414a81d6801b29c44a1880d14ea003451880cb093a248452c8149021e07ac525896112c600c428c410f821e2c540a98aff12c600c2087c10f0b32081c28c83f7041e29bc00087db118e22dc202807f07b21874536836704ee0fcc0e5861303a9032e53880cb017e1c9439183a2819729c44a18a3114de29ac03f860f0c2206c452c8a690292100c28783670196166410385190ffa1f6c30a83d909ca13dc13b83f3004a07544d081e1141625940eb82a902da06ba087cbbf1791032e3248030817718f40e540b397aa0c82006c921001a29bc51881db0c2202cc4838a591192227c08787230a3102ce0068a3103b6184405988fb11f229c453783cd0176283456381a31166032c20c40b3801a29bc0598a70919329644508906801b2484406800d00260ca451880af119602345fa422f813208ba463c6a712c22682461c721157523064e9828a916f143c53787eb14e10af63e582bd10a922ce5378a0d0fd607ba458c3f307b1221653480ad057e169a33cca7706522212098c123026210d433c48af8082))))) (q (q (q (q (ReplayFast.packedGroup 6 0x163c4fe816506821fe419b8b668583175c2e0834c82cf1664200411186fa1fcc2a840bd8b2a02f2065c5c50d860d1448f40bd817a044440c88d514d6194c3d680bd022220340658a6d14d20b1c3688a6d143a1c3c2e286c30c1e2b9c1a2808d102a0baa065c0cb070d05964068a3d0d822054399854710ae198437e41198e761ce2088ca75017a29cc2578427019629b420e842f14d2203c53a842714da050c0d085f3068e09cc046882302420de449088cb137602dc16089ef076d032e53a85f314d605dc07740bd817a059c0b2839714de299c0888a7514d2170c53587ad0ca619542dc849d0d1e214c24680ca822329d453680bd02ce05941cb8a6f14ce29ac3d686530caa16e424e868f14d2012c08885970e3e28f4490880d0abd0446243848d0197203444f40bd872e29d45378a67118e203405e887b14d2170c44786d10d9a046205ec397101a29d45338a6f080629b43828a3d14d2012c06584350b2e0ca403a871f011a02f4466855d0a1e0f7a065ca67072e29ac5368b8514d229d40258a6f0d9e29b451e8705101a24844638a7511020ebc1d6832902420fd4304839b0bc612c44c280cb0c0e0442440c50f08b91b3e53a8a6b06662204077439794ea29cc2f981a114de0e5c53a8a730be605dc53580ef14d90e5e53587ad02f20ca421383970d9e05ea104ca6d0e0a17743b4820891ff28f42f183f491c3183c47045d58baa073247dc6f91bc104465368a3d022123e63888a768fd333443f48a6c91d3104429185d291ab166c57945c38096170a175ca4305d6091a463c71108cd230e4218625044522ee53586bd149d210e5af884285d7051417541c5838a2cc2446cdd91775113e5b787a6882b113c2dd8414903f02bc3b5879c822f12f408b47fb90ee1fea1f8ce0107e2380a195cd9106551fa65af87e88e9b2d7c5c546a194e62394350465582ce059432a432b8efa0caa160c2c110fa1fe2303c74d0e9204622f9ca75084e181a295c4af0a5513a62748e890be51bee4a3881e831b29bc0c686fa91171014483405980b228a243cca6d0af221e2412ca6d00322dc22c6c8250b19212649786388dff362416f8314822f045c37f482386fa2122404ca6d19a2156454948078e3a0e2c0778cba8ff70e545dd46ed8ab220a2365c46916be11a467d86cb01de1bb466887e999b21f562ac869a86df37e43c78e0d14fa2a6c1b746cb997608f22fbc5f714bd11be535846919f631b4365846f04091e5628e85171501069653589c5152e24e40d281d68ef3299c4b7840317cd05a640381688e6301fc49840a5814a29b237ac7cb0f82090a339c67314ed0dc6010801f00320aa43d6837114cd1bae419893311f91b666c887308d97299c534894f17d22fec67d8a6b08d231b410285fd01de3342356c4b108911a4e3408b488cef080c4ee464f911a0c52310c00f0fce047a300cd930c01179e006815102a6179a2fbc8c30c41168628b85090a090bf604c82fc887b12bc21e458d8fd21f522bbca6d0ff60f4a2a0ce79136e39ea220c30b10b631ba214c469177a18a21d3cc6d0bfd0e766408808867f0b7c314432b97761eac5318da481f715e41e9808d0c7502a6534808b00a20d4405480fa84131ab43658208862f194c538430b8bee2dcc5958abf0be1087610e8225018d07b64b881ec856b2484065423d97161a6c38c81ff8ab223220f6ca5f0d4a38220e0cc6d04b5068e63685fe830310a41858950823729cc2568440802729d44a18a77038214dc29a853d128a251c2cc8175002636745348e1511d202347448eb31312261c4c18ded1242046c4a18a77128a251c2cc8a6911d202340c08921106223f20c0c1ed1039046e5c481a3103a060452c853b0546159465d8c8117f6202466188b305020e2c4218d890bda33ec6688cd914da156434d8d911b4a1eac19e87590a2a37e43ca8a6b18da11a442a82050f9627045338be90df2046c125894f1bc229e42d88e5511aa0caa0e0c0131312260c0e08b891039070653488e9128629dc0e081ff03d22e820ffc1ff19f605d465d8735002636745348e1511d2023474489431d6629dc1a08c810afe1cdc49085e31742334421685210ac215645fd8b770a021de45378dd71caa20241888d890c46330c2f6875919b2145434d8d911b4a1eac3c78a7d1bda37e47068a9b036a25ac52f8e091bea37845b78db11b660e841d283a7073a1504165857a83ff004c53a894314ee26244c181f11712262c4c38b23103a22ec53b853d084e158453783f50a7a24840ed8427011a178c2eb8a69057e2a341a385a1047a0de43a58a6b0316231c44541c1811a29dc2f18a6d03d20d1a0bac1ff11d207040ba81810c5e1eb4535425394de287434941ff83fe23a42f181c083ff250c53b8a750a7a23a4534808d068229b429082bf03f6090c10c85008383004c4c48983171220720d1c5e3171220720d0ca75095e0e6a009c01314de068c5368a7511d2251c4a28a6b0012178c46040138382250c0d08a770a1e0d0447481a314da178c40e81d9110629d45358017002612b44a38945066612143a5849b00d6035c2cc8a08838323a40d18a6d128629dc2f1881d03b20cc45b341a3834229d44a18a77034607a443d41a3928629dc0f481a114ea12b41a081c10e9629bc535898b0346062c47482b5103a175c2f183410342) (ReplayFast.packedGroup 6 0x96c636436f9cb60dba20acd9d0eca2f4c3ac431b9c120c6a200c72b1cfd0e8e28587b686e7142c73941b5836a1eda1b7c1b51ce50d966fd8e0e86c737e43c9433b8e6a1d0219ac5f90e6d002e0058736863b3ac43e1427d9d621cba13aceb1063909ce75987c284c33acc39742579d660c72060c08108ad01ee008807a814f1d840e6409f82aa027a02dc3970181015602a805b014d014e0298a6c847f1cc4537421b829e054c3964213847e29b2104c25714d906060c08a7283fb07f4536413183e604c20cbc15d0b1505ee0ac8422829b05341d141778ff6151a0aec30b0d55021616f8084822f039c45740d38eaa1d4c58b40cf8a2a1e3a05ec463137225c408b40b581a62c5a029c08b00a60cb204fc15d0dbd026604c8a6b0f5a194c05a80bd12820d943408589013e1ba435a86bf0d7205dc53587ad0ca602d420b80cf0e0606520bbc19714ea0024537817b02ee29a20bdca750f5a29b438280ef0d2205ec29e85f2832f29dc05d87110c1e21820cac59910c105de53984270976050c25b8357024216fa065c0f903a902f653a809914d61eb432980b5138a248441388e1017625041b286811176111c2c4809f084229cc35f815d095e109c438822b101e073420e855a817729dc388864c813329d405d8a73095e026453b8711141e098427d86c5066a25342cc833b091629ac24e88610d0202f204cc09914da29ac065853d01dd05d6183848a823322941b540cb819602ec2f98a72819702645368a6b02ee03ba04cc0bb14e629a45358099124202ec53587ad02321c14065817a823302ec53984af084e107453481e90a42050c1398531024202dc10c8504813317cc29e80ef03d229cc25784270a42050c070842f058e29ac298805704e6026434081d5008a070c3748757060e14ac1bc82130861032e3a8874f14e6109c257841d101e232a05ec6b90ead02ee53580bb14d202f406587050f5a231c53b81190a7a266a08cca6b0176032c51e804b001229bc20186530f5a0ccc25b88c714ee12143d485870682170c2cb820903b601d408c89a9032a20e453784030fb61cc20b3c5e31195046620a866c819729ac34088c714ee12dc535800914de29b42e183330a6614f4245830706ae012c32987ad0ca2105c35c86e9080216fc2cc813d11e102f605e817701de29aa05eca69009602ec535800914de231c53b817306521a2420186530f5a0ccc53685c306ae048417a87f7017a29ac0048a6f0806231c53b8a6d06ae048417a800102ee1a243d6847906c616e420b86b902cd02f61998a6b096e2f84457837306c102ee5358921023a231c53b80bd01761c3438780cb14de1c145368a6906ae0b1c02584030e061f6c13a40cb930a2f240e840bb8196231c53b80bd0a7a04644908185170a02ec5378403032e29a447081cd02ea20343bb82f90de228f42a488cb011a09f410d42d382ae13c210dc04b0002072c17c8a6f08060b4c45b807f026217041ec821b07e60fb42d2427d94de01d438f83af09a20f6a0cbca3d130a178c1fa4119819602ec4638a77017a29a456f8a6f14da144c025835714da148413e88f2819702ec4638a77017a14f40c28819023229b4290819714da287432987ad0195065e0e680bb02ea194c34286650c8102ee1c38197017509d65378adf0e62136c13e4197832e24845d688fc832f09d46368d89118e29dc05e853d19f618845f4868717f6070435d871d16ee0aec534894f14da33443118e671d123acc2b98e150d5633643ea81971bae37b472a836e84eb02ec51e8b85130a178c1fa40bb94de231c53b8a6914da0d5c05e851300962b7c0f480bb027a047c1098531048e149c13a40bb94de100c19480ba84fb0eb453681e90652205c09e82130489065e4638a77017a14f4310882f14da287432987ad124219543428839041e081c2e2827d114a21540f48523032d19564638a770a7a2eb43ce40bd8caa1b344068921017a274c43846cd918e29dc2f9868902f2109c25781a1101a24844198be10d9a1eb4329816d02ea20344908a1d073e173c4be88e48d9b29bc47b8a6d147a2e144c285e31195195605e880d12421954386870f130a274c4384655817a203449086cd101a248436788c714ee3954636828317d20c2c35d8a69129e2fec355876d1cce3a2475985731b120aec70a8655118e29dc53485c3026620cc3fc83070d02194c3d686510d721e8a32aca6f1bae188c3108cd119b219540998cfa8d9f29b451e8b85130a178c46546cd93a621c232acb770faa37b41b74621970a2e92303c405018d0bee00582fa8baf10d431045c196ce13140e5447197d20c3208cc6530e0a06143d68a1d10322e142cc847110aa171408c86c2867f0cfc48d45b1999e2a4a065c1e90195163e523854115050dbe37985470a2a0dba2afcc6d0ba1151e6ce8877069914966c98da51159140e5e985b0891b339c2928ce4890f008c01085cc82af05540ab85ee872f006400d85cc85d702dc36440bd817a0bac19aca7514ee283c388833509f61b144a68598869b2eec5e9832a85d702f453b8a0f0e2213ec28186c5129a20cc4014161866e2f8205ec0bd03d2058453380bd14d229d4025816594de07cc194889c82c329b4135892114d61eb45348a75017a299c0258161017a29b453585f3050a03ba0b0ca73170a20640e6883902c2)) (q (ReplayFast.packedGroup 6 0x194c04f868114ee29d429e87d5084e1dac32e8607066613fc2a9875702da22bc13d81108c0f1dac53a8a770faa109c29e8a6b14e2194c3d680990d0229b44908625112605b437284b1094e1a7c0b085b9106609ec4ee8041120e01cc303462594de29b453880990cba39545d78d8914d61eb450e8653013e17bc05c8d9d0eca18940ca8a6c8c4b39a43118625199e3204636828310b61c1c3fa84691bae38544c98be90be22d3446185ed1776033c0598bab16ae24b45c9861e8223044449c47d594d629c45368a73032b105c3e0870514de20640ca467b924222e21c9ccd114da247c3ea404781fe00ec1c9804682d705ac33d461f94d22fec4a7861e9263095c33bc78f069615cc734892684570764181859f08ee198c115402f85ae19dc017492f977a1c62492c7ad0e2228d4321860f09d511d60738474898f131c53549238f062cf454d8753136637d43c780431245243e4908827121e241a3e3ca77084e1f1a491c9270c0639f427482168e3f29dc28781f10bc11ab60a286ac8cff18043ef86bb0e3d162633f81cc898f1624263471f8e3e247244ec44f16fe1be21e6c759113906ce3348a3512420e244e9880d11fe062c1e681b2923f0e746408a6b18da11a45de8b4c923b29f42c5491991fe242248bc623175524261c483cc915b010c45648478c021be2295cc6d05061e0c49682df0a5520ee423883b120d1cb62f68177125a14544828a7d072e055c396858a920b1aec53e8b570e3e162a44ec12906562272478c75905be210a25dc3a309751d6e139875b042d162e4d981b50b15238e6ce88771001144e28983fc91ab399c1a6433f906a0cfa464cb57106a246a45dca651159162e3c7827d0b1522b65be87bd063a22b410b425d96ee0972456c27511570d2c72a892682b7375c2928df502b5100672a840086cb37d41b28a9b0bca29941d18b7d0f6d22062f68129110121be43788651209227e12b836f0f1d227646280b291032f04059487195360d364d9878e84bb151c12e834c88471e3c21142e994fa2a6c174400b8afe002a430c1c10e0d215e4a78a6685d326cc0da82e890a739540594269889e0e841344455897a115238cc74d0faa232438c4835890e0e5c1364269889e09a43d448239bda0c7a3c1c8c50dbe188c3c1431f8ea21b7c6fa831e902b024c16f415b9bae056a283c9230a0d06ce0d989a281e30234078411d92420472400cd9d0eda1ddc3fdcbd312591ea66ce8b5b0f5117f66688a6d0bfa1ea212cc76d0eee24b41d083a504b21a6a3f4c51506560b7c3f447df8c0223ea3e1c6230ec106460b481d682b706440ad81ba8a4b367429241919bae29bc5328191037736740dd41ed93661ef4139821704ae1e3c1a58e7b125607b449347b78f1e098421142e98f1e098417447a9889e2f4c37c47a78ea22f4c3a9479396ae2f4c47d47839bb22d5a059ca9b0bca1ec413980b3042d12ee3c7826109751d6e12b8713924e0d2a35dcded0f050b663a681fe82bb25a438940858d0e108435d833502ba1d6c5bb87590a2a0cac04240b393661e3c12b407b864a02cc6c982d8801f007c007807a8a5f3a0c297434b9d060d2a13ece8104f9098674082608f1f3a041a547859cba39b23becd930ef909ce7448272863b3a2418e46039d12180a1b1cbd706c51e0e3c183628a2b14541b1477797ae1e123b6c7830f091da65eb878e8ec31e0c3c7415d82ba1db23afcb5f0ed91be637c87a68ea71be46f1475196de378a3a7c2a9052e1e7228dc51b14cd1bf637e8a76885710ac53a45d7802e175a3a0c31108291cee5bb833d08291ce65018a23140108ae4c2822a8e6f24844c288fc8e13248445e8a6d056a075c40287090ad91cbe28785e08e5b1cb454d4077875e01da0f7ce7b1652254c0f747138e5e0732385c6f5106917f616f85fc8ad729dc4a5856a845708ac0e646c180321b0233fc7130cfd170653b8a130e16170239ac82f10011cce20689d8817b39e473d892b0179097612e869a8e63320418a472f8cc614fa395ca770e5618da396c4f111890cb6046834506591cae59285548087299402186268adb29b42ee87690ad91c7e36f8a9a8dfb1f7c2b046278e42189a36fcb9106c91a663b586988da30b8418a4513828a084a27eccbb14da33442ac8513123503ee07d8a6c860b29b40e689690cc613f211eccbb18da0c2c6618305197608f416f42d3872e0b4a367ca6d19a215643488b928d9b0c54390469199021a42360ca6d057e078c00f80210ebe2ad42bb428b870e1f04009881905160672355cae50d5512365c288c0869b36745bb85ed069a2eec34d848d097907fe11181ff05d91aae3af85cc8d2329ac636846911c514962928de08d131f5c500442b82fa10aa32ac15713250dce72e83728c8f10cc4ee46418f2a22aa281cd9d0a060c52310c1b50f7a15cc73441bb94ca06ec4cc8b5d0e0117e64c282b48b871ffc0e644418d0e11022e0ca77146a15522dfc7070e39162e13a8216832f29a45fd894f032d059e51a816689a328f4268458792f21ed4529455b98da0c2a295c58110510fde47a83f68a2718a416f450b90d2232a217c8d90981019653981430a4210bc070806489a3203449086c08977095c10b44798e9e1d44465444793d6185204cc09914e110c6323849f100a200a211c257042d0ba612b82e88843) (ReplayFast.packedGroup 6 0x29c4339860f0f3a0ec20cec68114d505fe5ad839516ad02ae5be87bd1caa1d6a01cca750926128c247402f807200bc388846714e1027e51a8805056900e6538802f0156284c5398a750072109c53587ad01321a04388865303de29ac329802f14261eb404c86810e2206743e0864302fe027c308860f129620bc3f184eb12721d5414c419d94d629d40178b1514d20afc29081fb084e14f40568681052e2b940d388a9033a02741a881d9151107be53687c10d2605fc04f894b105e1fac3f184730d4e24e40eb880f05321ab444941d9844a10da0d3c1db06ea1f5c0a286dd088e11320cec53d015a0afc4c7817d084e22a41bc8171813a0e02055ca73007229ac53780ab14da29c401787ad0e22190c3088924815700bc5348a7506ae23cc04e88a8807300bc535803914d229cc2e08b1514da0afc5388a6d14261eb43888653012e1b0c2e281e3065900e653a802f14d629a4056868114e61c44537840302e220cc05584ad14e201fc362817f14da221401c80e31026276c24e84970eae1ba402381950b0502ae0b88a6b005e20bc0ce8d9d02e2209c6c48099190231b40178a6b17f62ef414184690b021c1c3af882f14e205fc42181f711e233443888e5514d220c46ec894f1c2a193430782c117d20ab42a38ded0bda24b435d8a7d1bb239a4539872d0caa02aa0ceca6d02fe29c20cac26701e105fe3d687110a9a190a0b8c02f0e222c54470864d14e1046e21d892114d61eb43408279108210c206cc10302020364503879505cd03c65398929023604ec22140ab8f062d5c4828e791cf624ac6fa8a9b08ca1a9445d407594d626fc373866a80a70104553403d96ea02ac0f7402f807a29a402980f114ee0cc4056840314ea29c429e8427066612b401781af053e29ac2a9849b17c213e424b84930f5a0c5c13d8075115e147428b817081e3014c53480ad007a100c53b809914ea14f43e3842714da1c143e080f103b601d4101823909f2023429389210c321ffc2b686630d1a26140e68599034e2b142588041090a09ec06340f1807a014c53a8a77084e14f4078819509621284215817f050a0ca439741958132014c01e8a750f8e29b438287c114e229dc29e842701e206bc0ca8e691bda395405c8bfb073a29ac2348c8110c210646368bbd199e247c4618415127a367470a88930c6206740ec84910ada19ec1e585ef132637646c4888083b329dc53a853d084e080414282d7065212143fb843f0565067649080990f820764181822b0b3e053c0a8860f0bc61b5c2ea8939035613020cac9d3002606720b8ca0701a103c6029803d14ea1f1c536809914ee109c29e883306720cdc4ee82d7090a12442588a6b14da1c142b689210cba1f0434083a9034e1c22029ca7714ea14f4539817103f600f4534835700a601342cb888f06660afc0568195075a0fd4078849a832b09bc53a419194ee0d5c2cb81fb0a7a22a400b8882809b0134181417194da0e1c538405394e6014c20b8a7080a70264534803d14ee29d4029817106ae01fc28788a9075a158a0b8c92114e6274c536865d174225cc33486a3130a23042ee896d032104465358c6d0851014e490820f124229dc53a853d015a00f44528a71070e29b40fd82bf06ae148c14b828f0c8e13e201eca6b14de29c453b8a750a7a181c0fd86810f5a194c01e83330ed60444213852109fe154c280828702da22bc13d837d00a617240b841118222274c539411194de00f43b58a75066629c432987ad0d0229dc29e860703f60444213852109fe154c280828702da22bc13d837d00a617240b8c591043904465398a71007a0264537860714ee29a420b88190b32248432987ad0d0228740fd82bf02221e2c40881d1109e219436182c102e2176c04683450d3a2acc0c5411192421a0414a83a906fa23a452c84a908ee1b6c5138a3910de1b9c1bf40538ed6194c3d6868114de287427f875702da22bc088403d94d22fec4a7826b0132320453a8a77032a109c29e805309621214636828310b61c1c38e860703f605f46f6827b13a639a44e689d719a229bc5d78d890c461dac1db8e5514e2194c3d6868108d228746eb80b91c2a2ef44218219129e2ebc6c489210c461dac53a8e1510660de4483803d17d2101421b82ad005a03f45ba83cc8433129c3ab828702da22bc3718be906fa154415687f3079a24e42a081ad8b920dfc0d6405394d209ac6688a6f175e362449086230c0e29dc53a853d032a109c2908e55013211a45388a1d1bae02e470a8c81129e31b4141885b0e0e1c746f680530f761e443e4881117f60a8c4198bbd17d224444858843055a163c1e68e690026105c26b898510fa1b0c2f48445091d014e04c86070d0206541358a7514ee0afc490876b0a4207ec29e84270a0229bc1db8a710ca61eb41d482970c6608640bf817d151a091402981cb011a051400086c3085e11dc14c859b0dc224e40e6837d0b922ae42c88253043a255c457426b8c0e29dc0ca852114ea14f40fd842714e2194c3d680990d0229bc50e87c1013e1a4c13586250962121413f817b03ae24e458682990cc6174c3aa85c28c4b1a4c3408a6f112605ec0eb419594e2194c3d68a6f143a29dc30381fb14e6105c0ca8819023a203453481cd0e060afc3618171011a0d1455982430a4e0182303ca6b0f5a29bc5388a1d14da))) (q (q (ReplayFast.packedGroup 6 0x7b45378a6d019a29d40f4887a83db399c0f6846f0c0108065378a6d019a29d453981e910f5033605e84ef01c629d446380cd040229ba0cacd9d1b1224b42a38193918a2a6c7348193136639e40ca40e381c600bc0778a6a83df09cc532889f042d06563108194838b29d424284890672165a0b5c8871bda37d20b4ca6504f5038e538802f14d605a40b580e314d905ae0b58a70837320b444b416b838a375c6c4802f017233ec04c8c8118da0a0c53584690b0216fc5bb875902d2188c5fd83930a8e033c6ce892d08de3854734816b1bda06e20c9ce6914e6231454d89b30f7a09cc10b82570f1e0d2c73d892b124e119422a416b94d61a0438888ef0326061438a860f02d50716538816914da00bc0e280e314d507166ce8d89005e33ec04c8c8118da0a0c53584690b0216fc5bb85ed01721d6453a87ad0d0229b45398521084e05a405e8921077e38046f68e15075a0f1c1d783c508de29a4101876d0df2231454d85e5038a00bc5358681017a0f1458a88ef03261cd43078599089a077435881cb0eae0c1c30e41c583de36746c48c6d050629ac23485810b7e2ddc2f686f914da29cc2908e6914ea127414381d9038a1d4a0f7c61d03de072c3f3883302821bf447e853108fa0d9c070857883df02f45368a730a420eb41d78a750c3a182c0e587e702821bf429885350a6e0e620e2cb3d03ca12f20dcc8fb051d05a60b4802f01de29aa0b4ca711b1200bc05c8cfb013232045fd839d0b7e2ddc3ac8921055a105c107880d0a0e04744e988c71bda38546ec8d9d14d631b41c98681062e2ef42a3892d0fd20714387870303de1cdc4c2881d0fca1e240b4849f006211bc14a81b911ca23ec3188a27051e2af419386db094a286c4e1866c838b29ac3d68681101a04744e98417124218bc3e887150c1e081c0f78265103a127c36386b703721d5c4df89c312b607144a442ad9b1200bc05c8cfb013232045fd839d0b7e2ddc3ac8e691bda38546ec8d9d18da0e4c5de8547125a1fa4156871108de23ec36f8a9b0bca0762156cd89005e02e467d809919022fec1ce85bf16ee1d646ec8ded18da2ef43f48d9d072624b42a38e691c2a11bc47d86df153617940ec80bd14da29cc2908e1509ee00bc04c8a6b0d021eb43ce8a6f00fe0d9c6c480b919f632045fd839d0b7e2ddc3ac8dd91bda31b45de87e90726151c6ce892d08de23ec36f8a9b0bca1f443e58a691cd229cc72a89b30b7a209431085cd16ea248a147cbab1536179472a818c84df0dbc137427b8bca2df4137c3a3032909ae53e8a9b04a71ec44d9819584e60652121c921120d08e63c28238844b180c112422b94ca1e3c4938603045502f605e8a6d005e03bc53542398f1e14bc115ce7d044b13a410b41958f1e095c10b40bd94d602f40ca802f14e208763408921175a206447e8831132d080e5fd8c8119f60e4c10c40e38ca603bc3d68819175a105c50e89d3023a20340e687030aae171436183450f9607a404689c104861fbc12340bd817a080c70a8e55005e02646408c6d050629ac23485810e0e201c5fd8bbd032a03bc668891f1186362467d83930db202e43ac83950c46038c6eb832b0ed229f45388e69043237b40c6421988de1802101c19501c60806538802f0e2229ac340819311de061438a860f02d506364628a9b1366069c3de8df504e62d5c10b839702ae095c58d878e817b06543118d89005e02e467d8099190231b41418a6b08d2160407785bf16ee1d646ce85ed01c6375c5fd83930a8e24b43e18cd1031a39a45398a711caa385453e8be908de187c2928bab01790746057809b03ba07420fdc913054507960f28ae4831b29c40ca802f14d6038c477860f03261c443408715030a05ae38884eb14d6194c3eb87c90f5a1a04509873512421ce42c4844d0d621d5c35489bf13860f5c23683dd06fe1fcc0c681d70bb205aa071ca7503f6038c387870d03a1038e5388195175a038a0fdc02f14d6065407187ad0c5e2eb453840e381c629dc4798a7281c707ec53580e3019907ee538802f032a29ac0fd8681082e20642cc811d132d07ee5388a7514e607ec4798a7683f729ac017871111de29d40c2860f11e619ca0cac19514e907b65dd8b570d761b7c174419594d6362401780b919f602646408bfb01de22cc1fb8b770eb229bc0ca81ed1bb2395467d8c8117f603bc45983f716ee36241c98c6d177a0e7470a8ded0fd229f467d8bfb01de22cc1fb8b771b120cac53b846f0fbe07644798e6683ef11bc3ef41ed918e29c20caca6f032a29dc4798a72833b362401780b90eb202645fd80ef19f60e4c19586d91c2a00bc04c8bfb19f603bc1c98e551cd23624640846f0fbe180436f86bb061e07620cac19501c629aa0cac19d019a29ba071c02f0e2223bc0c2860f105629c2066c02f0e2229cc4098a69035e100c14f8a71093a125c53580e30ca61eb40c988ef00fe207c45787cb06ce03342d382e7032906760ce8a71082e07dc3878a6f03da29dc20181ef05f208fa0fbca6b005e29bc0ce81ed14e229dc20b84030d021eb43ce85990fb608fa0f7c11d103a18520f6c711033a119c538419d94ea29cc537819d11e629da05eca9b1366069c310872104e602f421141d99bda395453886df1bea2a6c0d3c1ed136639e431087b6833b06745398a75162a29bc479802f0e22) (ReplayFast.packedGroup 6 0x1eec3e488110f222fec418890303f603bc5f48ae11222242c0768b9305ae1efc2c788c502b62a6c2f28171158e12ec72a836e82e329b40f88e1514e639a415685210d5602e40b881d482fb375c6f68a6f0c4600bc65d8133001615fc2168a6d0ab23344636828310b622441118741025236745d78d890bda0cdc2198921052e07c4056853d1c2a0a442198a6d057e29bc4908ded02661a040f8853d11ba148c0c4892114de29b446e85231bae188c0178cbb0266002c2bf842d0ab23344636828310b62244111874102520cdc219829703e202b429e82ad0d5605f40dc418994e6274c47481b1101a141c52c85010312289c2dd867d0f5e1b6a148c29114de31b4141885b112224846f6868113a60a5401885ef11b206c40dc429194e639a436082ad0a421aac5948bbb118a214c0bec09d02fa0e0449d814506a214c40e2c215086d06e65378baf1b1229bc3118d9d0bda375c5dd88c51c2a2a6c2f28559035a1a445c9417d813a0ff41078381080a0d442c341678d02075c49c859503720a6208ac62b0e361664575410589a200c2063c115018e00bc0f88297176e01fc2878a6b14d229d420180350076165c08288a90af20eb417a856f01ba0f8a082c02f02661a0402081f1052e2edc32b80f5015a29b43e086930e3628d43158ab70ef607540828921000a1dcc0eb89390b2a0ea435785b510a21e1c0b38112822b29d4534802f026629ac34080f5018e07c414b8bb70cae01fc28780ad0a7a045401a80c6822b165c33c87f10322100c00b817d0a4e04545368291070e1a4c0e981c50b3a066424241c580760e1c49080e7115e1abc24e869f059e11fc37281c5117a0d0c33d883f03ae0f640ef88a6818f01fc53480ad052e100c06342d9852e1a62031c3df005a018c4ea42d786562eec41a8b9285a310441d988d085830d04213885f099108ae539842704550ad63a681fe855b29b42908ae4851f12c4299428793ae28ec424428594da14841c0857a842308442bc86f70ec509ee423867e84df2eec3d58a630ff509ae1c5873a847329dc38d8a350e55023e38d8a350472023c533807f005e0a5c32b8a0b0b761552047c08f14d61c6c52687c110aa183c3eb8a708473023c3e0871b04721a3c142879b149a183c3eb8a70847308e4047834114ea1c6c51a826b128629c2135ca73095a14cc5f5872b14e108e651a871b14ea001c3958a70844f0aa411c40d586821f7424c8484811f299c51a871b019a023c14b86570c6d023e047868114d5023e38d80cd00fe28d418c87c10f460aa450582fd010e0b4406a884b04d5021e0478087044d09ae27a84e7125109962cc800116ce18da04cc09914cd097e26684e71415095615482970f41094e12d8c8108d224ba11cc99b14d508ce1708828845f222c063422b85b6114a0ffccbb05be07fa112ccbb11660a041ce838b190229ac6368469177a0b6210ec30b11222d3465d85f101323202104ca110189080e04a822e84031e141a58401044907de1088530833b2eec5ab819c83df1c043d88b7d0e5208e20f6c9b3045506b672a8a711b3a151c4628a9b125a2d5c6fa8a6506de18841398931042d067635d86df04d5061649088270b3220144838841093d060e2c6880282db0b2c1c6416996b605a20b5c17714c62eea0b4c395089d049e1ca8776822314dc259863481df320408840e38c22049a066ca71008e248441d8458817b0b2c1734047808e29c40178a6b14ee1c440c286730c1e23ba023c02f008e03bc53540b9865602e2023c04714e102e649688c516ae2a6c6fa8168808f395453680cd1bda362401780b919f602646408c6d050629ac23485810b7e2ddc3ac80e3072a29d405e8bfb07261b6402385350a6e13b426d8e1502d6188c1018777089e29f44628a9b02da37b4311802f19f602646408c6d050629ac23485810b7e2ddc6c48bfb07261b641ca844f118a2a6c05c87590eee29f45348a75066602f41e083c5078e0efc03c89b1043a29b45398e6913661884139821704ae1e3c73c8e7b16ea099c23082090e66097a0b6cdd716ae06346fa8e6914ca15cc137416b817a011c70a84db09da29d429b8535005e02646408c6d17f62ef467d839301c629a472a8a6d019a37b46c480b9050629ac23485810b7e2ddc3ac8a6f1bb21fa4195819d14fa15cc0fb86df1bea076454d8e67036a07bc2018a6d06663804701899907d20fc41de83ed06f626c40ea82551135011e0178cfb01323204636828314d611a42c085bf16ee36245fd83930db2038c72a8a6d019a37b405c8759072a07b43118777008e362401780b919f602646408c6d050629ac23485810b7e2ddc3ac8ded01c60e545fd83930db239540f686230eee29b40668a751c2a29f4100857302d629d40f4887a82d7399c3d88273042e095c3c789b315362314101844e808f375c19588c5061e011c2b9816b0a0e287453586530f5a1a0453a8333084e004c45f84ff04660a1c0b687570306269c4d286e3035905ae73387b104e6085c12b878f136605ac23787de808f375c0718a6914d6194c01787ad01321a0453a8d89190229cc734842709fe05b43ab846f0dd2180447d804702d62c6c129420194e607a443d41ed805e33ec04c8c8118da0a0c53584690b0216fc5bb8d8917f60e4c36c80e314da033405c8759072a376470a82010ae6)) (q (ReplayFast.packedGroup 6 0x3fc29081e900b22dd4005857f08820e2c3a087d71cd23854282809d0396077430986151006104c2e687eb0ed22cf46ec88230ea2189c6f687830bca07ba04fc5bb054a14c410681c4812b000c34084a3095612c43eb8a6703d214840818af1048a1a4c04f815c80cb0a6c00680af1242241c2028a690ad22c5453381e90a42109c3eb806512420a6c00680af120e101453480cd03d22ebc405818314de1c8c345850f012a051457b8a6a812b112422880e1101e080c1a88a6b093e1674324845e80cb03fc01b805908a203842bc81d5048a06c404a82a105220eaa01bc29b015e2484483840514d215a458a8a67028a00dc39a82fd10061a3457b8a6a806f050409d8a6f0a1e01fc47b8035153200dc07e830106c1000e0f48a6714e224840a184af0a42109c032800714ce2c5453884af0a42109c4198827105e153c1cd8a6b02f223dc5378ac715ea203c052860f14d2132c00140a5800e299c49082d914e202c40018a6880cb241c14d8a69080a02bc00682c700b203fc03280a5011a14a2058c71b08f22152036ca6b03e202cc0ed89850c5629b415f8ad906e900be01780c514d629c405981db130a18ac536852114d2022c15f8512805f29ac53480b1095a031441981f1084e001c44c842b117e00e424b8a67052e00bc0568ae100da299c0568297092e29c450680c5106607c421380070002027408780c90b420be41aa835907c203b408a80d9050901b624d8073086e0404081879501a20354056850909b2036403640d5941614145ce8a8506a20ca40968309025e0cbc1fd83f9084e0a7c3f6851d058a0b9a068c355070902c600384ad018a20cc45f8349069e043c5338007084e02c2062c0d114e202cc0ed873514d207c406284cb10060dd456c8a6a81a329c40038a6b084e13fc340829b01a21e1c5118a2d0e6a090c2cc87af0c921942064c2c50666074c056829703e2109c003809d143e168414f803906aa0d6450380c881a31e5c307861103fd02c614b848f0856126c1a980b10fc1031606282bf14d103160628a6d14e202cc0ed84ca818b09fc0038a71018a29b415f8a68818b283451a871b01aa2802052ca7300920b1c257860501c2203c2bc863a808b025c5ed81e90559000e0228a6d058e012c49081e9008e0034177880d1462250c0be879917be29bc1ab850f0b2e079c0e5881713a604f435082470ace000c105846a808b29ac53682c7000e07a453984af028614842138ae513be03841a8857700760bac10a820d008a1a540624045924229cc0a184af058e0124052813305ca109c40780e1055601142dd850f14de1cd4068871b054a25342cc847910a903462be824501f60d44106803b0f9e1e640684045901e109c0038921058e0264282809d04060d440c78a35028e232c022808d0c9502965398143095e012c1638049079202942be8aad01c215dc192835105610c96537873512422c5424a809701fe183c3cc42eb8a0a02740c741e7813a18f20c7c143095e02940908484809307ac0f48ac103ce29dc1578a7314ce1cac2578a69058e063c30786110fae025c0248a6f0b762ba4201804b0b6e2ab417583ee831f29a404c81e914ee07ac1578a7309a6050c1e482c7042602240468ded095e32ec2ac8cd106761cac5338e6903c633ec0f3892117f622cc140842d16ee0c4470a853b05462c546c4840500961d642db8aad18da0604364825b1b3a203c05080b71122234425f869b0aca13ec195892d0fae145422b818f104208c427e8b570f06395459e8df515360c3c45643198ad6234c2dd8644862f31b410e43079392061a060c3cf11be0db4407836a80bb017451e80c083ef29dc53681e903ee1402181c487072e15da0d9c93d03650bf639a849485db1d143a388ca85d32ab4070405394d607541a881df00a625e2170c49514ed0b6e5d181ca859f281c14e843681ff03fc20f4291852e089a10fca6b08d232046368a6917f62fa44a7832483ff283434441d78bca2df40dcc7bd040106c60f5871b15c906264a58b5082fb20641c48ac682e30a5c508416f94de0ca443941678b460ffa082c0e5047d03be2348a6a818f2e8434640b38166299a060c8ff0cc2199c2fc40b394ea29a4017813314d6031c6eb8a6f08d232ec640857f00160a5c056894f1b3a38546f68921175e188c6c480ef018e29bc5d78d890576188c6f68a7514d200bc0998a6b0d02375c2348cbb190215fc14b81f1015a253c29e8e150f821a4c0bd8387020a109c73480b3199e22a42908c6d00020a0c42d838b022a0edc28080b71caa16ec0b3815503be19ec5f487550be203043a3874d03fe14fc01e83cd064a2fea060c5990d26248434088fd0e6e07ec53d85e315ce03040eb893902de10dc28d8595120102ce53a8a69005e04cc53580c714de1a0429e80ad0f8205ec0828e69070e109c3498baf1b120aec3118ded1bae11a465d857f052e367470a80b314ea29a4017813314d6031c53786810f8205ec0828baf1b120aec3118ded1bae32ec2bf8e150ae217ac22087f51122088c10f8e55025229f40ca8b930d2102ce2f781d712721d942ca8299025220b4331848513ba31b4000828315c2166442d821d0d222ca472a838b05da17b45dd88c501661c6c57540ef94da334421688a90ab231b40008433066e0a0c42d889104461d042f6812902fa) (ReplayFast.packedGroup 6 0x22840f38a6f00962d9c16a4035805e04cc533402f94e229ac533802f14de000c536862b146a009c03f8065005e29bc0138a6701ea07c4287807f052e282c01a8a73150e109c0018a6d146a001c02286810e361dcc534804d09fe100c03140658e361a04014822714d216644a5892100ca29bc013807f000629b43158403015e1a5c28d871b146a16644a58a010f82143c07381bd02ca282c4768351000a24e441e8961064101962fd81bd04c9018e073829700fe146c1e88351000a102a026c02703e229bc287807f052e282c0598403075e018c3ae4045815a29a201ac00314da1f0434081b2805f000c536803514e600bc38d80450f822152022c00314da18ac51a871b0312166201ac003176229b2001c00314e601142f3803514e2003453989d3128604745e682e306260a8c24a895f12b210143178a690552299c5748a6b0c2e1a0442a80410d6219aa022ca67008a1a045354045800629cc5188027001a07a45388943000e29a4026850f008a24cc207840d07aa1bac481840503a629ac0a480650e9e1c9439b4045804e29ac0018a73001a29c4534804d0292001c0b68a3103d2250c39b812b02a21c9457f874f075601141164065845a168c12587a5152200ec17b8578808b009c1258035000629cc006804d00fe29a40f48a7101ce082c2838a31162a0a6c4178a59054612540db8044809b000c5398a7102fa29ba022ca6b128602fc39c879d14de061c0fc807502ce109201bcc6d19022fa40e74035806a29bc0018a7302fa29c201aca6900ee00dc4908034806f02cc538403594ce001c5348077000629cc0d4804d0866100c03f850f002e02740b783370fee0bd440783e311be1202001c003006a29bc47983af013a00dc4ee8007084e12b4242403794d207a401b82ad006a29bc533807f11e602741d7850f000614842138403008a00341b380650042093c00782da808b00d45378a670806000c01388f3075e02740f4850f14d61a0403f8521084e011403587250e461cda035c62f0e9e0ed45db8617037a00ec0e58211028201ac09a8b0080cb03c40ea8107154501161b88a5c806f299c001803514de23cc1d7809d14d212b42908427000e06a45358a69011e1c6c01381e90d021f04148884b0ee22edc11b8235047603845a14035806a18443078045006e2f6c5384037806a29a4308860f015e000c29081e914d6299c2138007006d011601a85990e6a29c201bc723017a29c427f87d70c920ff40ff85cf028a09c4231845b08c214c41258579010603fa01aca69004e00bc0018a6b00121a040148a67129e31b4141885b19022fa42f886cb19f632ec140838b16ee11a4404877d19a20cf437983950ab23854490853b120623f46c489111216180437c8a711caa1f0c53e80350f3613cc5fd87c9062a163c3a88917153606d44178a0d1c2a37b43118bcd1bea39a40f640358e4a1c8c08940298e361f043cd4027819a299a001ca69004e2c54417849514e2000c41381af1b12320453380cd197615fc2ac81e91c2a36744a7806d19f62fec1ce838b16ee00a46ce8027104e362458a882f14e201b467d800314ce033465d8c810afe2fec1ce838b16ee17b439d894f0ab207a470a8623158e2fa4734823d125a00d447983bf14d637b408a8c6d145211a44008cd1055a17f432785cd0bbe024c2958751063e1c9c18d81d6806b009c4138d891b3a2c54417800314e201b45fd8be914ce253c0668cfb047a24b45638e690c4632ec2bf839d07162ddc2f6873b0ab207a470a85211bae151c3b080350f961f046688825055a068c2e6891b16ae2cf45d58721153629942f28b7d0f7a08043948ded0e0100d60018a67019a32ec2bf8027162a20bc24a8a7100da33ec4138bfb073a0e2c39d86231b1236745f4894f047a24b45bb85ed1bae151c3b08ac71cd206bc2ac8e150f3616cc307814b0996011425e8cd116ae068c5d5891b15362cf42f2872114ca2df43de82010e5237b4380402994de376403f8ded14d631b41298be908de151c04285250dbe2a6c2f28029105e1b5431582068053334415686ff0c4e00a41b981b91cd2003417788550e9e1f2c0de81fd11ed00a63808729102a0e5c209402794e229a403282cb05720afc3e5829b001a02bc4908907080a15a458a8a67019a07a429084270fae00d44908569162a1f5c5348065057e1f2c14d80af120e299c0668427000e2ebc4058183122a243453781dd0e461a2c28788f70e721e8c15483b5045e1f640738029004e01d4179828f145a18e201ac03703a603fc04a8a67019a074c00680af03d2148421381dd0e461a2c3d182a9006a040c133845109462bc42868b190a62086c535403592f2027c21b80350a0a01cc04e81ca812b1854401837705f21fac45b8a6f00fe0f645358681012a0aa440d8b3703ca014c12880e107ca20fa04ac07f03a607a42908427176e168c21b857903320382032c921120e0a6c5388065096229ac3408095030a20ec42288370e462bdc32486b306410256533829b14d22484538806514d6074c2b48b150fae02bc0f48521006e025404f80a506ae0dd42658a6e814b000c53380cd03a62fec14d8a691242241c2028a7100ca12ac25182251b3a32ec10f88771b1224b4640894f18da2fa453584690a8a02cc67d889d08de02bc58a8569001a00dc04a8979006a)))) (q (q (q (ReplayFast.packedGroup 6 0x36246ce8cfb19761a1c140810308820e2c5bb85ed04d632043118a711c2a04bc734819908dd079657288090b9a1ea40cb81990ed22cf454d8e6914fa1e9c2b981b5006a04120cccd9d125a395453887a9032e1f0c54d8a7d13661ef4087878f06962dd44938397167a0662081ca6b08d214f467d811b19761a1c1408a6715be048c5348bfb08420e2c5bb826b0a4207640a181e9058e0164025855918da064c4108103175e362431189211caa38546f6854911c6237453e82310272375c2b288f703ba083a097c819170a166409741d9901e203457a41039b3a2ebc6c4892d0bda188c72a8a710a42046c0f48e1519762b944048ded0b9a1ea40cb8b3d11c62a6c3d38a7d006a37d41b781030c4239a42b9810483331e9c01a41979bda23120c9cbe918da299c67d811b19761a6c0cb41059caa0dbc3c781048247048c538412f9242083c406812e82470e1c091412f91fa1cdc53d868311460662093c47905da1e6a091ca67024614f470a812f023629cc6ec8cbb0ab2334419d8cfb1c2a018c5bb874114e215cc0938c6c825f36245388a730ae6046c65d855919a20cec6368283050210b429e8cfb16ee1d045358ded1cce39540978d9d0bda37642a3892d038e064c53e839702ae13c40a4412f88d2334467d821d0d35049e72a811b00c62ddc30d8e671976367418581b910ee04bc5ad82df10122082091c53d175e36246ce8cfb0236018c5bb85ed19761564668833b0e82188c29a85371c2a29ac6f68c6d061606e40938d9d175e362408d8cbb18da0c2c0dc892d00c62ddc2f68cd103b2046c5d78d891b3a018c5bb85ed19a232ec18581b90246063c19f882083b31a441344127824e231454d85ad0323399c5398a711caa15cc0c841d7925a2d5c6fa8a650b5a2df43de8e550e26043a0e7c44f0f0507263bb83630c46223208dc047104e046a0e3cdd91bda14520e2c827053506fe63685f0837329b466886ec836322440d841b7997609b42bc85b0818b078c3c38475018906ce537807f0a1e059450541b1972603bc31441af94d631b4141885b08d232042f8874d0d9d06b65348bfb129e073a04fc09f014215520a3ce151bda188c53382bb0eb2238c4628a9b0b5a367449681471c2a37b43118a6705761d6447185ad14da05a40e981ac828f29c472a8146835b29b40f48a711caa04e42b983a1074a121c1cb81b5059215e408789df11a906a6636830a834f026465d8c6d05060a040ce838a833f026465d8c6d05060a04135819d98da0c2a0ccca3d179d018632f880d135601840098948832b1d9c537405f94de143c267805e83273764097417d94fa05f20c8c7b1032105f63d8817c83230d34087418f889e09bc4968dd9001236720bec871021d05be0e481c712ed005e008801702dd04160be810504f9043e0be810f0639063600183cc82bb1a040ae41018296040207fc0ff14cd049e0938800801f00840074111859604420bfc0030e3d05a60f480031515048e0b487a8823f05fc29240df8132048c08f86130b76037a0c4ca6f05ee0c620c3c86910d61b4a0c1ccbb056905f60be8216809f013c2fa4047808e299a0bec2750006095a0b6c1b114ed023e0478a7682cf000c0fb4029805229da0a5ca3514ed0526001818c828f000c0c941418006076209cc003035902e600180b8826b000c0ca412f80060672055c003015504b60018190824b242453b411580060d92087c00304e5041600182608207000c0d3410190f229da07dc58d14ed03d60cf8a7681e3000c14940e5829629da06fc4e314ed0366001856081ab000c2f040d1800613e2066c2ef14ed03265748a76818b0eac53b40bf8006220a05ec003154902d600182b281631b2453b40a580061402050ca2314ed027e5028a76813b28b453b40958e4a29da049c94314ed02464a68a76810b000c22e40838e4629da039c003076d01b624982cf0b55014e73c8e7b0b8e119407f80530552161a035c28305020e2c43a40658a4e1f32031c68711ea10b42208281013232ea022ca770e4a120a001c00314e900d66f6862316a500be5058406801b1dbc5414003800629a2003c10507bd000e0018a6d0e3600d4538806314ce00bc0018a6d006a00345398427000e248447e84af10661d2c0b881a1009629c42478045080a143c03f832901a208fc1f184cb03b60302031ca6f0996053c575403594ce018c03f803480c7000c3078a6d14de132c5384035805e00345398007006a02741d781210be500d6022803514ce018c0e9806480c7143c00180af080a299c536859d12f201040318a7080cb299c0068a73008a183c01780fd00ca040c08084af084e001c03581250a3a0b3432085a903ea07cc06f830114e612bc09c82630b960284048406b94ce003453980450c1e00bc04c850f00ca1014213800314da1c6c1338a7109960f7c07283510272172c148825e80cb10140018a6d047e132c538406394d6183c2028b150e3628d426587d707b60f7c15282f9037e20f434283fd0c921e8c31f87c50f721d244df80b4808b2c540068a73084e2484533802f000629b40038907041e0a8c419814f03ba02bc3fc8a710fae2f6c02581d300720a9453781650b762ba420183290a0a16841ed851d140e196a006ca67000629b451a800d0bce24641c488ff13420fd452c81cd011a077401782a3080a) (ReplayFast.packedGroup 6 0x29c4051c819103a057200ac015001229aa00aca6b014629a404c8cbb18da0a0c140894f14e200540598cfb1b3a0bd46eb8e550c46243c70a8be91b120c2c1c5826b16ee040c536812f1cd22fec11e892d014a05dc53e8ded0291028e19b84330ff20d246d88d9d06b6362415d8765014602d45388015016633ec17a8dd71caa0bc43118e15034e2ddc2f68bbb019e29f40748cfb034e2ddc70a8623013232ec2908ded035229b4667813902f608ca074c191153637b446240c180fe100c0fa81f306f207a45368ac300962d9c19482f501820f8a06dc50f097102de3118b98814b0cac06740739bda0722031c623019d017616285390a3a0b9a022c0af12f100fe5708a6880632f1c267400f921e36246ce8a7514e2059c67d811b19762fec459828114d2299c4a78be908420e2c5bb85ed04d6203449086230006206441c85730ab238546f6800f006233440dc892d11c600fc293852111ca08847338123046202e42278dd7022a0d5c3a88c6d03ee1cc201fc623023632ec5fd88b3050229d4538816719f629a4533894f17d21084135838b16ee37b440c80031072248440680310372238c6ce890f1b1224b4668800f0bda15cc2ac8e15007e09342e6844f118a2a6c2d68e5503de246c1d3403f8c46046c65d88b305021084135838b16ee37b40dc88e31b3a24b466885ed03d2156470a803f0b26246c3d488c5153616b40c88ae50b9a39540f7403f83d214c45338a430286022c09181f68063049c5c28598801f203449081e914ce006401081df049e022451488df14b2148c2a48a27147215ec52182410f96051401889d30e16062c14c815f0f5e1a744268242800729d4022811b1976053c5f48687050229a45338bfb08420e2c19a815116da362430782a30212076c70a8d9d02d2156447f8cd11122088c3a085ed039a07b467d8a71001e23fc022816903d2183c08481db14d2109c290805d058e040c490834713be02940d08003042a083406d80e90d2d000e3118ded14ce046c0f4800314ce079c67d8427086610d404d8063058e299c07b8e5514e2385408d8cbb17f622cc14081e91b3a0d5c2a5803f1bae13846f681370216188c2e68d8905761d940948a7d03222a6c4628bbb0bda2ddc1c3842c80c7012c2cb40038216012c6c481e719f60b1c70a8bfb197602fc0e58dd7000229c472a80630a4212bc0a18073014a02dc5358c6d033e069c2dd8af5087a0584340825b02522ddc00989ad14fa000c3248599028e134447f8163073d051e57281b9060604e2001c0030cdd018e72a8a710c4637b408d8e1517f632ec636819f034e096c0948b7714fa064454d88c50a8e0e1c0dc405d91fe046c534804502d207a42908ae5084e29c42b98e5503b6053c0a88b6d03da33ec6ce8d8914ce2fec66881cd125a156465d8687050210841c58891044617b419a87411c2a164c031891b03ca1ea42e687c314fa07ba007ce67024607dc6408593061a246c0a3805d1bae15942cb8e03001e06620fbc04b0b2e016a0f7cd9d167a1e9c48b8a9b036a043c3c7803506dd07b60598a70839b046c65d84211122156434d8b9319f6079c2c9416991fe29b2022c045153e29c20b3c16714da02cc0ed881902d22e14535416994ce23040998a6882cf02cc0ed853d01de299c40c8e15023632ec0f38c81121e29a408e8d8906ae07345f48a6b057631b43fe8dd7170a0c3403581af00ba060c4788427028d01766ce811b17f60e7465d8c810afe0e2c234818310ee002c3a081e91c2a29a40318e6714ce243c6c481471bae143c1ab808501660efc311805c828f151c72a8d9d10ee399c49686230f8629f46f6814880c7046c0f48cbb190215fc0058a6701b2375c535846918da0a0c42d838b121e2fa42f881830e82018c533811b14e229ac534894f10322fa463684690ab2320465d8bfb035a051c2e88cd111fe1232031c1ad00c5051e08d8e5503d2243c70a8cbb1902002c2bf8a7114d631b4141885b071611a42f881830e8203646eb85471b1236742f6892d0f8629f42b98525122e2a6c0da80350209018e72a8e150a8e36246ce85ed125a1f0c53e8a710c4637b409a405d88de28a40cc405b94d629cc4068a671242079c538881900b611e42a488ff05da017446b88db10721e8c4e7830680b7046c0f48a671242042c6c48d9d03ce33ec0318b770bda01bc65d8c6d028e299c490810b1b12018c3118ded02d23854185805a828f12140bc81a9017e06e46eb826f028d016e25a8d9d03ce33ec5bb85ed023632ec2ac8cd106761d0472a81d303d206e4448892d11c629f40c88a9b118a113c12e8a7900b6375c14e8bb680df299c490810b1b12079c67d8e151b3a29ac09e85d702e6067c0d38a7116ee17b43048485096212d4037805d14e639543118ded14ce074c0f4816903ce33ec49085591b3a33440b382a70a46023431682b7062e29e434d8259031e07b202ec05d14e507b653e88c5153606420b3c16714d1058e0e6898502c5079e29e82d883cb29c40098521049e077c0f4810314d204bc04485310a0e274c34086f5028a0ea414a80310db612a434e87f3112a222437384de8327367429e8baf1b12046c2ac8193125a040c6408c6d0be211a467d8cbb0d0e0a04220838b16ee17b4135812314d2188c72a8a710a4207a470a81e50a7a046c2ac8193175e)) (q (ReplayFast.packedGroup 6 0xe46c48dd914ea0044533813319f6009c65d804b18da0a0c140830b07162ddc19588c5153629bc0b28017176e2f1c2c2805f03420642029c0bf070d0066010801f003229b41638357132a15da008c01114cd010e3ac86d900e500d65378dd7065602da009cded028d00465358c6d0026004434080ef004e32ec640857f17f60e741c58bbd0306010c02980130022009c65d8c810afe2fec1ce838b01de2ef40c18a6f006a1a0453a894f018e01842ac8cd117d2042a01ac0391b1201b436c82bb0eb200446eb8e150c021be406b87df0dbe2a6c2f2801114de29c470a8035015639a42b983a30209014e72a8e691bae01b401c8d8906560aec3ac8a6f0c46033c70a804d19f602dc54d85e51bda0a5c53a81d314e2063409a8e791cf6017413389b90f6a10dc0298b29010223742c84043802600446eb806d007236240138cbb190215fc5fd839d071603bc5de818306560aec3ac815f14dd004667d8a750a7a29c40088a6d070e05fc1d683af01662774199855280272fec640802714d631b42348205008600e46c4806d14d611a40138c8118da08143008cbb0afe2fec1ce838b16ee1b6437c82bb0eb2035c5f48e1500f229c46408bfb17d229ac6368469004e081401c8d8900da180465d857f073a0e2c5bb86d90df20aec3ac80d70212004c311894f1c2a1a040638559032e2a6c2f280d313a6224c07440d399a2047c53885731c2a39540da8035020901e65398e69016e2a6c2f2813700f2009c0f4855914d61a0453a842700723624036860108d231b44a78c811976385401a87df0ea6375c18a801101b223cc66880d30f820a1c34986811242237446d88d906fa137444986630e862734107816f06fd034e1df87c101a60dac5148187032501e670a8be91cd200e46c4806d0c02009c65d8c810afe0e741c58b770db21be405b8a9b05761d6406b85e5026e1a042348921129e29b466787c100f205540ac81570752137401a8753062a2cf46738d9d0e7a1cfc285407980723624036860108d22fa44a78c81199e29b40138cbb1c2a05ec01a82dd023d010e01c8d8900da18040138cbb190215fc1ce838b16ee1b6437c82bb0eb2035c70a8dd90fbe1b7c54d85e514de01fc00b8c6d14d62fa453881691bda04b403680391b121f7c6fa8469129e009c70a8a650086380470183e907e2239c13b88eb03760454013807f0a1e253c53a803903a636245388cbb0ab2044418a82ff19a201e41c383bd11e504565368ccf022904b672a836f0c4204142b98e69026d047e18a87528213188c01c8d8900da1804234894f14e2009c65d8e151cce0e1c5368cd10ab2065c18a8a9b0bca1e9c084813681d320344e98a71147a19a4268878c818f29c440c80c701d101864e98a710f8228f443180610cf503a65368a7113a60a2a06bc7c3038d034665d8a6d19a215640d8406d94d601b40a440bf94ea109c2f981a102f202fa03bc47114cd01b653a846914d2009c5338be9026632040d68c6c802301dc008404d8ed633ea01cc03914e229ac0718a731242209c34088e10a3e199437d86490a76241c3c0827880732ebc5378a6b051a00e4533801702d229a201cca6901a229c45d78a6f004e143c06b8a69197631b4141828114d60a344e284691bb214845368ccf17f6096c1c5861b01c604b44108e6910ae060c0268baf14de299c2018a71104e29ac07189210a4229b428e85170a1e035c534828d138a00e45378a67080629d40e9851d0a2e109c2878007032a136c378806d053d00e60b3803909b60e3c1ed855d06ba185c1488969100a0daa01cca750666074c213829f007228941af8a07008901366ce804d029203a2026ca6714e21dac02640e9804e32ec636828305020cd412d838b06221bcc5f485ff14ce37b4535846914ea29c470a887702ee01cc08f801d09e22d5458d810b01d1047e67d8a67080629ac3408a711c2a059c31888c51536179409b8a651bea047c48d885904da0d441b3803b0411042e0138cbb0bfe17440a8891a81af05540b140d194d6038c49088270c36009c65d8c6d05060a045d78a6f051a29c44e2868108d229d4213850f1bb238540688ded120e238447e883b0a6e14f429a840517f6299c4108367168233ec0a4810b04b6060c19e86f302c21b943188b1b0252062c4138921175e29bc53a80270a1e03c447e80af14ce241c20283af075a2384071828d14e20aa43bc80d701b606f4124835d0b4a072c1ec81dd00d203740c2851f12a1062e13c80e70512192456981850a3e12b47348e5514fa1ec4087878f13662a6c4628bbb0efa06dc0ca830904550586535832102c216e20b4c68103d607c40f48b6714da1f043d182a90379059e535868103c22d041f5835100820b0a0b1ca6b138a1a040ac84c7034a058607380d682bf018c70a8e5514fa064405b8a9a825b29b45d0812c82bb109c0c8415199f604cc640414f9cd20d32096c12d14e1052667d8c6d17f6096c5358469004e32ec4108718828f1e0c16988c4825b2e1428f401191520044096413796fa1ef4455810e825704ac0a8860f0da9049e2fb811b86de188433b810e801f28f40078a6c822b32ec16f86d08217009c65d828305020e2c12d8bfa8213385401a40f79976113c19f86f881d3047c08a40b59976068c11e892d1192047a052c12916ee02e2001c0030c22) (ReplayFast.packedGroup 6 0x3e53380e101860d04032800f0b7600fc1ec810701ba19c2055c2bd14d502963c9877d02d61b7a03eca6f00fa22c2051c0030785027e001809e8143000c06f409d8006062204dc0030189025e001816c811f000c0474095800608e2014c0030051024e001814a8123000c13d408580061cd453b408380060492040c003123901e6001858a80eb000c3954071800602ea037c0030ce501b6001810080d7000c07d406980060392033c003055d019600183b880c3000c32c405f80060f2202ec0030299016e001809680b3000c3064055800613ea029c0030a59011600180cc8087000c04b403f8006032201cc003077500ce00180b08063000c170402f80060282015c0030139009e00184388033000c04a40178006024a00ac003012100460018a9e801f000c27d400d8006020a003c8f9000729a45358a750022299c0998cfb1bda01b401c8d89004e32ec70a80070c4600246ce80031bae0034636819d05060a041c5826b16ee04a401a8a9b0bca003c6f680070c46000c6eb800d14ea00445338133001200e45388387084e06740138cbb19f631b4141828104d604a470a8d8900da0e2c5bb8d9d03d20b1c0a1852100b207641b588dd165208c405c812f1cd1003e667800f1cd2075c09b815b067e2082007ca71023a2e84051400d8006375c53a801114ce04cc0038009124236743118cfb0072362415d8ded00da29c40138cbb1c2a29b40f482c7001a109c156834702861484636808d01120c0c0ec8283119623443b2828111ba04a42168b2916ee02e40078e68801b004453682c7004e07a40018dd714ea299c0998007001236743118cfb0072362415d8ded00da29c465d8e1514e6399c091857303ee016c04582c1083612f4636876500d60292001ca750022299c099800712421a04538802700fe100c06080031066241c4858911114a00543e083870a92109c257880f100a203447e8599083a00bc37888e1050e18443248bb70a360c1403a87750019005653a801114ce001c0048003066e03040258a6d00320d5c2cb801706f1000e53a8a67000e0044060813300121a040018015005600bc0818a6c805f248450882910c221c5c4b4820f100a0462015c50f14ea00440258a7101aa02f41c3835714d900565338007004e29d401c80110182000c0158403004e143c53a801102661a04272839114da005409581d1007d00ae06d850f01e2100c03f89210d0229c430b80410076075400282f707c6237c0868065093a24e40b04003804e29d4533800700220304201807f0012012c53883ad075e0ca42cb802b14ea004401c8a6700960ca409881dd075e165c00383c50182100c03f813300121a0453882a900060aa453a801114ce012c19483ad000e030420181330d0229c40ef80fd003205ec1c38a111272131435780448007000c53a80090d0229c402085b90d7e1af435c86ef0b321e7a001c361002e29b41c38a11095e02fc09f83670006136c22581d4805700ac00c803100a500ae013850f045201a453a8131078a00e4538801714da0e1c25780bf0066136c09784c2802f064c037400794ea004453381330d0233ec01c804b1b120aec6f6806d004e32ec70a8a6f1bb2005c0b2840318da0a0c140802b072a0ccc25b805100ba333c0038999137a03f43fa8b770656010c4628a9b0bca057401783af065204842ba8175099e00c40c880450552045c262402f94ce29bc201802700fe143c53a80110096059400b807100aa0e3c033808502e60a741f385370645001e5338a6f004e005c53a8011009605940158333096e014402e8a6d080601fc28781330d02001c53a801114ce29bc01c8017009605940158333096e014402e8a6d0f82100c03f850f0d0229c421a813102e603ac0ba848b124200bc020803b06b205840ea823f07b21ad435f86bd000a136c08382770b5e1774168402f880601fc1b4861703aa0d9c0b8400781360ca40e5800701e20e3c33a802f011a0aa402f83671421017e3e087a30a4e29c40ea81e100be157458687ff12d1017e4668867119d0176201807f0a1e29d40088681009629c416383570b2e04840e5881702ea04f407381c30dd20584328804117c900ae0138cbb0072299c53a8011009631b4141828114de100c00b8dd9026633ec6c482bb1bda01b470a8d9d125a0174015805d00da00e46c48d9d125a24840138cbb14ce29d4008804b18da0a0c1408a6f080601fc6ec81330d0233ec4a78ded14e238545f4830b071609ac5bb86d90656035c0a38a9b0bca018450882910c220d9c5fd8969100a0bb466780b500be0ca411f81410fb639a2030c06d007236246ce892d004e32ec5338a750022012c6368283050204cc67d830b04d60e2c5bb86d91bb20cac06b8e1514de37b40a38a9b0bca100c03f81b30c2e173401d8413027100ae536842d058e0d5c5bb812103961d6436c832b0262395406b81470b9a29f454d81390322017c70088f3007600ac1de836080bf01b453a80391b12385409885cd082604e202eca6701fa26640ef8921004e32ec01c8a750022012c6368283050229bc20181651bb204cc3408cfb1bda01b46c48a711c2a0c2c1c5826b16ee04a419588c51536179402e82a900be1f0450887a30c2201144b48041100a16e41b586bf0d7a06ac49c405f94da21b4290819080bb38544cc8ded00da))) (q (q (ReplayFast.packedGroup 6 0x156400580031caa156c448822306221bcc535868109e61d3c5ca8617008200ec2a18d890db2248404f8ae7005600140468457116a0a8a002c213028a006c53580010d02001c53880591cd239546408021000a121c5ba893909ba38542dc800d0efe086200dc3510ef6385415184d504322444523887f0019003e5338dd9002e01fc00c8001190232ec2bf842d19a215640058003000e3954538801b14d229ac340874f18da003c14180ad10b6224411183110de6019c2018a731cd21b0400e89210a7500766c485a5065600740e38b75082638540408a9b1bda231200dca691bb2005c00c8cbb0afe10b466885590016156c448822306221df4379826f038e2fec5338dd917d2253c00b85591976000c0038e5514e20004640801b00ce24842018e691c2a29f400f89210efa09bc36f87df0a76362200fca9b023626cc310810f0f1e39e473d892b05be118c352835114ca1dec67d853b1b121f7c63686cc8037001c538806714e500660038a710c1e016c01c801f14ce00046408017197615646688be917f629a44a78a6f0036156c03b81b10afe10b4448822300160c443798dd91c2a02bc0038e5514e2008c5338a6f002e01fc6ec8559197600046408be90ab601dc0d88a69129e2fec70a80af000e3954538806708060154734801901de0a5c442802d0a3629ac6368b7501361efc4e2877d1b12024200cca71000e019c734801700aa27a465d80010b2637642ac8c810ab601dc0d88e151caa33ec48d877d04de071c53e802502a601ac41e8d8912ba180400c402594ce005c2ac8be9197600045fd8a69129e164c67d891b14e2376470a80031caa32042cc80690d4a37b44628a9b0236299416f8df50f2601ec63640238a8e071c53e85250dbe2a6c08d85f700ce100c73480ff136629ac636862108d2043c281878f005233ea00fc06714e5006e077855e803339ec006401794e2005c308860f00e1005e0e280468007000c02381c5000629c4308860f00dd000e538801f00362dd400380750a4e024c536824d0006299c538800700ea024c293807f004600643e58b070e9e009400b80450a22021c109402594ce29c40038075012629b40118001003229a44a78bfb0f921eec2938859003e006c5ba82df1caa32045398ae503c618bc65d800b0afe024c2168cd103822244111831119f606e4379802f1cd229ac636800f0f661df45f4887f00f63854006400394de0164032805d14e6005409d85990006001c5388a6f00ba019400a859900b239a46eb8cbb0afe10b45368e5512ce2fec0f188b3038233ec6f68b770a3206e4311819b0de636240948035061e1ec4087878f1366385454d400394d22b940018a6a8047299c0008c81197615fc538800700ea024c2168cd114da149c0058859003e006c5ba82df00463954308860f1c2a2fa403b8a6917f6016c01c855b108603444a78dd90a220c443798c6d004a1efc0f1877d19f609bc03d81c7014a29f454d81b5021e019c0a7401994e2001c03a809314da149c00c801714e629a4572800314d50066533825500fe1444505800314d500366f68073039e05f2004ccbb000206ba003ca67006600c453880190072001c0138a6d0ab200046408cbb0afe10b46688a6b18da0a0c42d8891044611a4534894f17f600dc0048d890db20bec18886f3177a003472a8985007e1e5c70a8be919f6003c18a807b01ee1e9c06b86df14fa2a6c08d85f70fa6376201fc019001a261414d40338c220064006898505350026538800914d500a63608b74802729ac3408029001f29ac2348cbb19f606fc404400981c601ac018400383d6078c42a4001800229b402f8a70800329a45338009007e29cc0a18a75095e004c537840300fe012c163800d003207ac4c289210066200c0008805001e29c404e852705d2000c07a403f94ce004c537840300fe0b1c004800d0032009c0f5898501460e240418053014e01142dd82f908360f6452c807d07da0754019ca67002629bc03f8009001a00641b389210225004e004800d003229c44c280851005003e5338143058e009c0f5857707a6025c04580a10395002653a8009009229c2004ca67001229a4163860f0c2202bc0078a7100ea010c0368a6f080603fa004ca6700120aa414b862e801329d45388049015629c403a8a67001229bc201807f001e01b401d861714d10026533803314ea00fc2578a7100b2050c03283410892203c04a8cd11cd201d400481fb1caa367400780990ab232ec6f68623033601246c48a6b18da0aec15e8283042601b402b8281011a0b7c1cb842d08f61d9446e8b29061608740278223009a17b40dc8801031e24b4009830f0f62043c3c789b31c2a2a6a027c0ed14d100ce01f84d314e10026535803f028629d4019808914ce29d40048a6f0066023c01f8143015e1844307804f14d20b1c0308051030216dc2be408980a202240338a708113299c15e800914de023c0c0857d0b6e012c534405189a629c2019ca6714ea0024537807f001e00cc0578367019500ce53382bd14ea0024537840300fe00fc257800f124229a4054804b06a22ab4340874f0162299c534805101f2022451486f101e60fcc42e83830066234a058c1d50076185a01fca7300ce29c2007c03f14ea12bc0a18a7100ce299c26980e1001e0d04201806514dd00fe539806714e1) (ReplayFast.packedGroup 2 0xb5c0318a7d000a02b4360803d00f202dc54d4005800e29c402e8065002a2db46c48e15000229ac2348c6d002e32ec72a8c8119f6004c10c87df17f6029418a8a9b024d000e5338019000e29c400180170011000e007805b081229a45338a71000e01d429380591cd2005c03f8001190232ec2bf842d19a2)) (q (ReplayFast.packedGroup 1 0x32ec005857f085a1564668800714e22fa42ad889104460c44032801500b239a4539805d0022375c72a8a6b00121a4434086f30e9e38545b68d890db2) (ReplayFast.packedGroup 0 0x29c4000805f14d90006538805f162a29a45338019000629bc4a78001002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000080080005000000000000010044020000020100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000080080005000000000000010044020000020100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000080080005000000000000010044020000020100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 77, 86, 90, 100, 156, 158, 175, 187, 207, 210, 215, 219, 234, 250] 0x400040008848000080080005000000000000010044020000020100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)
