import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a3144684d)) (.fork (leaf 0xd619431823) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3945a8a5)) (leaf 0x1b62744d81b))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63dc798e3)) (.fork (leaf 0xf21d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe3dc037e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61bc3686b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x120890)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x18620c21803)) (.fork (leaf 0x15623c45883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea15429845) (leaf 0xff5f725e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a233c48851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb956b236)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xf61cc3583b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf0dda256)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc2782f) (leaf 0x142854))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1a22c448889) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10a60d418)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ca1d434865) (leaf 0x138840))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb155b2b4)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe95cb252)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b435865) (leaf 0x140850))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd159b244)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e27c4888f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x131832)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e636c69853)) (.fork (leaf 0xd219c32829) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e88c)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x87)) (.fork (leaf 0x12622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf95eb25a)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021c434851) (leaf 0x146685508))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdedb624c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c440871)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x110619268)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac31823) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be35c678c7)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc39867) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe6dc6250)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xcd593242)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744888d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1025fd260)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233448851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x128649276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11d80a)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdbdb035e)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xde1ac2784b)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613424)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1b432825) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x14227c4d81f))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43a869) (leaf 0x14a864))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xed5d3254)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d2394718c5)) (.fork (leaf 0xda1942682d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd4da2246)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xea1941a825)) (.fork (leaf 0x19e27c4780f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10760740c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63746d89b)) (.fork (leaf 0x1d21a433849) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x11f88e)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x19224444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x109151) (leaf 0xfc5f13e0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e61dc39853) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe0dba372)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de33c5788f)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1358ba)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 24 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1c61ac33863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfa1d42a835) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1288a0)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61b43584b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x19222424809)) (.fork (leaf 0x15a2744688b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1005f93f0)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234466891)) (.fork (leaf 0xee1a433827) (leaf 0x126645274))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1021f43d86d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12c828)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1de1bc35867) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12581a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbe15c27847)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10c611266)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1b432825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb355f2bc)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x106a0b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xeb5cf252)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1b43584d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd2d9e33a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1422741081d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x105e04406)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21c434867) (leaf 0x13d84a))) (.fork (.fork (leaf 0x102139) (leaf 0xc3d802fe)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x6a054)) (.fork (leaf 0x18624c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfb5ef25c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61dc3a873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdfdb836e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3344e88d)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11161b268)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1b434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee3cc6b8d3)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc33857) (leaf 0x148860))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe7dc8250)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcf597242)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea1541a815)) (.fork (leaf 0x19a2744680d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1035ff260)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc05792f0)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c460881)) (.fork (leaf 0x2022043f861) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf75e725a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d239464869)) (.fork (leaf 0xfe1bc2782f) (leaf 0x145683504))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdcdb2362)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd219c32863)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10e615428)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c66891)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11b806)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xeedd63aa)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe21bc35867) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd65a5348)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1622b41882d)) (.fork (leaf 0x14224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10960b414)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f636c6589b)) (.fork (leaf 0x1d21a432849) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc758730c)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x11e23445883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12f8ae)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xf21d439855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe2dbe37a)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c4e89b)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11462126a)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3344684d)) (.fork (leaf 0xd619c31843) (leaf 0x13683c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1622bc568ab)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21d42a835) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe45c1380)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61b435863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xca58d240)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1322240c809)) (.fork (leaf 0x15a2444688b) (leaf 0x151872))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xffdf825e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xd219c31827) (leaf 0x125643484))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xba56d236)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x102a03) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf1ddc256)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac3384f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd95ab248)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x12e25449883) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10ae0e41a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ca1a432845) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb255d2b8)) (leaf 0x17a2744681d))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea5cd252)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10813f) (leaf 0xd1d9c336)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x105603262)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433849) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc357f23c)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x5702e)) (.fork (leaf 0x18622c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e8ac)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3946686d)) (.fork (leaf 0x1021c428831) (leaf 0x1448d8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdf5b736c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f44087d)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x110e1a268)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca19431845) (leaf 0x1378be))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ba36c668cb)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xe75c7250)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xce595242)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xba1540e815)) (.fork (leaf 0x19a2b44888d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x102dfe260)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbf57723a)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023fc60881)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf5de4258)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x102145) (leaf 0xdc5b1360)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb215c2a853)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10de14426)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ca19422825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb6565234)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e434859) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xee5d5254)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da39471865)) (.fork (leaf 0x10616d) (leaf 0x141852))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd5da4246)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xde19c17827)) (.fork (leaf 0x14224447889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x108e0a264)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1d21c434865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc6d8623e)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x19226444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfcdf23e2)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1e61cc31833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe25bd24e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1be35c4f897)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x113e2026a)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe619c31823) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc5d8b3)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ea1d432855) (leaf 0x14785e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe65c5250)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x121812)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1308b0)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e234466891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13b846))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbd5732e4)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdb5af24a)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2644a893) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10ce12422)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda19422825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021e43b859) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12a8a4)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x123896)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x106e06262)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21a433829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc4d82302)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x72064)) (.fork (leaf 0x13224444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfbdf025c)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1e61d439863) (leaf 0x14968b514))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe05b9370)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2bc4f88f)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x111e1c268)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be3446788f)) (.fork (leaf 0xda1a432825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3cc728e3)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xee1cc2b837) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x129822)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21b43584d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x122894)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e2444788b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x103e00260)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a433865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc157b2f4)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x85)) (.fork (leaf 0x2022043c841) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf85e925a)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021c436869) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdd5b3364)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xde1ac33863)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1348b8)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13a844))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb8569236)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfe1ec3983b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12b8a6)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3b472865)) (.fork (leaf 0xe21bc3582f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x124898)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x720dc1a833)) (.fork (leaf 0x16228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x109e0c416)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc8589310)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12620c09803)) (.fork (leaf 0x15623445883) (leaf 0x150870))) (.fork (.fork (leaf 0xba15429845) (leaf 0xfedf625e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0xea1cc32835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe35bf37c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f636c5d89b)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x114e2226a)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3746684d)) (.fork (leaf 0xe61ac33863) (leaf 0x115623444))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17e2dc578a7)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63dc798d3)) (.fork (leaf 0xf21d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe45c124e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xde1b43584b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc9d8c240)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x12222408809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xff5f73ec)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb9d6c236)) (leaf 0x1be27c4781f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1f61ec3583b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf15db256)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc35867) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd8daa248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20230440841)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b7))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ae0e264)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219422825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb1d5c2b6)) (leaf 0x1ba2744a81d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23d4798b5)) (.fork (leaf 0xee19c2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe9dcc252)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be35c6789f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x10113f) (leaf 0xd1d9c244)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19e27c4888f) (leaf 0x15587a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1318b2)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21a433865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc2d7e23c)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5602c)) (.fork (leaf 0x14622c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12e82c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da394668ad)) (.fork (leaf 0x1021c434831) (leaf 0x144858))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdf5b724c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e440879)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x110619430)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xca18c22825) (leaf 0x13783e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1a233c668cb)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc33857) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe6dc638a)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcdd94242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xde13c1780f)) (.fork (leaf 0x19a2744888d) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11d88a)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14c868))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf55e3258)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e23a472869)) (.fork (leaf 0xde19c2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xdc5b124a)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1a233c2884f)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10de14266)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb5d64234)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43a859) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeddd4254)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239471865)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd55a3246)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x12223c46889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1328b4)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d21a433829) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc658523e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x15226444809) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfcdf225c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e61cc31853) (leaf 0x14585a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12781e)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x17e2dc4f897)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11361f26a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 6 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe619c31843) (leaf 0x11762744c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63cc718b3)) (.fork (leaf 0xea1942a835) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe5dc4250)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61ac3184b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xcbd9031e)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2744688b) (leaf 0x152874))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x130830)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234466851)) (.fork (leaf 0xd219c23827) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1021f43a86d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12589a)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x13a2644a893) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10ce12266)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d436865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021e43b869) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12a824)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1b43582d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x123816)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14227c1081f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x185703604))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x106605262)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21a433849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc4581300)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x6d05a)) (.fork (leaf 0x18628c41803) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef3dc)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3345686d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe05b924c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3345688d)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11161b434)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(filled h 44 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1a432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f63cc6d8d3)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc33837) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe7dc838e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b435865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x122814)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbe15c0f817)) (.fork (leaf 0x19a2b44680d) (leaf 0x154878))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1035ff3fc)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a433865) (leaf 0x13c848))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc0d7a2f2)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5)) (.fork (leaf 0x2022043e841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf7de825a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239454869)) (.fork (leaf 0x108a0f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdd5b324a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xda1ac32863)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x134838)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb7d68236)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x12b826)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xe21bc3584f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x124818)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x109e0c264)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc7d8830e)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11620c05803)) (.fork (leaf 0x13623445883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xfe5f525e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f63d4798b3)) (.fork (leaf 0xea1cc32855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe35bf24e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be36c4f89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x114621440)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd619c31823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc5a8b3)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1d432855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x128820)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1ac3184b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcad8e240)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x15222414809)) (.fork (leaf 0x19a2444688b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xffdf83ee)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xde1a433827) (leaf 0x125e44274))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021f43d875) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd9dac248)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1942a845)) (.fork (leaf 0x1a625c49883) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x133836)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1a432825) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb2d5e2ba)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xeadce252)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1da1b435865) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd259d338)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e27c4788b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x105e04262)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21a433829) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc357f2fc)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x6704e)) (.fork (leaf 0x14624c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfadee25c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3945686d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148689288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdfdb824c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc4087f)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x110e1a432)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ca19431825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1be36c678cb)) (leaf 0x1ba2844e895))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10114b) (leaf 0xe75c738c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xced96242)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44e88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x102dfe3fa)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbfd782ee)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023f460881)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12d82a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23a472869)) (.fork (leaf 0x1de1bc3382f) (leaf 0x145683286))) (.fork (.fork (leaf 0x109145) (leaf 0xdcdb224a)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x20238440861)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615266)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb6d66234)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e42c839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xee5d53a8)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca38c62865)) (.fork (leaf 0x10a16d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd5da4346)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1a224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10960b264)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21e434865) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc758723e)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1922a444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12f82e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe2dbe24e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14227c4e89b)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x113e2043e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da394668c5)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ea1d432835) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe65c5388)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x121892)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2344580d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x101dfc260)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbdd742e6)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021fc3d877) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf45e1258)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdbdb024a)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac2684b)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10d613266)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca1b432845) (leaf 0x139842))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43b839) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21b42682d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd45a1246)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x107607262)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d21e434867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11f80e)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2102202402803004)) (.fork (leaf 0x15224444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xfbdf03de)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1e61dc39863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe0dba24c)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be33c4f88f)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x111e1c436)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 24 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3446784f)) (.fork (leaf 0x1ca1b434865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb0d5a2b2)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc33857) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1298a2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd0d9a244)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2444788b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x103e003fe)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32849) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11e80c)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7)) (.fork (leaf 0x20220430841) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf8dea25a)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021c436851) (leaf 0x146685286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12689c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf61cc35863)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10fe18268)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb8d6a236)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xf05d9256)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea39462865)) (.fork (leaf 0xe21bc3384f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd7da8248)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a228448889) (leaf 0x2b3))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10a60d264)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x107169) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x120810)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x14620c11803)) (.fork (leaf 0x13623c45883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xfedf63ea)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xea1cc2a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe3dc024e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394568a5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x114e22442)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x634360436d926e25e20e2c1c512c90d364b186c3140a1b021a1c43d138e10fa1a0c8e311d60c5c4b6433f8f7a202219ec85f0bf2172219cc453139a1152194c85d03910c861a68966829f053c342896c86330a64143431787ea124a182c309060a06e218ac96d08721104057845f03950c064b28163098e080a16dc30d05b50bfe49c874485fb078c33b867285f7021407542f983ee0a1a17bc3c3077e072a0dfc1bf12c90bd649e892711d2253a179c91b1436245a178c09101d50bbe1fb84f685b70c2c0dc42d986a60d640e542d59b7a373210dc21b18750b4e10d8c388583086c61b42bf843630d20f8c1f116a90af60f88b52857707c45a842b983e22d3a15bc1f1169907ce0f98b46856b07cc5a242b383e62d0a158c1f316810abe0f98b3e83eb07d459442ad83ea2c9a155c1f516490aa60fa8b22854f07d459042a380162c6214ec22315890a5e1118ac28523088c560428f84462afa145c16f1545085e10b8a9284e3085c548421984322a1211cc219150507ee53a823903f6299a134c23914c5099e4ad82d282cf257c0b3415192b60542050c95f014101664af8058849b182c4a3877a8493259c26282eb068908f6331866512f1086e6178001186108363a987550eae1d640e68207909221344bc4203837a25920fcc1d110c225a4043808083eb2c740f18b1e83e72cec59e81658d1e05944b241f19692079c5a5417196122c1c4d48ade81e703cc579400b80162c0c57981f1001608141118b0302e22ad45628ad70016088c0b78b0302e22c145758aed15be2b4c561823d156507c656489a7159505c65798aab133a2ab2005c24902e2088c56382051572086c5548217153207d40f981f90406081c0f8800b1b963724514400b801628da0f8c1f11489081e1038a4e8407080c52e41f983f229b20f9c1f314f907d61068a8a82e3088c102816f042e086456d8add15962b1455a8ab7155a2a945498a85049a07ec0fa8a6514ce298452a817114a5093653a863714e10926111820502de2bbc5788adf04762b5c5628ab7047b2a8c54d8997153908ee56f8ac913462b2a11cc23914a2073c529423983ea2952111cabb03ca2af2102c16f04362a9a0b7c223047208140fd81f514ee29e45388a6514ce298452a816f14a508e610c8a868447085c54a421b843608641068a888437085c54b421994fe000c5404217951a0744547420d83e6081453d41f383f207cc53541f9840607e452d4203840e080c5264207840e08346e48dc7144d08360058a34840f07c4521420583e607ec53441f383f207cc52c41f9840607e45254203840608146e38dc5144908160058a32840707c452041fb83e607d452b41f383f207cc52441f983f207ec6e28dc3144507ee0058a3083f307c451f41f583e6291c0fa81f91b8236fc50f41f9801628b20fac1f1147507ce0f981f51b86370451041f5801628ba0f9ca3d03e3257c51c400b92b628aa004c00913ce002a0f7c00913ca002a0f6c00913c6002a0f5c00913c2002a0f4c00913ae002a003c0091386002a002c0051312001a0f3c005130e001a0f2c005130a001a001c0051306001a000c0011302000a0f1c00112fe000a0e8c00112fa000a0e7c00112f6000a0e6c96112ba25d20e5c95f12b625ca0e4c95d12c225c20dcc95b12be25ba0d9c00b12b200220d8c00b12ae00220d7c00b12aa00220d6c9510015069e49d800a83471f6c00341a18fb2001a0cfc7d7000d06763e9800683371f4400341998f9a001a0cbc7af001506563d6800a83271a8400341918d2e001a0c7c695000d0636349800683171a4400341898bde001a0c3c5ed000d06162f58006830717a400341818bce001a0bfc5c5000505f62e0800682f716fc00341798b76001a0bbc5b7000d05d62da800682e716cc00341718af6000a0b7c579000505b600385770009057600385750009056600385730009053600385710009052e003856f0009051e003856d00090516001856b000105060018569000104fe0018567000104ee0018565000104de0018563000104d60018561000104ce2a88008826314dc004412f8a66002208ec4e50011046626e8008822f0fbc004411586020012087c2ff0009043617e800482130bec002410385f20012080c2f7000903f617a800481f70bcc00240f985e2001207bc2ef000903d6160800081bf0afc00040db857a000206cc2bb0001033e15c8000818f0ad400040bb855a002205bc2a7001102d60bf8004816705f400240b182f60012057c179000902b60bb8004815705d400240a982e60012053c171000902960b78004813f05b4002407f826e000203ec135000101ee099800080f304bc0004077816e001203ac0b5000901ce059800480df02c4002406d815e0012035c0ad000901a6055800480cf02a40024065814e0012031c0a50009018603e800080bf01e4000405d80ee0002024c0750001010e0378004808301b4002403f80d6001201ec069000900ee033800480730194002403580c60012018c061000900ae02f8004805301740024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xae615c82bb0a42315215dc53318c50ae62988c7085670acc15c852118a50ae62998c60856714c4637421b84360acc29c8c1e856714d461642b185a60ac429c8c1c856314d461542a985820aa429c8c1a855314d4614428f857e0a3c29c8c18851f14d4613427184e20aec0608b33056509c65ab8b5c84d309a415c82b105522cc2134cb5716b508e614785150a4e09c411c82690a6d13266ba84c91aed16c6457867b0ae116b64a484908b57074404280808b53146414b419b8002066a20ac1e3082916960e8808706ee020209cc1e302be04e21d1c1d107450a863d482a08b4724a4456891487b7067c0d082ab07b50ede1db89cd0771022606481d101360ddc0ff80888b3f019403a83b48b370eec4cd83b48b3325ac43e89fb11090d0e1a1896c8173079405c45918dc625922c7c0070f610e461c889688b1700043dc4589918a25b22a6c1ef0a99059e0b281668143179405042c380020b0a2c1c0030b851606442896a8aff21f44b5457d90fe25aa21cc43912d915ee0f18138871f0e3c4b44393872625a21cac39512d10e661cc896887e707a41f94397872e25a22bcc1e70d4515de0e880808aeb073c01641c1838225922b9c88312d50c0e0028302888311044b6443b887625b2273c1eb09cd01c600180708ae3078c339456f90f625aa1a3c34712cd15b6463896c8ad723244b645698d8e258a2b3c6c312c51596465896c8ac707bc4a7434f869e259a1a2c34512cd1586460896c8aaf07442e440098012155a2afc7550e9d0aae50a880c8433166c4b140c1855603045888b1316122c1c0b8811b15e62bdc57182190a9f2b2456582918c1e25aa060c29115e6157c2a780c104322b94566828f0a2a149c13882390a6e09a452f898d14c1157e1488af30a9e2b7c571821901832b240608aca8abb0c3c18881b88ab7148c0b181f0895725ac43d8a15095515665c586ed1719155620081b88aa7002429f85568a6f14dc539429185222bea1bdc37b1b2115461bd8d8e8a9f0a4457e45278a4e2a7a28ac515155d152e11589b1045d0d6e650835b194515265ed875b17b9151e5ed876117b91516189887c8a7b25943d185a10dc514e660a87a9182513865f48bdb13822f721a5c5e5013a1d1217fc0e713420392151c00106e6066a14bc2eb08ad0a2e20384c70445070e0e189648477057c3cf8964844712544e7848c8423178c17f420f8b1a2022102c211041e06e20fac5af03e70d2c4b341f189a613820a7c1cf0b05037e0a7896280ff01fc06f81b882df0f041de897681e732841b58ca2801714e429e81f103e6085c59c81f5052e0a2c005816f040a088c58c8b0716362b2411d80f315922c1c0668a9a81e72a8c55b80f315962c243168aac81e72b145598ac315b22bac0798afe85170a2c56982a302e22b9a14bc2a302e20a5c5758b0100162c6a29ecb5716c114e65b98b62855b2d5c5af4217855a14e41488b01042e0a5c5764539962e0a4457d8af3162a2c244d58b068523085c5748ae7047608660fd8ace842f07ec1458ad483f70a4429c853d042e086429b81fa8a7b149c55045398a2a2ac229bc9670a6e29c42d78a6e8a6f2594538805714dd14d66108007184514ce62d800518b914c6634831318d514be68683dd1a1d14b6296896d1ade23946b6452d9ada129c6b7437b86f636344958d8a86f70dec4b6452b9b5a07bc6d7429d9b6a00246db429785162b6414e8515040a2ad2145c2970a56149c145452b8a2a2aca293ca9b01262a72290cc4f05da313228ec96d07ea0c5228dcbdb04ca2f7228bc3291225145655585e51559022604480808a231f94446858b1011140e44685970fc62022280c9291235066e172830f058506664b6819b0332230227cc5d10e5d11d66a984751aa906262eb864703121d2a234cd5308d23552275c92b12d9139630584e38f461912270c2eb0899137e362896289bb259c1f084d780a20d1223ec96d000a236423e41838c92060c32a81cc89ab1274254897684a71414129822a899f117c23081ca8983030c06281b8897f259c1ee834e8963211c42881cc86270c4c4b341838c92060c32244af814e02d422944ad918625b2255c88112d5129612881ca893f12544e8848e89330b8c22f849788ae26d4228448792d6251c42f861110f50fa637e870112f106f64b2896707d213341cd8345037a03e4052c0a503950ca642f832889071f8c0e4447792d621743f1887c88db25ac2fc885f10f90dee1bd896888d71d8c3ae897886a313141a84467898a124a225c9b303810d261a4896688932e445d3425597b609545ee435185d60d42223c40308871314246443f8d1a1d121b6c93306d90cf62e5833c887b11dc4bb44378cae1be43d8443392ca07144da81be882b19e4339440f891a276c24843d7898a0f5a1f8cd7d03d635fa1f7c9bf04fd0f1667183c519c90fb665f8cce87d734640f48d1a87c7365c1f143e992ce13341a4418d831a36821f1c18d1b3d0e761ce896887bb0f8c4b343cf879e192a1edc19f0342201a1e7c9ed0c990b4616883ce87af0fd424643cf8f8225b20c5c18b12c50f2e4b384c506950e8e2f885c882d3136c0b4439d872a271c1cb439b92ca13340df438d8dce1bac4bc438383d60e0a1c4cd5308c635521c1c49b08b612e4273437b9b1614346c6418d9b3607b46ce418b8316)) (q (ReplayFast.packedGroup 6 0x16464b287a30b211d1e14982848e831e4c2b3473d9aa61c4c6aa4283852a02fc141473984721c941538449056e15645bc448f891e2774248435786aa0d5c4bb45858b3a16140a7473585260a1a398c35b192a31dc63f46fd97161bf44b14723831a14dc1f187228e5f183c2fb80e88e3f0f741a2400b8e4a2d8c38f800a8e5b34942048d268e4b2cac06f8b2c8d671acc4b447239b560a7238fc21701811c7630285dd0aad1c6e30485a70c651c662ac8b648e2f0bac38ac4c5089900be023802f0ae91c4e46d88d903991c461e683d312ed1c3e4478598825b1b1c09681ca8e1b17942f183b48e170f7444d83ba8cb319644b647098c12169c0a7411b9612046c583470780a6259a382c96d0f7e20440d085608e071ef425646f98c0a18240e441758c9605d432246f7927214941dd468f8bae1a3a37ac02f008a15d2379c5dd07451bc614c82808ddf2394253434d92c6238c341834c894f129c4b6419d9016067440446ed92ca014c4b284d302c6080a173c2e70585197e267833881070254041465d8cbe19744bc46e792ca1b9434585908d5f1abc40846e386c2072a370c49b12ed1b7e0f181c883bf2e2c0ef8b8c8dbb056c23083388db705943a646d997b61d945ee46d58ab22de423f42698a0e15320fdc5dd0e8905c60fd817104d10b5610c859701cd08e616a821904711b3e63f8c948b3f2e2c37d8b8c807303ac073859f0072072a365cd5311b63552364c0eb0072039a363c969011a0f0c1ce43c999c60f2467246c588a2272c22a46c39a6e351a360c76903991afe04582590a951af65d98bba8d772f6c3b48bdc831f1d2c0c787448d7307f40ff81b88d6b350c1c485e71a96356c34d46b3987a0b4461f46999a020f54681445d88ba1a62358c9390bc608440c7874a8d431d4c35046af93d6203a094cb09160e048c09481ca8d4715c40e444d189a20022350c75912f11a7e66d8cea82fb05f40bb85908107020c2bb469d99d633e234dc52f0a2a063429b827107c60ad234cc45b12ed1a5e14d89768d2b1a9435481c88d272eec5e74691898e1232347c7570e951a1e2c681c88d0b1efc422880c8d03173c2ab45878b0e053a0c9c68b0eaa1d320c8c19303221d32339c64f13ea19220bcc80902f22042329c6530bb2192a338c59711c620222efc5df0aad19be266848c8a1f1e2431d44eb8a1e13aa336c7830ccb18d43bd4663839218e40a746598d02236c2b046518a32149448946478bca026c32246438f0618ee353877a834f069c4bc412d92d20b341df8398825704b409589768c731ac435781c88c6f0a4c14446358d5a1aac0e446338b1a053a318c3fb07f206e2317c15f0af514363558414833f15ac0cf84ac83b31ef42c540ed8a1a13ec48c403b807600fc07641d383a6076417b462d88120fd4201896d0c5324a448a462389da188a225c965089606fa313c4ff0c47143448a455587fe155230fc2c70585103616482c28817103420581b88c3702441c846178f321dfc126450d925614344b645fb806615d21eac3d512d117e64f48219111e039c2f9c09112d117c645688af03910bd622e851308ad07be44581ef0f2a0bd2074c0ef132a03a22f7c4a3060e124a2f6c52302c211322eac08d01d514d66628cd88a67329465c453198f63242159cc7b192d0a3e14782b28a5b2f845fa452b97c22fea294c3e71795149e5db8bca8a432edc5e842b7856e2e9a26dcb691705082e1058b7c88ff2da45be443787e214d45f143f187ce14cc5e643e787ce14c45dc43e7856e14b45d442b7854e14ac5c942a784160adc5bf420b855e0a9c5b5402d801e00340e78051060a00b2003c791000e10da040c1d10186021c1058080867b07442ea833c86e30f9c1b842d787ce0b5a15ec4db08fd016e26d805a82a714a40a941fb83f60af2134c1fb15ee09a42938b0e855f07ec157852115f10dee1f8837a8a5f14bc1bd45eb9a9e35822f4cd511abd179e6a78d5e8bb734bc6a045d19a5e34fa2e5ccfd05a5172666f8cf08b8f338467745c599be33ba2e1ccbf19a1170664e8cb08b7f327c65945bd857e321a10dcc01043516ee601821a8b732f645f645b797ae2fb22dacbd917dd16ce5d78bc28aa32ec45e2400b80162e7a15ecaf7055d07ee15e81fb15a10af65668ae4853b369414e42b59b460a72156cda51b5109c66d18da8818303045c3400b8182002c5c4421784e22db2060c551055a0af415a80c1042e2cda2a8c27116e114e61388b6e853b369c14e418d9b3206321bdcd8906f514de6c3855087e335ac1f8452f9ad20fc228acd650a290b4e68582d28583342416043eb9a0e0fac2978d1287d70fac68f42bf98960afa15dcc4905750ae662382b88567310c159421b9822086a158cc0f05610aa660682a8851f30241474535979214ce5da8531974a14b65c7852b96f60ade1538b66855f2c3413442a78a4e14ac15b82af165e2c2c153452b96ae2d62293caf50a432b34570423994c208e216aca5f04710a7616a829d0a5636ca14ec29d1b750b5616a85210a5636c2290c29d1b710fc61f88d7b0a5a35ca1f8c3f11b05145628a8d790a5a35c228ac3f11b010b4e169852f1a2d0b4e1f58d2285830b042978d1485830fac69042bf857e0b042908c58858314cc63342bf8a6231d215dc2bb057e148462b42bf8a66319215dc53118e5) (q (ReplayFast.packedGroup 6 0x3ce6508ca301e61b8a44fc77f0f1625e244ec005039922664a38724912b1c4c3e647b988e21ee2448c05b0145221e38a84c5110b02a422b4883898a1162220c0af0881220609b813f0d4a19e4346886090ff22bc20a487d8bca1d2243dc1630fad1fd64a387f48dcb259c1a7899103e519f665084b1194515e633e87550dca15e2437c96709a601541a248699072244a359c96505260c02060c6b30182219c5c040c181822e62433cb8b171a2de44dd8b7690c732dc65a837912d121862f886a290b713ac1ca46678cc2199c0e644e989d613a448d4859901a17e4408485782ca1a3430048538f521e8414048518bc605d207dc0f701f60e5a301c11502120e5a16ec2dd0585161e3f285868b1325b42c48a0f0ad5129630186070391018e0e584a5011e01ac0378063017121360f884d305d627642274849972a15644b143ef87de0a02423c96b0c1e0ca42b7463783ee18da420c7a905261d2a41fc5f50ef520f6260827e8f37014c38f46578f36195c327483b812208a241cc37912d120de1168835933208ba0eac1d503ba0bda419c96b10aa226c2b7483197b6097c5ee439992d20e5c4cc8398905f0f7444d82f7076d16e613f89a5050916d62dc85b517b62f745e989c1178d20b64b68929095906b61bc84aa834f06b40d3482b8a86251c13f4829828604e23bbcaf30a9e05c22edcca1109e328a2e5c96902de25dc282839285a7172c2ed42b985a6176a154c2a905711ace0608b9a8bb71ddc2ed42bf8eee34f215dc2bb0d660afc64447eb857632123e3c2bb19050b0667d82c0837b1f040de471b8aba06e42aa87ea8c3725a4285861a8c3f13ac3e345fb8d521c6a0a6c14b0299103618685fa87f30fe4174840c85cf0c3c173430b8616101430f45df90ae177a3d8c85d0f611f866a98d5508d21f821ffc3ff06e60b240cd462f880e18ba265c4cb0536154a07cc0f9021e113a413c6770d5615c237ec6fd1719136e29c84da904b150c48c4823928e1eba410c9391231207e202840703711f6e2ff879f0a1d0b9e20282e68ba333e416040cb80a615d2064c0c9019606e22d7c5cb0ba10d961b287db12ed015e02b85af12c9018e03180670455099e16882668ef333a41f5c77919ee0faa40ec8d31aa90fa65c583e9171907865c581e1171901be0378077045501ae03580730455206e3d0877a903301cc178469d99b61a7416047db99421f6c6514365994632841b2896686d30d941b489768fb70da44b344838fca120a300c7db12c916763a58a030e910a462ce86670c91046e08d8601159605c405f8af282372b7c1488acb0235048622e8121024e133a086c10d0395205e5e38549102b2f3c5f2474192c6165c3a047d5898e114c4e687d49027142c0488230901f2b7c08d43619942328c079833506c2072c17b8095076d20160ad81c28ff71fec4b547ad92d618043d647fb8b0227e42b744a5849e129222ac4ff09ed03f622680fd08a91fe6429885703911fde006830d00661f9a28ec96d0a160b3428e47f592d6182c3f946e189421b82270cbeb09c22f1c5e7417d901606740be81cc8fe725ac42a889b0955094e0fb82528fdf259c0f989c906911fae172837308191fa606585748fcf06e426085748db31b6435d81cc8fc311bc4bb447581921f8221ecd531aaa11d421e40e5807a010407247e1813615da3efcceb1ab633e46a582c10fbb1ddc69d47db899a080a3e7c71712cd17ce2f987ce8fb302444b44797938a0e523b8c965098e1e5c3b847d7898e11323eac4c708a91f4e309861103911f464b482cd0f951f3e44783948f9b037c2b045ef898a17ba3e5c969073226541c947c9859a072a3e3c96907a202441ca47c3911e15fa3dbc7b712d91f064b38965009a13341a4804307351ee6389800303951ede2c489ff0ac91ed60af844c8f67050c11447b1915a07623d7c96b0bfe1eb6446857e83b31f8c0ec47ab86ce25da381c96d039217c4381479d911e0e423ccc7a90e991e5e01881c28f2b0f542f980f08bbf18142ef47918dde12423c7c2cf12d91e1e4b282f702b6070c0e981d502dd192632489f30c99114611480ad0455055e0b28450827b04f40ab857a8c3f0dcc174861e8ebb04540e547258f46190a02bc05712cd1c662a1854112291ad6039806b044d046e0b882af02362bca15bc969056e0e3a34dc96901221d7428582b793aa0e4211cc88f07ba1602105c72516ee08e456f820b12ca112438c82b68993132435a469989921a6a2e5c6990b950fae34c83ea8a731c9429c428f8d660a3a15cc6b3057110de3928239086e2fea15dc6b3057516f635985bc842f1c9410b40c18e4a0302294c725047214a21f8c72504720fc23c2c2390e4a082a3bec2390e4a10dc5fa472d8e4a08e415b42a78e4a08e415342af8e4a08e415741718e4a08e40b843e78e4a08e41f38bd08b67002c2d9455180161542297c4c90a5d0dee264837a8a2b132428a45db8e5a176a2e8c72d0ba10b0634c82c085a71a6467f82d28ef31cb469547778e5a34b2168c2d112d110ee14a82f8830725b40e584cf059a10ea0a6c14d0b42060a3bac3dd1136259c17583b08ee70d5c1f989768ee3131c0af82028edf040c0e5476d899a12323b3c03301cd1d8e5ed826317b91d764b480910a160e3a3adc93912251d66584865b160d1d4e090811f09a9) (ReplayFast.packedGroup 6 0xe3e048896881af228c22740d18a4621ea056c96b018a030c4b680ad01ae223c068426984b625da068c96b04f209f430680d112c6259c1eb84c50626251c23b838f0a8a25a442f88b1022e18d43198268871f25ac2078313115509a6320866c81a303344b340ad815a02444b440cd8aba0f5a05dc51f093102b64b680ad01860314318896b04f209f4306894712d20b24260811712ce127c216896302721c944b240ad8d3625b203ac52b055100fe13c827d019a034403a80ad12ca24242638691092a0e3c13e80ad12ca2424263849500ea0344066845912d609f4056896512121a441348947018602ec4948429075622bc45680bb125209f448480ad12ca131c24a86ef12d61a441898273007e01d406880cd04f2183442f80d306520b4406384c102be18bc3ea87cd1146196446c896303ca073431a8584885324644b3852508650e3e4b6839d01b613043178429085a0e3a22cc42b085e0e3a219c2eb0aba057c38a43ab84d202ec494827d121202b44b284c7092a1bbc348896b128e01d406880cd04f20eac1c140bb92d609f4056896512121a444a38273007e01d406880cd04f21164275885b01762874035845106f2036c0e5865109820b8c084843312cd11664b5827d015a2594484869104d2251c0618459115a22bc22e827d121202b44b284c712d61a44189807501a20334139860d10be034c19480c70982057c45f840a88bb259c2ae815f0f9e149448c445984fa02b44b289090d2209a426384950dde01d406880cd04f20eac4b58947122910ce0af88828817258c31a86328757034c16880c7095a130406f862e870724a448a42bd928e22ea134c27904fa0314061840b0a3225a41ba84ff09ed045e0a188a681a70de41cb40bb89d60e3a056c0ad0d4e258a056c96b128e1e8c306877b12d6034c4b185fb015a21744408328815b02fc306896b12c6226430b87a30ef61e2c03a890912ce02ec03280d3015a09e408b878312c502b64b485e505d602b406880cd018609e4255889704d21c2c1ba8373098204f41a1836d0e2e115c2f681eb0dd605940af8079014214f43a7822f01461d943b48265057a11f40e643439232287443442698a4a14641d5885b1231034e13c896d022e1e0c4b140bb92ce0bac056890900ea0344066896b04fa183405d83dd11360edc1d9837909e214943288919143a25b413c81170f06258a05dc96705d625ac05d84870ade20cc1bc839d072a0ed44b684eb117617c42fd896281770c4c24640ad898a259a03ac96b128e02ec056807504e624241c183430706242405d80ad12c601d44b580c304fa10cc24683130bf6259c175855d1106078c05a826901a600ac46d83468687259401f84c704d211641a14433898a259a1c1c383098a259a1c1c34304fa24244b5848d062602ec05380d312c601d40618273070609a4015803f0bf6259c1a3855d07ba078c4234383921202b4481434385d6259a134c115016a072a01fc02b007e10ca08bc0d1019a25a434d88a70592050c26040d380ea0104086400987be002205dc0bb098a259a05dc90904fa09e40668963015a1234069896b1212030c306889912ca1f3c05d896681a708bc06980790f9d034e061855d12cd02ee0af855c815b258c08b80cd12d60314061827904e609f430685130a3e251c3d08969015a02ec056860d04fa09cc13c89630a4a14644b5894712d20efc3d08075019a030c280890d045e08ac0e580af09d210244608966817725b4318854b0c86259426384950dc212840928786815b1834139827912c6149428c85130a3e27344b5894712d20efc3d08075022e033405d80ad0a0224340e584510a1213a44bb8409097212ba056c0bb04fa144c28f8969022e034406980cd018a030c4b686310dc225b405d811704d211744bb8343015a0bdc072803f0705243628c8525005600fc219890d115e287448c85fb06512436328885d110217ec28b4501928e24a42808919115a217c336490b816208ba484c407080a1302481c967098a115a2a8cd930a4a3652270cba3175a15420eacbd509c1074e0e981d502dd23fe31c87a30ef523ee131825f039523d63ee8d4a8a5b0bdc1c9403787a200da04ec52d051d020604e8377010117f62fe888d0fca15f201bc037066523961e888e491e72c24583866b0cd225e23fcc6ef0921162e0e487f90b15203e189866f12cd0abe2a782af101d23c63e38c9891df0e141dd475985b209641ab42af8eb20aba2fdc7e50bf523b64b382df07be0d3a475c40b05d61ed2472c969059e1a6a18ac96d03960b3418a47c98f920bdc47281ca91d30f0c04b83b691cb133c18148df85522f945fc48db87ba211a465c3730371232605881ca87630ec44ea83b285533014154428f980a0a3a158cc05056116ee60285ba8437301410d48c79272244a462c96903960bdc1658396918713ac48e473f87a225a239dc73b0e7e192a460c4c5091a0ce403c855c8b530bac2d480a9089916c634685b086f30de44b447f587ba1c2c034810c80c31fd44b54049809201841d848bf80ae169c10148bd88a20bda034c3bb00d20ec245dc5190a4a246a458c32903c61c6a455c57d143615ca35ecbe909c2152435e479985020fbc3cc48a9928a24dc48c48a78a1608a2452c4eb125208a2451c47108e6072a37fcb8b0dfe2e323dcc4730f71)))) (q (q (ReplayFast.packedGroup 6 0x9c2273c967068e274419041df86ce139a0ebcb8b171a258c2ac896503be075a1bcc3790b3110ce41c83bf0f950f9e17b87ca855307fc13f42838db60702105c1f7050501d615785391702092c23f83e708662ecc1f882a9041601d2475c83108512116350884504191dee305877a85c3133c170845691c30f84124481d80a606f2371c0df0ad1143e425881c88831e8c287435d84d20d743d5436b86d61b8a21cc441087105260a4825f044d1b4e3d486d28ef71e843bd48db80a606e241fc7a1107d191e32385a486a70d4c46d48dd87da171212bc35306b2095a3d5cbdb17ba146c27b825b06c61eaa34bc28d0d2d095e12e825691b70b7c1a748c18962202a334cb090cd22c1a45fc753039520fe3c4883e860306e4029830083af075c0e54109821222fa1a4c04d069122fe07b844e841f1f9410748a9815e089a452c6ef09251b4e0b286d304050976130825d0395228e36a8b628b5314642d4484f9ac6145240ec84f12f107ce40e8d52820303dc08081f29133146438b43a787520e9c1a2489580ae0154322481581ee040425f477d902a14da36ac4db04961b5413e46c58a321df2230c15b08c21b12445c04d06b21fba441c94b12d522065f282b08f0f1d9444e88fa89f31d5c27c46898f8e1e1a33ac6890cea218243dc5e30e95218e6568278909302742a4828e908f0a3c22c8549013920ce07981e50cf91afe07986bf06c90db6470836c90531ae441e40038db2000c27b429d8bae1d3a0c6c18d0539205e134809c8ffb177432247f78a9201d2160cce905811fd63f58c988dc31b8433e436d91ba0db23e9c5e507611a8e31c86a2856b12c4403427184e20ad23e7cb090cce2c1a3d6c17108fd1e1e64c8759995a0af21d9c4ff012208aa095cb0902562c1a08ac11505be0eca2d8c6110fa618e42d8443397662eec290843286af3374675428f97660fc404e820b051d095e3ac825706ad09a65ed8bdd0a3609a23c2cd530f7235523bec013001e23aa3bbc145110116f61fd81fd105116ee008800f0fed0aee2dd82ba8437086c15d445d8b7616f2156c21b0b7906360c682ac84e30634138427984f211723b8c27919990af613c8cca8183030415e42b197fe0ac213ecb9704f91d8644d87f4899313244b5475d8c162262379c4090a86125228ec021003a1472311c4090c451a662e786f28bfb17f44b543f986e60fe20a8c0df02a110a65848b070d3204a2147c429051d11e623c8d52886f2f9403a42a9886e0aa239cc3e70a410cee655833a890f1f74243472d8a922f92392c5a10c9d1c8e03b83b28dd717943ba460d96122c1c30681288dc3079c0794699800a199a336c14d0399196615f8d4a8ca3043c0e54433886609545f24125824a0482321cbfd056119066a988a31aa9092e5ca827c81330264125463199520cea30bc08b044d18360f386668b8711fc1f3443b817e10ea181c353060511e623c8d548b670f9c5de459387ce149a2c3cca11946176c42589788ae3320464a455199ae153e654833b198d151627b80050db110ce5de8bc7102e2f3c219453d99ae1de229bcbf9055111ee1f38bbd179d01a61dd80690eb9016602b805885870b94161447988f211ec0e5440d8b26202a05ecd53034e3552027c04f017a1032299c0330ae914ae1ad8c7688fb14c423e45298d1a15c2280c28d050913f63d48284879307dc3a343c78792072c67183c719c913de5ed88fb17b913860f281cc871f14dc1c744c98bee12e644d8572895b2e8c2a78738890f1544264447d90c614ca21bc54f174610da22ec8630b850fb643183ec88b3153c5d1852887e3153c5d183f08893153c3c244298a9e2e8c3be440b8a9e2e8c39642a78a9e0a9a0b8c54f02e10f9e5d1844887c72e8c2a783e687732e8c2d9400b9746002c5d78bc4831b15440c6438f8aa20f8a19dc86319750af65d18bac84fb2e8c5d5427990c632f2139c4eb09fa245211dc55106f61c8a105c255178d069e45181e50e25053e275838f056d02b60b28716807f09f44b38909007e0c4c221403f92d6251c4848967015a25ac061827904e609f4306849f098a12342ae81e312d200fc0d38a1d075619444b1807910be21741948635029d069e29185190a4a078c262896b057a2464456885f0652069c0b288bf0815069e0f1896b06520de43d08833098a1d142f285d7034e078c194885f10d6082c0af89650bf6258a105c1e30dde1314175857b067222fc21880af041618e433185870ffa2252105c4c50ee2080c19d896905ee06b41dc41a78afa069c0af89650bf6258a0d3c57b067202bc41787710bf6258a01fcba30a9e1544431860d04fa259c48484c5044609e406180bf12d20f14661883319a612342ae81e318ee127c6b182eb015a00fc58387770a7203045d684e115e633cc4b581a704fa242413c896906ea13fc27b41a79b0a350c38b84570bda05940af823b00f2107c5e3896516ee34c45c0884917562f042da8bd30d7a16ec2de83ab034e259419485fb12c5069e2bf856f0f5a22a448c8c8d1112222c1ee820b07622ef42f28bcf0e9e116446981a70d4210a222ccd5508b2176c2e083ed0b8a16bc2f386991ab6352c3ee85d119d6336c6658cbd195a32643e382b117fe205c21944598d4210a41b6414f8b1a22fc0a7443397ce2ecc29344298ec2024411743ab914a) (q (ReplayFast.packedGroup 6 0x3fc085821d0d7200cc3f4831b01e1277610d86bd0c852766157899f15bd275e0b8853893ab2f045de81d493a72f1c2a489a69377002c5e085b48d7b2f045e986bc837b259c0b88af312ca01541f089bb03790a5605f869d052a0be2424c7f71766002c5df85b48d3b2f1c00585b70b6a15245d98bbe887f1e7c21f43f187e22122335cb090cd62c1a243cd330b8e16bc34e8486935b0f5407547d1935a259a0c3c7d112d106060c081870e951f461df87d093a3089c12f874c939f203440582d10f390f9e4b4837507cd25be66189690a6a25ba378c0bf0de12736204822288e3354c6aa88d908e226044b145198a4a146448b48a78122229a33bc1c90cee264a298c54109190cee19d8c8d0a61272e04e89c992b61bfc2a2461b92d20f4430d47b78e7e0492108c7a50d1a08421dac96d0cf21edc3de81c8812b02541da476781220f443b349c78806150422a49c580aa0e6a44cc1650806226222ac20108a904ee40f8716826b258c09d813511c616342b349c384e2150c0c642fd8d1a0bf222ac37508a918064b280550c01270664689670b7e170429587c6937f1ae42d5487b927221ea4dcc08903710b964b382e5137126f60ff855c937705c40888af293730c3c1a249b792ca2ddc2ac88c2936b01dc32146218c42155a236c88d08d9173642f85cc80c7006401080628f131e2429349b386860ec2277c4090a4a13bc48b478d860e222a3c0c7810f1a25e24d8c035039526be034845681b7036c063879c8b7f16fc6468c98935b01542668344935725a416289aa88ff13344c14113855e11fa088c113012e04424d5c023003a0f9c4b448c39702092a3e2c96902de1f2a31dc2af0bee2b7a1d9c09104560ecc46145778f3e18ea278c0870aed0d0e292883909e20d0a181c023003a0c0a3ddc3d1029d1b1626986c48b171f143dd858a93531e942f18744934f2f4c5f448d5806a01a2468c8d111aa25e22bcc68b0af120d61928c768f9b1f344b6422d81be20d411649a589d20e524d1c83906ea0d0a4d0c635107d260637f89808f2f25a41ba84ff0f2d267e2e7895c86070bdc165830288ab146422a47cd81be1f3450e856c8e131f9438445d38f7e174a4cec96500aa25940af84d304051bee37d89629333015c0b286d70c01070e4cc822f014e02c40e1499b92ce323407985c0931725ac446898a89d31494274499592d20bdc3cb44fb86ea2652177c4fb05dd2666055809f038502ce05980a903851d064b186ab0e81265e4718560932b25a427d812c927f25a4046893e93271a54294478f92d213ac494878f056d26461f08af2931f217c42e8634862f128c18b404f82e2013c57944678812119a4c6c96b0df2262e241857c91cb23944b442ef8a320bba0c2c74d030a1d124c4c15f0671261e4b18597069913f609a84830c650c1618284fd0e8926162ae866e9307157424641c5818a00cc06541c392ca070c4c981c49303167c27081d692ff17c41c1452d88a214b24bec091125516c630986110be216c442e838292f70dd448a495f8be224a44af40ed8a4a03b24bac8e3121d25ce48f839490df259c1f082eb10dd197e1fa865e921f243c4b649718d720a1a4b7c3c519d113d627a891292c3024411483ab09fe2472319c6ad0c6525460b281630e89159e4b186350acd1db6188876c928b101c24645d3928a20422e6c5cd0ba6155a2f6c2eb0bd91e2615785c2895b12b44b1462b8b2e1e2431546638bee226c1e745a78392169c33147f78182085c5b144b38dde12ca396c4830e59102e3fb807486030c044b242e988160ba2161c017058523864a88962811f023c4b4456b8ad625b21a9c35312cd17d64708966888317d4220488b9116259a4afc91b1432245205cc08d0171257642f871c8f0f1da43c346d58daa258a4adc01d0032075a4acc023003e075a4abc96905960efc1cc448792da34cc24349558432039a01ac34f006a0d124a9c4a309250496092896892a31b545b1494f943a244a464c1c300622322190c9670642264c1a7422d81be19ec116494d88ae26dc229460785a20e42271c5a70c0e138a4a5c9291235186e4b482cf0c3504961638390824301340df411f8242049408f84ce8e83258c33b874081f7180c07d845285bb0b1416e494593d22032173c2c705cd250635c8284881b0734258840c8063070c0188202811f023c49fc3c3072911d6043847491470f7425548219146258a3adc94710aa208450e875a927724a448b493590720e622b5c683125215aa498c1b900a6071a497c96906e60b1c1cb492d89d613fc48d48e792ce0f7425f89930641129e47384a68b872ddc4b2896316c615642e148858aba111a226c885089920ee27f8201107524ae10084ff08a1248e1cf892285c30b840e5492785d6221a491c7c105ed247e36482f6922325a41668432814b010c052490f8d0620b2486c3130925040e08180f70e15211649485f1123d210e3778492860b1e843a2420d908a210c10642c3860a0b0a3cbc9690f2e0e4a03bcbbb17aa1af2036c07700da0e4a477c37f11dd1cb60e486f90c6502e61e18097022602e233ac057049114562a0882487c704dc33a42e9855e14e45c0824b177a0f8c396807481a30ba420280d08477145411d4909897a12423fbc3f10fed240e263834091070fd4263849484770dec11d838f1106) (ReplayFast.packedGroup 6 0x25ac16387e509060ca434c45ff92d617fc266849306260b1e3c187a1058d11e6699896d01e611e43c7411187c201540884205840a0b0a3fbc1f30cf608f43fb490f83960b8c4d746d585d6149437b86d503e1026e04d83b091c30894317462b8c560272465cd531aaa1b2c239842891572b7c42348a992da238c35586ad0e051ffe2cf86ff0ffd22764b58897111215f2421c6f51329209e192834e87f70fec4c4482183d61a5a401c83912f520065e7832f0fe216ca2d4cbdd0eca2f6a0b6c023004203ca0a3c147029619f20aec15d02da19f227dc019003603ca1fbc96907ee16a427d47ff913a075a3fbcd531aaa07cc39e88d70cb90a763ab829c8fe3256421441778c16228a0b9c17702e51a262e08bcf07da1a2231dc96316c6167c31d46d792d6251c194857e8ccb015c0b286d703810b1e4b5888d128e0b1c23b86648fdb0cec66347eb865e2d8a318c63109e91a264408689090d118623082e08e731fd415e44ed98fe13b22dfc5b30e7113b627685be8c0f31fc2e884ed0c0d1e3e2f387590f1d1fa64a589190fbf217c2f847db87b20fca3b9c3d90ee51f1e01f8bf08b03223c2c042bd8eb21cc415e478f99b61f7c11d425584aa237a1f5c96f07d5197e263865e89af259c26284d68adf0c4c1ee856e8efb0c4c447857e8ee3274c5d98076895b31fc2564747932e25b23a0c96b0bee1fca159cc81056505ce0b9880c8dab057c35ec37711951a96189857c8d3b102426382228d0302d4454467b9aa6235c6aa40f381e6259a339c24b136e2d9232dc5590c771eb42c944fd96ee13f2315c9810b25181e6758cdb0b7f0af46468c94899f07140dc408b92d2181c17583f50b7e022c26784c50bda0ffc04084c1005e1c6a303c4c507ea17b42ae808112d113264b585f7111a22aa11fc88d099108c632188f08117148c30382eb07ea16fc20e84190e2e08dc11f808b0461184618884468c0f0fd426285ed0926157404089688c030fd4262830712a50d564b3835506a70f641a742af86a6072a13ecadf179e2eec125c2af049609f443381128bdf1ce446f84a50b9f095429645cd96c605c22e1cb63066516fe262894c8b4f259c2ae886e8b17259414c860089af0bac1f084d68acf190c4e044d792ce157426b81b88a731e4c4c345378226164a296cbc70b25149e1ee84aa8a4316cc3be417182e2092c13e88670f5913f64eb8b8104fa26dc5b287ac81ff0ee407f410b876a102c2da89d302150af665782bc89eb32bc3b84279995e09e2279c7eb0b7d13b63f58c9a89b71f1c2df44ad8f8e326a158cbe7056112965f3853688eb2f4c5f5446d8fee2efa21cc7f71781002e3fb800a818303045df440b81822f021dac0c100150e0e2568520866712b4293432f895a2ef2157c2af09b50c6e157853882e305c426d43098a5a25a2181c58b03910bf61da858885f312942d342e985d2102a177c6a505f90b664e28964845b19ec1164063803e018a167c6050b990b1e236896a85870dd4177429592ea25b20e2c3090389082e09b84fc837b0ddc23a411b85be0c0a06ac40909e9013e2d08672806700cc08d896501aa25a420284070982013c14982f8809f2fc43fb8965178e1a7410d86430d7a20840b8804f13722bca08dc0d5037a259c06a840912d600cc4b2896311c625a41e8809102360ff427984ed0c0e243a0dec3f512d9046e4b187830d0604d44718929128e102448d83830a4a217442f83290ace209c4008165109a243a06ac03312ca03544b588e512ce0c1c266884309260cbc198811b012225a208dc9630f0625b434181350c1624a401f80e701e222343a0865b0e06173c31540d592d600cc4b280d5104205c408d8af312ce0a6418381bc81ab00cc4b28bf10fee26ec5e0821b0c86274c2ad8966806725ac0198af302e214e406080d50d3a2f1c4b18b630eba1b545f889dc81ab25a41058967058625ac18d820b12ce0a540f180d50ffe200c4b188e5121d03564b1854307a20c1c06180c50bf60ca42cc87190fe21fb427589290f1e243c04680d509460b3c2aa82d906650b0e06180c509820dcc163881f05850b6621c82d881ff16d407f420b80662bcc0b8896b04161d744b1431b80662bcc0b88539018223844dd831b007e2fc410d864313aa07dc21d874715e605c42e1431b92d600cc579817112c61d74105429580662bcc0b8896b12ce258c3ae8bf1081214e40608b630daa26ec10d864313aa156c2e1420b97e214e40608b630daa26ec10d864313aa170c14982f88067082c4b180bf0a860a54019831b063a1f6c073809112d100ce14a863b12d600cc20485ef0c2618442f8896d098e128c24945ef92c6082c2a182950f0615da14ac9630066082c2a185ef0a7203045f882950436190c21d8bc70d7a1b545b1463b92c600cc10585430bde14e43fb863b12d61d744b1463b97e20a5410d8643136e2f0421d89d28bdf25ac157863b15be259c2fd85ef10be1a0431f84aa8bdf10242f885ef12d91f6e3ed896a841725ac019820b0812131c111420b92c62d8c10b89b70eba1fdc5f889bb1782086c321820b13a5042e321821a81ff26d410d403392c600cc3ae896a8067258c07f803312d503fe21d8bc717e214e406082950436190c35e86d516c500ce1578adf017e18ec4ec85fb111a19dc0008033129211da019c28104fe))) (q (ReplayFast.packedGroup 6 0xdee27a837b07e5213e32c85eb08c2213c0c648638cb217ac2308271109f0e3c2e9c4f50b66174c36148238fa60e3a3f6c8df139209523e9c8f509e91c961ee87d288f311b423c452d8b6210e212ac5bf04aa14b425246eb82da13ec27b453599a60f144b3835b08290b0629a86c10581181e46f8606829b17dc3d2814d0dd6171a38ac32f11bd195615987ec8b8f195439243e3878a0f8a2e2c5bf0b9d0f964a485d0853f0a7c28f83e48b673574427437b9ab60dea27acd5b109d11866b18460894f218c253441590c6171213cc2790b890f8e13c85c683ab16cc0ea433b867613d2090c12112c906c6411896a835f06c40d7413f827e0f8a1c1cb6307050d4620a81c8805b0224185802c864724e445e40c9880a1a42016c307098a0f844a28491019206e4028802d06460d4210fc01f0036056c32f421d843e087415b4677925217c417943c192ca0ef41e081d30e2907660ec8676929701741d8407d862201f42ae494999a60f1434f407d80fa04ea484c28d024110563468414917b2424489438790aa24e42a1894f0e710b061e282c0870b0e1c1c288bc9247207c348450391c61ef42814909943a2462463c4fb028e02f2454c2eb00690cbe1978bce910b148c188855d02c204ea428c2f310061bda425c2eb09a6113a3f5c6c10ba112ee25d849b092514e629c89628ba70e24698440d8962174c20646c1878a0d5a329c7650d8115ee44d8652851f1d8c3f5425197662d8c5e3833312c6272c14741df828607f42bd41dd83ba077a04cc52303ee0a4c0b18251013117be5d98b6304962eec4b18383054e17ba1d3c053074d209602986b8847f25ac2fb87f30a8608fa2f7c8df0ec62ecc2f788df0fd71aec3ff423f899a25ac2078a1b062608fa3f4c4cd0f911f7603581ca8f93157420747c181121c6a2ecc5d9079d1e3e22c81ca857b1d6415e816d09f613dc46f453796ee14dc4b24783878a25a23becbb308e2164c21b86bb0ec61e122e7c8810b9e0ac229bc96316c6156429b46739a8617aa19ec777067a072218dc31b0ce51b1636281ca8b4721742d1477b90aa231a39cc8551272209238ac697073502364b4808d07860e5a36ac2cd0d3500de1ac80368da70a3434b811f0b931c442e446c78bca21021f9c38f1385049e09383f28d8b0b8c3e4468989a616f439481b90e961d2402986d28c7f056c23983388c27271c4b445ff893a24222f4c89b10a1136626c85e882230a64088412183a6048417b45e9853600222eac96902de1c441cb45c982de0f641b183f2863302fc18c45b7898211622dac23d039916c65b1824a8b17190409387e089a3086440443e587ca1342018c0610061154e20d87ca8a5f05c45b145278712141a261cd3709850afe15f85e88a0f1f742f444c38fba3532253ccdb0b91128e66d8cec876b0ed42db400b801616da1dcc3b90b6d121e1da85b488f3002c2da446b877216d2230cd850a5d0dee6c2837a871f36141c740938126155a225c97312d1035e29280d6837f112c0df41b38986154a0d7c1b3035e212c3af846b0961051609f814513250f8e0a283e2814b14ec0524459862200ba1c1c32f0705082e309820a88571ce44b3432f84960cba1fbc08303710fb62698460862b0fb42e342d9881212320dfc1c1037e05943d48744858f129c249413582b62312018c03112c61e844b58783128e09344c7862c81db0f444624031858e25ac4a380311252258c3418783026a03b4305881b0d5a22a43f481d10a4a259c175871502be11fa163c0311252258c3418783026a03b44b589470c16206c45481d112ce1b1444242c3815e0ce209ac4c700621504494896b04ea150c07689630f061a0c09a860b0ef625a445486ad03a2217c3f484ab0a4a0f744b382eb0e2e221c1d8815f0aba0d1449180530da904d63c185b10aed03b64b4896b12c61e0c0188683026a02444a380ed101e259c3bd849f0d5610ac21783290e1e0ada11dc49b097a1252076c03104f615042a184c701da24a44b5896705d6258c3c1877b0d5a1aac3f483290a4a25fc24b81d1083e157424940ed87f6109c09c403192da00c40458966814b128428383d30a9900c64b5860b128e25b426386dd12c61e0c4b4803f0aee1dec35586ad065202944b189470f061dec35586ad0652358c5e385490aee002c2db896d098e1b741c48d4312d20f146618cd30946128424d8c7716c6085c01884a10f42131c4b482990a4e154c255896710de18fc175899d0b160b6418889510d7a074c37b403195e6173420589d308ba33cc16384ab12ce323456f83dd05d60bd40188c8d12ce2de400585b712da128c63b845d16c6173424d84a11a66150413a853f0912361409587c10fd62f3c44084db11e20fb42e285af0bce11e411d80211ab6352c3ee85d119d6336c39c84590eb100c6407870f006209bc14d828d058604ac1b28d850fd61a22018c96705d632345bc800b0b6e11742e684c71986154c09587eb179e220426d88f107da03b400c803081db34cc4b483c519a617142d78d43198625b41fb8d85090e11e439c875900421162052c883092617fc13a853f0a761df42b7896705d60c440768031014903b64b486c70baa1af408f83fa814b25b418a80ed05c100c600e804d00620e6c052834688b310dc0ae898108b117fe4b185ff12cd154e28f8552858f) (q (ReplayFast.packedGroup 6 0x8ee34b8280844b1c5405d41bf90aa24ec1c384090d21047e0df8311023e207c2ae815f0e2e144c28f8525098e0bac22981e30a92253c57989d7178e0ed40188bf1060e31dc156830f0626184c01d896d125234c41e28cf31a86258c5b188e30d0605c420587710c86136c66186b90c5e089411d85430a7614541a1885f0652049c5bc87ad064604f45bc8cc318ee0f14095823f15be144416887cb12121f1211dc4c7092a0464309894f03c625b434188e303de24a429282f3115a1be4289851f0062024435c82850c5e14043d482250e221a3c15b823b05a20d0c2b0894311ae234c389823d02f205cc4368648847725b449f82b70f7208ea191c46903c20c1629080ba847f334c4eb83b5055a136c46e832f11be12b405d86cb08e220cc423896e84770b443a341bf823e15740f1803b12da184c4948311103e057c38b852505e622b437c830f0626215444d83ad074a15cc35c88e10be5047e01880c3023e122c154412792da238c3bb85fb0e05047e309803b12da047c0908cd3129e330c1bb80c303a2152457989d7178e0ed40188bf1060e31dc1568311061e24a469883c519e6131c6a1896316c61a0c0b8840b0ee2190c26d88dd0b5e049c29f853b03fe25c4041816f01760dec46f85d1129206fc4ac863f08f616243d685f10bf62de20dfc37706c21d644788c8c82df0a346a98d5508d2162c320846f0b9102b64eb83b5055a136c0b88d3112da33cc34988df0159049e01880c30551048642a8322823f030c0188543055102b605d8d531aaa1b2c239883319a605c434988df095a275c1da82ad09b6105467983f30d9e323203ecaf316c61eb431d87f080770bac30984c707ea0ffc03e803b015a22bc08f83f5098e1b7405283110aba0fec0af841f084a1084213871711061bcc09c85250a3e0d0c13688bd0f96048445885fb12c5047e20784930a86107c1fd8457037214940e78329117902b601d8549129e2bcc4eb8bc7076a00c45f8860118ee0ab426382eb07ea0bd41ff86dd071202941e2861319e6350c699811f081e124c2a1849b16c602b40b8840b0ee2190c26d812702de06fc175832f15be16f42fb81b90f3606b20dfc8df198602ea0b7c61300622fc44a78af31a860ffc01d8d33098e047c2078b63014a0fd436e82eb05ea124c24d80ad024e275c0b8840b0ee2190c2a48bc719e6180463b89d7076a0ab426d8b6307fe0e241e28cc30176237c1978adf0a1616f426081b90dea032c071812c824f24e42f186890e71047e01d85bd0ab902ee66988dd09da1de201dc0310076131c1fa84930936103c29f82eb05ea1b741bb80c3001a0ffc052850b03fe25c40c38083051a1a5c0e5871102de0f641b181268077074403e84c707ea1b74300803b0be222d445b89630a220ddc04380c3041e223c1ce86c905ed00ee18983770a92253c579803117e2180463b83f5098e1b741c48d430c2600ec1b08cc319a634cc4eb8bc7076a0ab41e28cf316c605c420587710c86136c46e85af06f617444a4875911e2323201dc23f03fe178c49c885506ee021c06183f5098e020c27883af0e2e0fb40b2804d13520c140df85430e1e00ea056c129017604aa03ec3f505d6184c26380ad023e08ec699892905e6149403e8457083e124a11dc3ff015a047c11d83f50c26131c49c877b05e6150c2758691092a1f2403e83fb074a154a11dccd30a92253c57989d7178e0ed40188bf10c0231dc15684c705d60fd417a86dd071202941e2861319e6350c11d83f507fe150c3b686b88477330c11d83ff06221ae211dc40f092614fc136827709362d8c095817108161dc432184db11ba16bc1bd85d1129213b446f832f15be02444b885f70dea032c02982f701c61c7c4bf411f83fe02b61ff83f5014a0bac26380310476150c29f80ad1a6624a445d88030e2e115c0af845b084a108426087c5051a0a1a056c6130476150c661853f12f6334c2a4894f15e6275c5e383b500622fc43008c77055a131c17583f505ea0ffc36e8389014a0f146798d430b7a13044c383ff0476150c2de84c10a7e131c17583f505ea0294018800d06ee020c36983110476150c29f84c705d60fd417a83ff014a00c40618377010613c42f280ad1176115c1f6811f08b617244b846d389e2124c2f2849b015a22ec22b83ed0da625c24c3c55d0372124c37a80cb00a6126c5b182f70e3e04ac0b8840b0ee2190c26d88dd0b5e0dec2e8894909da237c1978adf012217dc071897f835a0e722e4c28d0b921a5a056c3ff07ea00c44b887290f5221043a78525015908ee26382eb07ea0bd40528031050a125411d828d05361c440b7897f010e0ddc1ce497f8f920fec20e862e92f70fd405282eb0c26131c01889390bc61dec179854309d60a1424a823b060a0a3414d816502de1c5c2298553875a154a4bac2b3067525ce3f186f892df0acc1f943e58eb20f92363c4c10d7206e44b886c703f1254e33e83f290032bcc0b888008fe32bcc2c987f10b8518a62fd83290c5124ee49c893a929f0a6401880bf050e07f40ff85a6929b1d644788c8c90c70f8c2d7854f0fd60dea283cd3106f723d4283837a87e70f1466986311292174415c854f07e518ae0b6815d0dd618aa427c54f0dd60272411c94708811de62d785e7129211842e8882313850fce66b877910c6150c42742bf857e) (ReplayFast.packedGroup 6 0x55c040896b128e150c1f780c5103e259c442844282af062c4b5803112ca03743418929034603744b5803112ca0fd40ab418b92d603744b481bf031606642ca803112ca24a4341896b024e1e942ef887b0e420d320d1c2cf024d055e3bb892911c61a0c2fd87a5059e072414e868f0be21ec43de852505da23342318156833300c44b286e90b2a24e44a1893d1436238c34185690d5206644b481e8833324ec33b88b70bc2167410682ab100d062e4b580dd11c6286c494803112ca1ddc4b481bf1272250c49e8683039a1efc0cc80dd12d6286c4b481bf031624ec456896b1436037401889650eee17ec3d285e30df2072443d87270aad06660cc856107b6233c0d1858d0e0617842ce886511261a820dfc67d12d6251c5f88943127a286c06e8d43037e07bc018896512d603742a181e90bf6259c1fa84c505d6127c20f8457067214940b281b70ced07be0fd803112ca24140f741fb9a6200c44b286e90b2a0f146698c770a922f1c00582ad12521a0c679896b024e1e942d0869912ba2b7c661831b0a5a1dc432184db11ba323463b88f10eb225242e880950cf61fdc2c1872b0e4e163c10341ef92521a0c09381b71132259a0f4c543025e259a0dfc96b01ba00c44b287771252286c4718683039a1efc0df803112ca25ac06e818b1a860f14669867d18ee2ddc2a48bc70016251c5f882ad0ab22d8c29c821715be26dc29681130ee211ec32188df09b612b420a867d18ee33cc66183f30d9e32320dfc82d0ac224041ed858d0e061e9438e85dd0e4e1d2a0dbc7a503f5064e0ff81fd0f91062e2a1812f12cd05be3f5809482c7334c31884a7012a17444a484a3198215420a1c4c50f4a050c33e88330d1e14944434143832615e4292846308ad037606e8966826b334c1e2853c81bb150c06e896b128e25b44b481430802082409a8284828725b44b483ff09820fba09ac1df028608cc40940dd8a8603744b683fd08aa25a2097c3ff0c22081206ec0dd12cd047e27e8b7712ca258c5b185590f5a11ea06ecc77006225ac4a3854319e625944b18b630ab2350c0188b770a922f1c0058bf1055a085c461840b0ee2190c26d84c512da0e241fa896907fe0f146618d3312ca0f5c24a831101ba237c05d8939023e05944d4411f8e2e0ce41d683a5083610643e5410b92ca1e9463b8b770a922f1c00582ad16c6085c4b185591186102c3b8864309b6330c4b48cf301761ca443d40dd842e230c23d87ad0d7216e457940d78ba202562d7837a806300c44b4408792d6183c25c403192d6258c043803112ce238c34186131252058c14984c7129e0204291808b0ab60bac09d8885109610240e780c500a6116437682f30b120bbc381871f0f4a1d0c0d3860502e9021e4b680310116259a01dc3c3012900c60188966806f02443e285050ba900c6309803b12da047c0df892905d615245e384c71a86253c57989d700622fc44b18b6303de240c341817108161dc4085864301ba150c29f853b025e10242428407080a18b417982950ad6200c42f893712660b440938b7902de31dc1e88037099e0234043813501ad05be3d68cc302e234c44b683c519e6136c191809102de2e2c5c683e903b607a42e5416f88f6237c05d823f044904be309894f0076258c06e8543198625b42d1853b0a7e1a0c08f892905d6131c249816f18ee20d4195849d025e1e943bb812703ea1be42ee88e70c8904be18581c507a20bac263812f07a2131c28983430fb20e5c2ea823d03a60a34402412f8e2e11340af86bd0372021c15b8397025e08f20b7c4c7023e124c309803b12da03742a185a312c624a4175821d0e2e057c0db8b7902de20e440186bd115e014c37c823a82df131c175811f0926087422b844d00622fc44a78af313ae2d8c0b8840b0ee2190c08584db01ba150c01d896d12c61a0c30981ef037e24a469883c50a922f1c6a187ad02de24dc499822511be11ec4ad859f0dfe0fa440081a7112e2b7c2c485f7133e22bc4c5416f929e2bcc5b187ad098e047c249821d0e2e057c175844d0c2600c45f88d43078a00ec4b681bf02e2037429d853f0a86258c48189291a6233cc1798515115e217c19481cf0b1a05bc0c581b905ba04a211fc4731aa508f61cb89090ba906de3bb85fb036e1be4194823b8e3e12aa112ccd311ba33cc25680bb0d9620cc1f98c8d0d9d08760188bf1129e2bcc4eb8b6302e2102c3b886430216136c06e853b0a7e150c01d896d12c61a0c08f89030c2606fc4948d3105d60f142a48bc719e6131c6a185250a2622ec1a18515115e217c19481270b1a2de43d683230256062c00d801f12b21904182418b8906168c37c89d716c605c420587710c86258c34189290a922f1c679823f15be22343c9898b09f20f7425f8035064a10344178755031621f20b7c03117e2253c57989d708161dc4321810b09b60f143098549178e350c0098015018607fc363897101061d5c0b787ff0609037601d896d12c6047c5b18613037e24a426380310d22123c4a28409080a130417982950a4a0b4426c80dd18ee0f442ff81c5099e12a435e808707220e5c09783bd047503766618691080a131c4a284c100622fc44a78af313ae05c420587710c86042c69883c50a922f1c6798d430c26136c154883d0502207c10e828d01960f4c1e680dd01c61f845838adf0449))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c21188a6803b10244b3852502b207c449c890712021024292845f12da22bc456801d11461be44b5401d92ce1c5c262810f0042008c00e82eb09ce0d3c4878115020a0c4402f82470142224402c41f1920e2404204896705d61494269849703e21264087815f12da22bc456896b05de0c4c25f86f909550bbe4b384d305d625ac08789670fb20bbc4b480530d7a1c3c30142ef868e1be445142ed91f2216c11c86f685d325a41e882cb12ae053c40142e392d61fec2c080e685bb1ae41fb42b38d920acc0e542cf927214941d8805f0ded02c60588226858300e4159c2e30c06115a155c96901ce1b2418e832d06620bdc15b89350c46124a14ec543128e1bc214bc4c7080e1ed214ac4c701860314260881f0f690a3e263803101220fd42de850b02b2107c2138493137a08a213cc1f70e6909c65798bb304aa237c224824b8b5223aa0c9c03112d202444b6823f07ea0e246998bb316ee11b403b847918ee11741e28cc319a6350c262808b02b2249c1ff8bc708be130434981290496064c35c827b08b22fc427b8b630c86044c019424b806225a4048823f17662ddc23c845d078a330c4538b630a6e1074158849309b6157405d808915e60ba211fc1fd022d08f656f825084772ecc440828f0b9d08ce5d989d7018213f403b8b7712ca258c5b185590f5a1712112c24b0d2600c45d9421d876a121c2a48bb3018108364b480910c060e6424b82d108121592104c6690cd623cc46888cf0f9d00ce4b683891a66350c63b84db11ba16bc2f38461025e0e3c27a88f50ba21a7c4b384ed011600ca102c9c712d107ee1c484f483ab15c40ea41ef885632320eac6310a560cea0d1c4150e6209e20c6cb7703de25920abc94912d104be13885430319049e2b886550a56153a08fc9691986153c160403192d600c44b2800b0eba258a028c65d0b6900ce09788de805b23c41f2400b92ce00b42a0800b060e111a016c967001625a4019802d0016259c01980510c0225b449484c5060e00c44b2896907a225ac2a1838707c20bac0d184930a720cc404882fe806715244b1800b12ce18044b68683125234c42628d4306b600c45bb8b63042e25942ac88c3087225a45f8803319e625ac57987ad03aa190c08f803112ca002c4b3860112da258c3bb84c5060e25a4093803112ca1e94005896b0a860e1c29185a30df202040ab881f0c5a073c194415785d61c5c1028247039e16ec1d881c900ae0f743fe4127928a049c20284c107dd049e00584c50445047e5e3811f11be13cc0938c8d10be18143fa8cc30eb2055c26283070a861c64255846707ba0bac413415782ae273449d41578a6a0fcc4a485710ba207ec0ab42078fee176439e4205898a0c2c04085ed037107ee4658094837b350c0de405180a216ea0f7c96316c6196a097cbc708f504862d98d430d85002e00589688217002c4b440dd8f5a0952005c00b00c225ac06e810b00161fcc30783ef0242022c4b3412181ba002c2a0896b0fe61814304896d12bd042e090838900622594005893912d6215406e8549178e350c5f88b7712c62d8c2ac821711861fcc3a085fb0c0a2b7c42281131a6611ec46f896702161504097410b92320f1408541e987fe135a090c00b01ba25b44b589c70241002e4b3800a837f12ac45184bf021e26c2005c0310016020406e896b12ca258c0df84c5110a100c29841d999a623c41e286cf04f234c44b680bb118e0fca0dfc08b12da1a0c2fd892905d6148c3bb81270c520ca4302840911461c5c12383b0837b25b469983890129068e204881f1176252c0de4199812e26cc474417f8eee1a543964143994213ec19a8068801700c44b5896512c61d740d1854118ee00c45bb8549178e002c5b1821712ca258c2ac88c308721dc422e8bf10c86136c0cc853915be350c089847b11be12b40bf8b7716c6085c4b289630ab2230c21c87710c8631dc2a48bc70a722b7c089847b11be12b4005845d09b6050a0cccc7700622fc40d1854101ba25b46998b770a922f1c0058b63042e25944b18559118610e43b8845d0c86136c4b585fb0332237c08f847b15e6044c044896715be0ffc446899f0bee135c23b86de834700c44b2896b12c61d7463b803116ee15245e3800b16c6085c4b289630ab2230c21c877108ba2fc432184db1a8606fc29c8adf022611ec46f84ad138e05fc4e3803116ee2d8c10b896512c6156446184390ee22fc43218c770a922f1c0df853915be044c23d88df095a002c22e84db028505fe4b5877712521a0c1e28cd319e617ec0d18cc30652323446e817f0d9e254a0a1c3f51a860f146698cf312ce323417586cf1986050c13c83f2837f31dc0188b770a922f1c0058b63042e25944b18559118610e43b8845d17e2190c26d896d1a66271c0df811f15e6259c26281930b7106fe46f81998712350c1e28cf3198602ea0b7c8f102dd037606e896282df1b3c0b14157978e2ddc4b28b630a7222aa0a5c2b30caa0f8c0b740dd81ba150c4b5894712d2259c04084c5110a25140a5881f018a0fba0a5c4c513050376018815712d603744948a1b12ca1a0c0bf8031125225942bc896b07ea22cc28c814a82ff1a2c3d281270abe05fc38e4159898a0a5a0a5c965029605642bc87130d1617ec3d2855f0bba07641768457098a259a0abc15712d1062e262898282af) (ReplayFast.packedGroup 6 0xc3c01886b912d625a404880b512ce0c4418982eb0a4a00fc083813b06ee00ec27588f905da114438787af123d00ee4b3830718ee01245bb8bb308f211b4292893905d600744b5820512d20c44083813b00ba2bcc2e6807708ba02045e38693016a1c5c1fa8d31007e16941bb803b078a330c6798c8d19a6350c48a885d16c61eb4085852512ce0c4449c813b03a202d402489650c720bac00e896900ba17941ee84e306a2258a085c851077e075c2c985cf11e2270446e81d90b5e10dc08a86eb07c9041e05a803f003a25ac1028969012201244b2879f12ce0c1c1878311062605940b5860b122a217442f8639020e0f7435284c907aa17e4364870905f221840f1822d0aba08dc2d286470bca16843c3874e820f25ac00e8205122a2174305896510be23fc31c889d127225a44018165007e1e7c4b382eb0a4a0ec442885e5048e0efc3a7819506da041c06f86a30bf6258a083c165012208a411788ef014e1da43b28039111a18940be40b58a4a24e44b38307021601a418783110d7225a418982eb02d602d41f080bf0762041c14340b5927200744b5820512d20f146698cc312ce0c1c63b8bf10092042c5d98479055a11b457985cd00ee190c4e088dd191a23c42928069061e0c4435c896519e60bac6a18915100602d429f848b124e05640a183f30d9e04340f183290bf6258a086c55d098202041438bc702ce1a4c0b488df054a05345ed40b592720f146698967060e31dc5f88b7702162ecc23c82ad08da173403b86431382237464688f10a4a01a418783110d7202444b28cf312d60bac1028d43016a249c0ac81430eb225242e882b9021a078c08b816106522f1c2fd869316ca1eb408a416b8d7225a4048896b09d623e41d584510b321c3c03c888d0d7a1304225414d816e0a8208acd3103b21df41bd410d861e0c4435c84c104fd02d6203883c80d30c3c18886b902761c5c009848b107901264b3830f06220bac29282970aba01a45bc82950d72045449c8525003a25ac102896912ce0bac18882970d7a157401d80310122017418781d10092245442e806916f21ae403280f301022f1c14a8af313ae2ecc0608487060e31dc1e28cc3062633cc6468cd31a8624dc499860b113a23fc5b1817100ee11744cd88dd016a2bcc0b8869313ae030403b896b126e24cc2928881056216a42a3842906da0ccc56f814d0f02189434286d8816b23c43ac89490ba20ae408680b50fae21342458d3109b20a241bd828d1aaa11a40f9864108de1c443c086c8822b0aa4143848b036a1c5a034c0310a4a24e44b382eb003a25ac1028969052e157402e8af30092245442e81d101222ecc187831108da173403b80690c862fc435c808100ca2f1c34988810b5210a4087811480d300c45d9846d0a4a24e44b382eb040a25a414b855d00ba2bcc2e6807708f20c4435e803b01220c1c63b830f078a330c6798c8d19a623c415d89c111ba1ae40408bc70d26019407987591292174415c810d02d602d46798939003a25ac1028969191a259c1838c7711e2330c29282eb06220a5c35e855d007600c4048805d061e1ae403280f30eb225242e88bb315e617340408bc70d260f14669847908da01dc15d89c111ba012448a885d03a2350c4268d3103b20254465877d089201a44b1416b85d60f1466988dd06220a5c35e855d00760c1c63b8d4317e20a3c0ec8d3111be025435d8784822b08ec4b1410f8f5a11240348b64821b350c6a9815907ea141a05ac165088a258c18985251272259c175801d12d608144b482970aba182c44e87a101220c3c18886b900ca0a54024891510ba1af401d81d1098a24dc49989a10c6a21fc159872d049a0ca41e9888f00ae227c2fd86a503d60f74385809b89960f02034c9a115bd0196018815b109602bc05a822e80bb0f8404d404992d625a401880911272259c188852505d60a5c35e855d062613ac47c82ed077e012418783110ade0e7c30789be8093166444680910762012402e84510e1e00e202fc321006a0432023c61700ce1c8a019c88d135900762928939003a25ac0188bb312ce10244938159098a241c4808c8d040a011c1f083df07b2228c0bb8af319e6182430285f717e2275c2f88adf018225b4297845b00ee03fc32189c10066124c1898311061e08e402f40478a4a24e44808907003a259c2048717124e05644b5806911ee081449b8933008d00ce4b6860118ee00c45d989d7018204a429780770c8623c407f83891a66334c6a184a104d2258c5b185ef054e1b3c0b184fb02ba0f1c4c08cc30065011e02b896702b2249c38b84c505d625a41d880910bca091c0828bc715e6275c10e810f001e0314188802500a6011c249834f12ca059c0e586ef02320c943d2816b00ca0dc43ca80ef01e21cbc32b83cd0c9e0dbc30e85630a1d043e4b382eb12d20ec40188159124e1c5c2628c8d021e00c45d9810515e6275c0608bc712d202446618cf3124e04a438b84c505d6350c1898307061e0cdc2cc870f18ee1ae4650888d15be14bc3b8869308ba170408a815f00f2045c3c488370562019c0ec81cb0bde1f1c364410f806a23540e586bd00ce07f4087411592d2024426086bd058101a60188967098a0bac124834705ca0c4c18886b90b3222341ea89690762024407281cb00d2019c35e810f80f220da02fc6b912d2)) (q (ReplayFast.packedGroup 6 0x8341048382810725b4207871b04f6020a05ac6bd12ce134c048830b07a2222c16e88c480bb00f402080e8805b0bdc386864b02ea1fdc2a2837b110200b2012c939000625ac4a380311766002c679896705d632341028cd31a8624dc4998525001a003c00884c509ae2bcc3d0860b13ae030424380b518ee258c4b48cc3078a03cc4b4896312ce13140e7896b0006251c018800b003a1a9c012867502ee217442f805d06a2037c4b688a704f6103a012c96912d6000c49c800d001e004426b860b0f42259c17585250152258c00186a712d60034007801109ae182c4b3803f08b213140e78947001600741758525004a014c38f84ab035a139442e885f0e1a0d4417b821f12d90096001896312d6251c49c800d001e004426b860b0aee1e2c2208adf0ab21a9c05a87a115e6259c01f8459039e00c40058cf3003a081449b89330a4a13f4373802510ba217c1a88192804b0244353844112d6182c4b384c505d6189c0bb84ab0492225c012838d01d21644091866702ca00142278681039503ce4b28b7900a61734359871f00ee2d8c5e384ab08ba1eb4349885d10be08ec31a88f11382093446e878b0efe161c3ac89490ba206f415c828f022903764b5860b128e223423b80b792d6182c4a386190c3a257447f40b592ce000c01f896b128e07144b289690ece11044b140a98c921c94327409b8d721ecc0dc4069924e19440ac4065924e01940ff881e8007259c2928003013625a4034803112720f145d98bf10016000c4378af313ae03045b1817101fe01dc32189c112c614944b382eb052e1314679896b191a08146a1853b014a14241e9854d091a0f2469884a9080a2f1c63b84c1107a1a4c14088530d72116402983cb0e3e02a40188bb315e6275c06080770c8623c46a1852517ba1bac3b186bb09ee151439b86410ffe03e40ba8163036a17dc3678b7915be09c2054ccc30159026e26c8133099501a60188bb317e224e4005800310de2bcc4eb80c116c605c407f80770c862704292896705d60a5c2628cf312d632341028d4300d22f6c5ee85a90dd61d8c41880470e6e1ccc12d842900760f2c1a78895009a0f642fb86c509ee09a43f08adf1a62119408d85ef18ee05ba034cb631272002c001886f15e6259c5f8820500c601a45f889390016000c4378af316c605c40188bb30a4a259c1758297040a018c2608279178e1a4c46f83c513ae030407f80770c8627046798c8d19a6350c66188dd08561a7c2e881bd05720a3c69881d906f631dc3f081c5051a25c2034c52512ce0bac14b800b07b20ef412482cf11b5018e1e280311766275c060817100ee190c6a180d106160fe45e38c77198602b2023c35d06be1eaa01dc3dd11ce1c7c38380350d7a1d82001c96316c600c45d9846d17e2002c6798c8d040a24e46698d430a4a085c4db807701fe190c4e080471a6225a466183c511ba01a4024842b0136149449c820519e6002c5f880471a6200744b5803b12da25a41e28cd300622ecc5bb846d042e26dc07f80770c86270466188dd0b5e25943bb855912ce13141758c8d1a861fd40ec842b18ee1a7c1ad82e90ba20fcc1bd85711aaa23642398003025202740318b7712ca25ac4b382eb02261eb456f8af30bee17ec1f08199065206fa031c593178e10ec0fb8af30bf60fc41948adf0c4e17dc03181be81371a7c6a980d680d3259c1758af307c217d408283b0808f00c45d98b7708da085c4db80ff00ee190c4e08967098a0bac6468d430712022c1fa8601178e249c0ac849318ee1a4c22f8419083e10744788d3301361b3c03481630c5603cc3d68991008d026e5d989670092237c57984f707c200d201dc9670016150c1eb896b0016259c2628031007607fc2d681f7178e150c4a28bb317e22ddc2368217136e03fc03b8643138225942ac8cf312720bac64682051a861494698809b006200ec0ff854317662fc45bb846d042e26dc07f80770c8627044b2800b1272149405a8967098a251417583e109ba04ec05488d50d7a25a205acaf300921eb42ac8031176607dc5e38593191a002c67982051272350c4b480b5106a330c0ec40b599a632344b387f5078a068c08c84c517e20bac650834f07be0f6466187f503b20fcc63b85710952205a04dcd5302b2101440f84c109ae11641408af300921eb43fa859300d218ac04e816317b6146c27b86cf016e31dc41a835511da1352034c57103aa058c6508969198620d40a5403b8076002c2a18967080a1314246403b8016259c2628543128a20f2005c96b1272259c10285250076150c4a3830706220c3c63b8069013625ac01d8543128e002c4b38311061e1ae44b48091022e157426082a8813725a41e28d3112da002c35c8bb317e233cc4b382eb191a334c6a1827f128216e414a824115e62f1c27e846d00ee03fc3498643138223c466181d911ba0af42d7894911be17443b186bb0f0a0dea042c0bf04fd01260b8896516ee156406e403b8062012401d896d0626259c2928311061e0fd438b8085037201e44538968810b259c29283f502b200c400e8085010609cc11484230b320f5434d40838062030c4b3852507ea056422d8927098a25ac41c81f9010625a417089630a16229c05280df08461f2c1cf805d12ca013404d405d92d600742fd8145065101260ff81fd0aba259a01dc9670622) (q (ReplayFast.packedGroup 6 0x260409988390286131c0af80fd0685050e0188091047e25b40fe840900f6000c4b0413392c6256c37f803112d202440fe823f12da238c0128981001e004c301815f103e1f52069c4db010501ce4b484ff06ea0e52012c96d0f7e057c203862f028a1f52004c96712d202444ad895905ee1e5c1e8892f171a2e2c0ed81e1099a0c1c0e286b901a6050c35e8009060e13344ad895905ee00c45c68b8b03b607841c082cb045608a40eb825d00e601ec33784930a7614fc3b984d480130adc0a785050a1200241838133004a119c29f84d50ea61dca004c1d705be052c29f829b001219bc277414b860e13344bb83548287034c18389690122256c4ac82f70f2e0f445c68b8b03b6050c4ca8397118a009423385050a7e135418f87530fb5034e4ad896912b20bdc04883d1125e071435c8307099a23944b689630dfe20e406988c505a2045c009815f103e18bc3ea82c7028b069c3e6414392d2256c4ac82f70c3e04ce001891c8247259c1f087d08237259c0188969012208fc285895b12b20bdc08d87cb06ee258c2ac8965022a150c3f4411592b625a44ac850b05ee1f2c41c83e70229046e4ad8969006202444ac896b11ca08fc2858b8d17160b4416482cd0982075c0f28117001a258c001855912ca07840ed896702320c4426689db082616b4113811b04ba20e409687110a7e1fa208ac003006223944b48091047e25ac08a82d105920b3426081d703ca045c08d8118822b043408a8bc71a6600c44728c7712d2024411f80a50a16256c4ac82f710ce2ecc2368479171a2e2c6618cf312d60adc3e583cd06ee0dcc35e896309821bfc2ac859f0a8a25944d381db08ba2d8c387831312ce323441987e90196170429f80e3087a2b7c2d881130d2608ec47887591a86020a08dc41301aa229a08cc9630b3e15644b28967099a0c4402987ef096204644528a1510b104664b389630ab2167c4b284cd00a6032c45287ef04320ad208bc4c10d7a0b7208ac08b12cd0436086896707ea13140188969012208fc1ff84c10a16256c4ac82f70215043600188bc821720e448887cb03ae10bc16e83110925041e00188bc820b350c04b40f980622ecc57985cd0d26129403e40a9976602a200bc543002e0054008802b12cd03ce2bd866c81df129446f824b066503a600680151051039e4e3896881bf1ea43d0828481bb183c305827e80df0e54364806f0edd02de27680b70eb1035e10c8806816f1bac21b40b18d0e0be2054c54f0c56049a053c68b0eca1d32051c00312250286307860b050d025e4ba814a8107334c4a483c511ba035a03cc4c5128901a6001891a80cb0c2c260405b85ce207c09e84ce80b3029c04f8836809702ac485403b806202445f8883117662bcc4eb80c1134e190c679892b1a8602ea01cc96b0017002c20480390062131417584af106e027c161403984f6002c20484c5091a0c4418786b8806b17c442f88bc805b13ac28589190fbe25b2012c409098a088a005c947000624b400589650f3e0244018897d08a2244c13d81f703fa07fc42e885f0c72009419481cf0057207c0c5402580061a34012852880530244228897d0d7221a43db402581be2742005c96b006202440ad84d305d6002c20484af067202bc11781ff03fa09ec4c2400b85d600c44a3800b0122056c26984e90d02114c20384050016251c27484d3006202440ad8451003a09bc0ff8930803b02ac058400b85d600c40ad84d3089a113c005894712d5002e2048091000624b4340400392d200ac00e896b0006251c01880290c4e0244012800b1272259c175852502ee0ec4016801b003e00e422881ff03ee0284051805b00b20922016c96b0006251c4b38029127205dc0188091004a002c1758525005a25ac00189470052182c255896702ee00741028915004a002c1758525098a00d41a782f70ec20b3c35e813b03fa01e41d5402d92da08fc35e83bb05ee131401a402b804a002c49c896705d614941f0808900760ec404b84c5103e01a43724029800620e40188091004a00fc00589670a4a00a4262804b003a25ac001802d10ba217c31c802b0fca0d444b1402b803a25ac0018947005a217442f86390056182c01f857d0bf21c241a88962809725b411f83f907ea0b7449382e08057000c016879f12d6217442f8639049a149449c896705d620e43ba800b07ba21cc2628345020a182c02b80a9032e02dc014870b05ee11340f3834f10d6225c0188091004a00fc40f83f503fe25b41c2836d05f6039c4aa8661064e2302014c00b0076259c262896b0006182c016879f012224e401f800b12ce0bac292802912d6000c016803f128e0174220896280531fbc0fa8029005602a406e80ee8077259c02585f4807300c4340815b109500b64b5800300162594305896709a60244012894705d6149414b8065007612ac292896712ca0094175829709a6000c005808312ca259c292828f12c625ac42f885d11f2149449c896705d6002c4b284d310de0a5c012809100ca00ec35e80030c161e8401f894719e600746468205126e24cc1a089a10c6a09343c5877f0b0e00b404883d1055500b663b802d111e263409b850d0cf204fc17e81650e76067c42588d300a100b669883c519a6330c0188bb308da2bcc2e6807708f211742e088dd0b5e2b7c4b280911a861b2401c82f7005a) (ReplayFast.packedGroup 6 0x26457985cd00ee2f1c3498881015a31dc5f888df095a2e2c14081ab0352250c49e847908ba136c5c686fb12b210a467989690122330c38086fd0f22103c2ba896d1a620864238892112f2222406382d1056e038c56f82510209031e40380c681bb0014069800312d620ac100808708120bcc2758969012225644ad86b901ea033c17b839281a7021c06280c3103d021e0028087128e25aa063c50f0fdd021e06980050a86203c06380e712c600142a183c9178e00c45d988670de22bcc2e6869317e22d8c3d687ed08da256c37f8545134e190c0568c77095a2e345c586fb03fa25ac4b68cc303de09fc67984711a6211e415684f312b210a44b48087111a2b7c1288d43012d021e002896b143633cc23880871a86020a069c0050a8602e44c28966818f031c002854301721fa44b340c7800a150c5c581fd03be069414240ad800a150c05689630ab20a2c4b240ad800a25ac4a380b90a860b6c06380ad1245031e4b2855912c502e60028543002603a2056c0050a862e2c062853303520a0204cc29d000900de100803680e717c448d406784c2019c38883b707be259a002c00512ca15644b14037800622f2016c9690a0a08ac0988394804b00c45d98bf10632190c57984db0b9a23743498607012900264b4850b0122229c2a5842d02620e4a002c96903c225644ad82f7001200941e9802d000a01cc018895b005a001427b8bb308da25a4048802507a60f340f08b8d1716076c29f897704a62f1c4d3850503ae0984115827b17e2190c0048c7701722bcc2e6869311be12b423c845d09b615044b1898102ba330c4a6822704ee07fc01b81e50df62564214896b0132259c168809107fe026c2098118813325b46a1810c80e701cc189880f12ce10242668491081e12cc25b82d7000624b43e580cf04cd01ce4b1802d000a2604012896b00120f545c6870f00e6215408d407392da238c3df88090d6e20440d0870511fa15b2016c969004a0f54018809106e60ddc1bf837d06f20c4c4b384cd0006268c4b68115074e026a002c02d12c600843ff8969004a25ac1e683d300122e2c5c687010df6076c0f0803112b201cc18987e512ce133404c8967099a001401889690122150429f8977006e07b412982cd058a040440a896d00ae06a402985d700061ae401a81890142246c3d3864d124a014204cc80f0922103c20484b312da12d40a980ad0132000c43b88bc8133259c18989690bae000c28b88bd125a078c43989ab086613040808853112901ce0048c7710ce00c45d9847908da00b457985cd00ee11745b187ad12c600843ff86bb171a2e2c37d8959085225a40128cf312d60f341e983d512b60f1c0488cc303b607840398977006e094c16882cd178e25b469886930ce208ec56f84db0fe210dc27683150b5e02643058bf104a2195406383570a821744238895912b625a4679896701a625ac42a810681a704d417b8031057e130c04884c51a62142c11f83f507fe13040858106818f25a4012896b1986002463b83d507a60f340f08b8d1716076c0398977006200dc4338bb308f211b40168af30b9a01dc22e8b630f5a258c0488253178e1a4c11d84db00421ffc35d86fb05a20b344b6867115be1fc421b84ad0132182c5f884ed12b210a406e82011a860432056c83b0822054204cc96b0afa144c0814073853600941ea896b0a7e01a42be83dd036501a6307860b050100b64b4802512d60f544ad895905ee2e345c581db03c200b4189896705be048a016c70f06f200b442a8505086603dc289859a805b1c4429f829e804b25a4048895b12b20bdc03980250012258c37f8545000601a401689690122256c4ac82f7073a1a6c1fa813306e61af4168896b03ae13040f28118805b25b44d18d43072a0e5c4b68969006224b420482d1042a22f44b1800911c6219c5d9846d03ee2f1c4d38c7712b2256c1e38cc316c625ac42a802d039e144435c8adf058a031c2d8811303ae1a4434980b904f608ec579896717e202b2034c03112d202444ad895905ee01cc00189630dfe15142638025001231dc6618bb308da11e46a18069004a25a44b1855901320a4c04080d10602259a04cc13312da350c4b4809112b6256417b80730006131c04c8b8b034a05945e3896300421ffc0b689690122256c4ac82f700e6000c37f854501fa1e840c2409981f6102404c8409026625b44b48091000604240a14099829e0e6441c891480d3075c4c0809902ba2f1c4d3845d00d2000c048840907ea10144b684c111c61efc16a896b07b6246c3e683aa80d301a44ad896912b20bdc048839d0d36046c45383ad0752108c22b406992da34c423888e300d2258c4c0896d0f7e238c01881d701322f1c0ae81e51a8625a404886ff12b62e2c06987a9034a1f5438987cd045e23ec43d40d392b6258c37f854501fa1d6c4b5406981a600fc03482d5117a22bc4b5896d0f7e0f6c19487cd0a22206411740d398ee2fc4321894d19e6034a086ccf3001231dc66189690062219c238810d1a62020c04b8741047901a603489a310b5050e4b489a3134904ce36a896881fb11c40048c7700622ecc23c846d134e1174661896917e20a1c321896b19e6043430784db129a34c43f9808281f700844b4809101f6197c41c896d1179009601889690122256c4b186ff03fa08fc4b688e3004a)))) (q (q (ReplayFast.packedGroup 6 0x217442f803112d20c2c26383d10122018c41c89a1007e1d9c17886c90d7200a4016892d08121a7429f8967060e00e445f849280c71cfc41c895680ab11f466180630ae203a41f5811f00a9020e31880ce807700ec0414035807600d2037c03b00dd025e01d8096812b00ec04a410780760fca082c03b1179040e01d875a814700ec05140ff8076245a07ec03b123103ee0fb8744808f259c023835304d1015615c8054809f081c3fb804e80ab19642f585d300a903de5d9847919a608cc15d89c10f062372078c231057903b64788bb30b7e0af40ab40eb898619cc090805481d31b044b4402397661a4c3f6802281cf275c06080770a5d03965d985c30bde1b3c427806281bb2f1c5d9807d01b90126024896281bb2bcc04e824b04a10366699896d0986149c0fd805481770f7405d82ae81a72f1c41f827c817f02fc0884075800a01d204dc5d105a634cc4b68d430712026a067ccc312d20f1418a40c78c2a188205dc96706b20d2205cc96b07ba182c2be408d9072023205ac437000a164a059c8390c3502ae029824881531f0c09940438a161b2407586b50085026e2f387d300a902663ac803b10c500a60148390802b030c00a89be8127004c074405580aa00ec230408f862615fa025c031009501fe2d8827080e71a9c1a8406f800601ca036c031047d019e018822a80c7049c4b3405f80ee03fc2b3404996c6012202ac055025d016e018884880b300c45d9846c80ab00ec1c7404b83a21774049809a8087142c0c140418f4217743a5403b938e25a2014c45100dd009644d85d880471b3c054402192ce1314454401f8156027c0e0401b83fe07f44b4809107a20b6c09286b9098214cc383400b8016286c4b5400b801621544b5400b92ce006c010800312d202440ad81f712c625ac0058bf11062008c00f84cd10be217467980311076330c01284eb11fa089c00e868104be354c10f896d1a6200a40e7805306521ddc0e04029805231dc01d803117662f1c1dc800312ce13341e28cd3191a00143d4829910821d3457985d70cca275c37080c1134e190c15d89c111ba16bc4788759129217440bf8b7911861a4c46f86cf0a9e04d426182be807723240e3805702fd00964b3801b03fa07fc2ae8021000625a4048815b12c613344b5885f006220ec48d8409091a09b4012840912ce01cc3ea85fb016500964b683ff0a160074498401b92c600844b4896b12ce002c00184cd10be00c441d8091176620e4453883704520164025831912da093c275850915e62f1c03981cf0c121734349801b18ee17ec18381c303821ea414d805704ae0bac02d88e70186191a00dc02112d225ac4b3800b17e220c40188837049e2f1c5d9831915e6275c06089a70c86229c6988cc3043a0aec4e088df12d6002c18c801b003e19041e2803a8043258c4b384cd12d6217c018896910760244033802100ce25ac42f885d107201044b48025000624b2020c1cf026e259c266896b12d202440188229017207fc35c80d900fe033c3ce806d0f96017c4c640218652078c010803112d220ec275850b12da17c404c4021845207dc0ff8003017620e44b5832903c600844b381ff0aba13344b480910a760f4c246808f0722033c05a85b70d7100860fb877712ce078c0ff855d099a25a4048883900860bdc05a839300421d8c131804100a601540dc8af3019e123413d8bf116c6018a05dc96d07fe1f2448888b1098209b4029845910ae23ec3a689f30e910196032899480831ddc00189670fde02ec08e804081770e6c0e087a90db5010e0018967009a1fbc1b1804306ce0e6c0e0826d04de09ac34b816504ca1e6205ac9690122259c17b81cb072626ac412810080bf0f7402f40ad81da25a2032c967099a1e32012c96b12ce20e420480b90ab610240e78067006225a441d89671986085409c8025060e019405a40258006350c2858d3112da08545e381cf12d6217c42e8cf319a632344b38031176620e40028c77004a0c3c2ae8117098216ac1b08089015a17ec2f28af316f2063c3a5847908da1734214876900ee1a4c3c2845d1336020c3ac88f10c86173c0878bf0804b25ac3f2850b12da238c2c6896705d610240e78137099a217c42e8839091a0094447838b131a202c0cd88e7022e0daa012c86f12ce0bac6a1850b1a6225b410a84cd19e625ac0488025009a1fbc38f85fd01c9009663b8bc715e6275c10e8031176603042e6807708ba18243f288e30b1a000c1e282f7126a0b44107880d10d600940bd81730c9100965e380bd0a8a1e1c01282750f4218cc4cc874c8173073c2668969012200c411481fd03fe1ae42ae847f0f6e0a8c163827705a21444107888f0895019e4b384cd12d6217c679803112d220ec04883c51766330c5ed822f044e07dc0fe81ff0a162f1c2ae896d1a62000c1dc892d081217c46a1848d058e073c2d3827704f61ae457980b517e20a8c30489d718ee0ab4168838b018217ec288820f05e2269c5bc8adf0d9221ac148864301f202f44e080ba808325a404882f703960e5412c8066807b00f402080f0815b1ea43d089708133000c48d4087816210fa002c00512ca15644b1400592d600140698947105602e40fe80870aba259a043c0dd000a150c0698637000625ac4158201010e10244a382f309d6256c4b186ff0a8a00c45d9886708da) (q (ReplayFast.packedGroup 6 0x266c2e687710c8623c43ac8d430075003e4b5801512d2003c5798089063207f42d3400f801234c4679896b10aa334c6618969078a00545f8800d18ee258c2fd805b055a01645e389a70c86136c46e85af16f200c45d980050b9a1a4c46f84ed1292174407581350caa02742c987ad16c50036007800d006225ac4b480911436000c005809f015e00bc35c8451125a10243ea400f92d2024441c84c70032007c4b58003143625a400784c7125a102400c849307a20cac046401f815a222a00cc30712cd003e41c896901220192006c96b006225a40488a1b10be20e400181cf018a00e40068451001e0c34421400f92d60054062800d050e0a3413f853b0a7e00c44b480910006286c42f81cf0072019c228800f12ce133418880530fde0dac1308368801f258c004896d11c60034001896b1436217c4b481cf006200e406280911072003c1898a150dea259c18480cb05a2035a007c963001225b4471896b002a03140068287051a1ea413f853b0a7e00c44b480910006286c42f81cf0072019c1948777107221644e782d10f7e16543e583090f8a194c0e98045097a0a0a006c00912da258c4b581cf06521ddc0018a1b10be25a401c88390016259c00d80c50022003c4b484cd0622014c22c801f02a20bdc0aa87cb05ae099c0804009843e00c441c896b0c3631dc4b4809100da2154285818712c60f146618cd3002a2fc46798bb3178e04a40058b63042e010410e864308ba136c46e804712ce323426683ff11e213040258af302e21a4c15e89490ba20ae402b896b12d20244036896707fe13042858a1b002a20e4006804d08b21c6c35c897103f200f4146801512d20244036896707fe13040068459105214fc02680190a1617dc02380a50c360f3407180e100120c4c35283dd00ba259c16886af06d60bac273405d8f961f140e9836700e10026146801512d200c4048806d12ce0ffc2608459105214fc35c804d099a029428587ef06ce1a5c3e280090826124a01ec395007a0e7c1d084e680af2b7c072813500ae25a4048806d12ce0ffc26084cd014a142c4b58015009a017422c87ef105225c4244853f051a0364213843503ba1f1202bc2f703961f2c08b82d1082610b41888053121a22942688574801b25a41ff809100da142c0c381cb025a045c071800d0622014c3f3404b812201b41ff84c10f8202fc3c7404792d20244036850b111e22343ce844b05921302020c0311766085c0608bc700ee269c0b88bdb15e6084c18c403f813a092c42340398a1624b42f8896c806b17ec4b1402f861625a200ac01512ca00bc2fd8962805f00bc4b6801512ca251c001810510ba217c01a807312c500be4b18cf3002a25943d189690a160244661894700622ecc23c846d00c2334c47283c518ee17ec4b38c8d10462b7c2d8806d011601dc5e3845d000600e4349802f04f607fc066402f845614dc05382b11066136c47888dd0eb2252404d8105005b1ddc194402988a21f7200ac96712c600fc4a3860b0f4200b44b68003099a022c4b480910a16029401c83ff00da00a444e80150052258c016896d128e182c0188969012201b401c850b007e1ab435583290dae028c3e180a9036200cc20486c90896072c35e806b04f61db200ac83f103601040338015006225a4048802d12da142c26683ff0082019c01489470c161e840368039011600fc001800d039e0c44029802f0f9209d40238911065223ec42b874c802b045c0dc86bd03a200540c3844b0bca0d2c0e583cd0f86223c3a58165009a21742be876b04ca021c450889f1042080a023c9690a1602442cc80a90fba00ca020c6b904f60c44207402992c6251c3058969012200b44b6850b07fe022c266800306261f943f1840f04f609d403380290d4e1aac31a83290082012c4518263103900a6016896d12c6022c5e3896900621334189840f04f62d8c10b821d1766030429f8947005200e464680a500c233cc6618d3318ee20fc0698adf08ea11746a1886f05d60e241fa8af305ea12ec35f812b008e17041538881016a13b401d402d92c6000c0148c7700622ecc4a381050206217c42e89691986334c31a83c500c62bcc4d089d7000a2b7c060846b12ce323401c8cf300ae1f9424185f100e604fc5bc8d43085220cc4618383021e01dc11d845d09b623c446e81070d9e00b202bc10312c6018c4b4896719e600e40018947020a002c646803117662bcc4eb80c108d6217c42e89a115be00fc00286350c16330c01488e30fb231dc03a820b0b1a17ec2c2805716f2230c03b845d0162142c1108d431a622f6c17586b3178e1a4c44084db11e202e444786c9017a01f405b803a8173015c4b387a1000615f405c880b033a18f4273818f09c20daa058c02912c601d410580570006251c082885f10ba18d430585850b1a073c4b489670072133401f89a10f4220e447187d90896223c2be80b9033a18f417286b900ce194c3a88841133101d603189470206258c4b48967005233cc01c8003020a32340188bb315e6275c060846b10be217431a89a115be00141e28cd3198631dc2f8832900e604fc5bc8d43085220cc4618383021e01dc11d845d09b623c446e81070d9e00b2031c9690006251c082885d10be258c4b3886f06260a64044855d03c602c44ce402d96c601d2014c9630006251c472896d020a) (ReplayFast.packedGroup 6 0x24241800f0ae60c1c05d402992d63234018801517e22ecc0068af313ae03045b181710ee2190c661842a804f32344b5801517e2003457980311766039c3218027198610aa013cb63003725ac00a8bf1001a2bcc0188bb3178e08940774017802e25ac00d896d00120054307827f0a86000c082401b92d600545f8803117662f1c0068af30bee2b7c073864313ae087415d801712d22d8c11280ef09e60004307827f01421ea41fa84c7114e142c66183890a8633cc0048003020a34cc6a18027006202444b580150c1e005c13f85430bee002418984890b321c3c28e801b0065009e249831718ee13b401d85e312a20fd420e84810671006e3648028802f25ac4fd860f0012000c0fe81ff003603f42758017062616644b4809105c6036c01381b8802f25ac00a8bf100622ecc5e3800d15e617dc56f80e70c86275c10e82bb03fa07fc0018009003600dc4b68001098e00bc63b84db0712258c6a180fd09d634cc06a860f19e6240c5b1822501de12b44b48cc3012207bc04b803b01ba178c5bc859d0f4a005c0a480fb111e17e436686d10dc6010a017c2db062d006e4b5801517e200c45d98bc7001a2bcc2fb8adf01ce190c4eb821d057600040178b7901f213cc2a1860f10e221e40ff81fd19e6259c646847f0fd2157426687f512da34c401687f912d2330c275801b18ee00d40dc80dd0196086440488b91aaa350c04b40358192000200dc1ff03fa000400d402f8a8625ac000806903fe07f40dd896708fe157401684eb0036150c00081fd03fe259c2ae87e912da11fc017800112d621c443c86090c0a183c06589630432003a017c4050d71006e00d80f5099d00064b3896900020c1c262896b005e00042a185ad005a0cac3dd402f8012000c082896d11ca00060008962803f25ac00a8bf119e613ec0a386eb017a027404b400192d600545f880311766003457989d7018213f43b8864318ee00e401e84ad12ca1ddc471801f198600bc0678969012200d449e89430a8617ec3d280090006011445687bd01fe13ac0008191014e19fc113856d082e10c424f89668003003400085d712d600e44b28c770bf600d42a18943127a25a4661802f00622ecc57984fd002a2fc44eb80c10ee2190c00f80cf0eee00f425680450f4a350c024400180720024001896518ee00344b585fb006a150c4a1893d12d2330c0178bc700622ecc57984fd002a2fc44eb80c10ee2190c00f80cf0eee00f42568045115a03fc49084eb0f7a1f8c000803f15be238c04887a519e61d2c0c78d4300921aec3b4875f0f12019c04e81fd098221642878c8d19420152024c8e318ee33cc33e80490f7a22b44b587e30282003418181cd0bd221c40bc4049820e1b3c6464045812200343d28cf312d6000c37c81c903a217744ae818f0302259c6468d430cfa1b3c262854f020e03a444d85d1009e0254698806d0f9100fe3bb800d12d617ec63b87a519e600240018503067a072464685dd07461b3c0c786191a8619f43318106807b25943bb88e3006a00344b585fb178e00c45d98af309fa1a4c3d28b77002a2fc4004800511be01fc56f85030b2e22342fb81c90bba0e8c2e386190db20f3c43a819c807300344b5803117662bcc00a8bf10092003401c8adf191a25ac2fb8965198600bc4b48c770f4a1b3c01e80e91292153c44d86b102ba03ca01ec00d12d600c45d98af309fa00545f889d701821dc4321801f198600bc0678cf3013500e6006896b00622ecc57984fd002a2fc44eb80c10ee2190c00f8cc3005e033c679809b000a00345e3803117662bcc27e869316ee25ac00a8bf100fe330c0178c7701d2195406e402f98ee25ac00a8bf1001a2bcc27e802e806b330c5bb800d15e62d8c3d680090006041463b896b002a2fc40188bb313ae030427e87710c8633cc002803515be1d044b38c8d01ee03b404d403598ee00345798031176625ac00a8bf10092275c06084fd0ee2190c2768bc7031a2d8c5bb8693003e33cc01a80e9019e026a01ac00d15e600c40028bc700fe00fc32a402f991a259c0188bb3001a2bcc4eb80c1178e1a4c3b880f0805b002400182d901fd008e0fe813c802f25ac00485990fe608444b9400f8eee238c19f81c8801b003c2a18009000604144b6800c801f25a4044800f002e15744b34017804625a41fc896b002e25b400a8009006e16e2011c9690112135c007c96b002a07f4042400d92ce25a4044809100da07a2004c031176611b44b5801517e200243218077001900264b1896b001225944b48855001e252400a8bf100622ecc23c821b078a330c6698023001225944b580b312da1ddc1948034804731dc26d88dd003233cc04d401f92d600545f88031176611e410d89c0801f258c4b5800f016625b40048965003317ec016400f92d6330c63b84ed006200545f88bb3178e003434988df0dd61d644788c8c801b00245bb80051186085c5b1400992d625a4007832903c6002404485a680132bcc6798963001225ac007832910aa334c6618969078a00545f8800d18ee25b43bb805b055a01645bc85cd0ee2190c26d88dd178e00c45d9869312ce323447882bd1292174469885af01d604d401187ad16c5003e005896b002a2fc40068c7700b60ab402c800912da34c44b48cc310aa33cc0078bdb0ec61aec41886eb04261e1418c8af3191a))) (q (ReplayFast.packedGroup 4 0x1b3c49080c510a6116402987710c861fd44b184cd127a250c0078d310fb233cc5e380231942328c0b6814702ba007c2c3860d017a0ccc0d7803b003a001c56f401d8bb6057400b800112d6003401888330cfa01440ad801d004a0702011c01719e625ac0068107013217a405e401b991a25ac00a8bf100622ecc0068af313ae0304017896716c605c4002805f0002150c049893d1286003c69880270056207c0fe828b0046037c63b86cf019e350c00d8d3119e61b2c04a85d112921ac200dc833198600ca002cb630036001456f4035805e150c2758967005a00042668c8d00621424282896b002a024c49e8943001e34c40138bf1178e003457989d7043a2ecc40f802b044607f43178c77050a140406f822116c60ab414d836517b605c402085c10d26190c46f88f10d9e020c661803399e616bc00b896b001a153c07485d101d604d42f1889b0c961fdc6a18094805b00042668311005900be0048003020900a61bb89670aba02ac35e400f8012000c082896b0fb2003c00080150a86024c3f48966804f009c56f80290009003e0368968800b25ac4468001002a2fc40068af3001200c45d9800500062f1c4b18b6311c6165c0b8869304aa237c3d6876310622de400785dd036e031c36686d109bd003e3bb896b0bf600044b384cd002e) (q (ReplayFast.packedGroup 3 0x240688964801300144b6801912c5001e4b38001002a00c4002896d03ee02441438235045613ac003885f00de073c12181f9048a090409d40078002005401881f7050e08d4122824100060ecc204871712cd00160008031012207dc2a5823500020054048806d03ee0a1c06280c30982155416482a312cd00064b3800512da00044b580150b7a001c2a180930fd1001e002896d000216f400b896b001212ac1ee821f12d2142c1ff8029008e061c04780210492072c0298116800b25a46a180311766003457989d7018225ac00a8bf1005e00d44b38b6302e2017c0138543003600b40678cc3000a323400081c518ee) (ReplayFast.packedGroup 2 0x25ac00080050026259c4428002800b00044b3800312d202042ae40038006259c2a18079000225a40018081000a259c00885430055001600080030a86005426083ee800725a4002896d000e000c08240078002259c00489650016001c00684c100f613342f6400d8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8044000106000008400008000000000000880048000001820140020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8044000106000008400008000000000000880048000001820140020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8044000106000008400008000000000000880048000001820140020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 42, 44, 53, 59, 60, 87, 90, 103, 107, 159, 178, 183, 205, 206, 212, 230, 234, 243] 0x8044000106000008400008000000000000880048000001820140020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
