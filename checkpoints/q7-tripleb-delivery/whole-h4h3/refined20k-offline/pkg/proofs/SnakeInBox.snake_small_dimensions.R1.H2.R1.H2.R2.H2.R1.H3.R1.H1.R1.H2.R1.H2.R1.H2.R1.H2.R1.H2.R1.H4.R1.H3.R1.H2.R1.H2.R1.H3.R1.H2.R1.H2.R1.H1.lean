import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1696cb29a)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43584d) (leaf 0x123896))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f899) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722844c889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235462855)) (.fork (leaf 0x1ea1d439855) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1538f6)) (leaf 0x1822f45689d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0x10716f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1111a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1d234464889)) (.fork (leaf 0xea19422825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x104a07) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 52 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1726dd2a0)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae34c63857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x79072)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1887092ac)) (leaf 0x118a2f)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2744a815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0x121812))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x18624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 61 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14f86e)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21842c857) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1b43584d) (leaf 0x124898))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422744c821) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca35462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2744d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x181efc2a8)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc21742681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436851) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x112a23)) (.fork (leaf 0x1131a7) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14227c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043e841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1776e72a2)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14224447889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1b432863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744d88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2b5)) (leaf 0x1c634c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x122894))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16b6cf29c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xb215c2a819) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x114a27)) (.fork (leaf 0x1c22844f891) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f821) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e2744d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc39837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x1da2b45288d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x154878)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a625449883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466891)) (.fork (leaf 0x1021c43786d) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1518f2)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b61742d84b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744d895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c456891) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18bf102ae)) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d857) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac3184b) (leaf 0xce595242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f636c6985b)) (.fork (leaf 0x19224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x16fed829e)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e821) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1111c5)) (.fork (leaf 0xe619431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10813d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1762744d81b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b875) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1857032aa)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635469893)) (.fork (leaf 0xf61d439853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21a432829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63746d89b)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x179eec2a4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224446889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a232462889)) (.fork (leaf 0xda1a432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x17a2744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1322240c809)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2bd)) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x1b22644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1d439865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2dc59897) (leaf 0x167ec829a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 57 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 52 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14e86c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842f85d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22e44c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023c460881)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17def42a6)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x10a16f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d432825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63b4758ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f42e83d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 53 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1736df2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xba16c2981b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ce35c648c7)) (.fork (leaf 0x105163) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c456891) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15787e)) (leaf 0x2023045e8a1)) (.fork (leaf 0x10815d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ae2644b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16eed629e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21642b849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xd619431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x184f022aa)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120890))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x14227c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f63746d8d3)) (.fork (leaf 0x20220438861) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 54 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x152874)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c416829) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431845) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2b9)) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da39452865)) (.fork (leaf 0x13225c4a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d439865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ea1b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15623445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16c6d129c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21642b849) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e899) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e851) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x87)) (.fork (leaf 0x1da2f45688d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x180efa2a8)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742a84d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437851) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1ce2dc53827) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 59 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x176ee62a2)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be35c6789f)) (.fork (leaf 0x10d18f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219431825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c456831) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x18ff1862e)) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac3184b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f636c6585b)) (.fork (leaf 0x19226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 63 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x150870)) (leaf 0x1822e45a899)) (.fork (leaf 0xc21642a849) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x11218d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61cc32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e43a869) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15687c)) (leaf 0x1121bf)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0x128820))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21a432849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x18622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 57, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17aeee2a4)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21742d84d) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16228448889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c234467851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d452825) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d232462889)) (.fork (leaf 0xd219422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x63e)) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1cc32855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2dc53837) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(finish h)⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1696cb594)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21642b855) (leaf 0xda19426845))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2444688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844f899) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x10aa13) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22844c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f460881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17d6f32a6)) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d855) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c48851)) (.fork (leaf 0x108a0f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1171a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62d459893) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 52 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 58 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x172ede2a0)) (leaf 0x1722d454839)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b454831) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x188f0a2ac)) (leaf 0x2023045f8b9)) (.fork (leaf 0x10615d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3a472865)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a432849) (leaf 0x121892))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18628c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14f8ee)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642b849) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844e891) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe61ac32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62744d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15587a)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742a84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c436831) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15229c52889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120810))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17e2844f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043c871) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1776e75cc)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a232463889)) (.fork (leaf 0xca18c22825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x17a2844e895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d459893) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x2b7)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da39462865)) (.fork (leaf 0x16e27c4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 56 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(start h 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16bed029c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642b855) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c48821) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842e859) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea35462855)) (.fork (leaf 0xf21dc2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x15a2944682d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1548f8)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1742d81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d6394718a3)) (.fork (leaf 0x16626c49883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466891)) (.fork (leaf 0x1021c437869) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63bc758ab)) (.fork (leaf 0x14227c4d88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62dc59833) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 53 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1766e55c8)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c4f85f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219431845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b448831) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18c7112ae)) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61b435863) (leaf 0xced96242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 56 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1706d929e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b21642b819) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1181c5)) (.fork (leaf 0xe619431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62744d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x6604c)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x185703604)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c51863)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc31833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a452889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2844f81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63746d85b)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 60 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x202384688a1)) (.fork (leaf 0x1a224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234467891)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b232462889)) (.fork (leaf 0xea1a432825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15222414809)) (.fork (leaf 0x1762d459893) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bf)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1422644a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622b45588d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14e8ec)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10c147) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f891) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32462845)) (.fork (leaf 0x1021842f851) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc39857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x17a2b45288d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e6f52a6)) (leaf 0x17a2d45683d)) (.fork (leaf 0xfa1742d84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16625449883) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344668c9)) (.fork (leaf 0x10c16f) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca19422825) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646a859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 53 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x173ee02a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b61742d853) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1578fe)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10c15d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3a472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17e27c4781f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f636c6989b)) (.fork (leaf 0x15224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xda19416825)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16f6d729e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21642b819) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744680d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10e1c5)) (.fork (leaf 0xd619431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10213d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x106a0b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x5b036)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x184f02602)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1d439833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x20220438841) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(prev h 60 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1528f4)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846f8a1)) (.fork (leaf 0x14224446889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3983b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12222408809)) (.fork (leaf 0x16e2d459833) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2bb)) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea39462865)) (.fork (leaf 0x1422644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d439855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1161ab) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3344684d)) (.fork (leaf 0xd618c2582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x107145) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23746d89d)) (.fork (leaf 0x19623445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2cc53897) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16ced229c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x124818))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e821) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1da2b44682d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1816fb2a8)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21742a81d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13a2644a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1111f7)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b6334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1be2844f897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043e871) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2d4598a5) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x176ee65ca)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xda19431845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17a2744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3585b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2b3)) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1762b45582b) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61bc35863) (leaf 0x122814))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(start h 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1508f0)) (leaf 0x1822e45a839)) (.fork (leaf 0xf21642a849) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11518d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x72064)) (.fork (leaf 0x1822c4568a9) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1568fc)) (leaf 0x1141bf)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a432829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be27c4d897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x14624c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x153876)) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e234467891)) (.fork (leaf 0x10616f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x102a03) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d459833) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22644a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0x123816))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afc47e80f105750c360bd82bb118e21d447f430b972614cc1624309920e244447e4307973623ec62d88f8860b26fc5d64193a092064c825410f821a043c3c842f78d261af217acb99048a09da10cc21917250bce4218b9485e3040c090817a85cb24b44978bac85ab04140bd42cf90760b3a13dc27b173109de13b8b9885a7064c2d042d190f623ea167ca030d2e1af2165c31f063205ba156c32905590b260c0872f0ed61ca2128c18104a21d2c394428185022fec13d42c7881210140bc42c584262e4a161c81d0f4e219a160c92118ae249215ecba118ce2c7a15dc931125605ea159cb990b6209340e58276855f26cc15742b1874a0e9c0b742af936e05ea156c32302dd026604c87de854f2cd4592856e8537253c4a981728533159c14bc3a1073e05ba0a7cb9d1322053c4ca4295872a0e4c0b74293a0da41f20fdc1fb1d350a460fd8e98850707ec74b427583f63a52138c1fb1d2506660cc8daa84df06646d4426b8332369a134c1991b49099e0cc8da28347068c6ce42658346366a131c1a31b3109860d18d9684bf068c6ca41a7834e35fa12ec1a71af9096e0d38d7a84b3069c6bc4257834e35da12ac00b1add094e0f08d188497078468b424783c23452121c1e11a2509060d28cf683a30744673423d83a233920e9c1d319b107960e98cd6834333240f281a1197508de0f28cb6813f2e1c04f406f971601ba028cb8700a108ce4568a96845b2e3c05d820b88fa04e2104c88515522a02103c17f0cae25643264201827a2e3a0fecead115e3aba0fdce8f00023a420f6c80d101e2044409817b1292252c5d641eb841e2e4a0c6cb8b0e9a06320f4cb01154107566778cf1039319845ca41a79ae606046ba41a39b22364c3a6419f9b022fa46c1419d9b5a36bc0cdc1c5172506666cf818b1b4103e634c80f9173102e66af8d5d17c634ca005c00b1ab23522005c1e90172078468d81d91a1a075467e81d119da06740cd819f0346069c0cc800b20f641e463e400b8016322a0ccc1991931069e0d38ca28347068c658419f833e33020cdc19b19a106760e48cde817307840ec81a503a2074c6978d311a3a347c68c8d091a1633fc67c8ce719b207ac0d0819d197232ec65a8ca90172329a0f5ccc9198604b45c741e983c207640d28d431a8a34cc0f38d2b1a32342c67b8cef179e33c20f3cd331a3a2f6c68f41e583ca32940be8ca683cb067465441e19a1e060c68841d9834a075467d41a583b207840d281a1033a332c6668cc5197232ec65a8ca9016a329a0f0c1d319b507660e88ce883ab07540e981c919b907560e88cea83a7334c0018cd483a333840bf8ce28393066c0d28cce8337067c0cd8cbe833f068c0cf8cae8347069c0d18ca0834f069c0e4907920ee31ea0e4c00b1911069e0cc8c96834b066c0d08cbc8337067c0cd8cac833f068c0cf8c9e8347068c0d2907720ea31e20d2c00b190d068e0cc8c948343066c0ce8caa8337067c0cd8c9c833f067c0d0907520e631da0d0c00b1909067e0cc8c92833b066c64d819d033e41c48378c72833f002c640419d8332323a0cdc19b033a41cc8388c74833b002c641419b992206665c58c8c80172e1c63f40098012309c00541958012309400541938012308c005419180123084005418f80123064005400780122ffc0054005800a2ef4003418b800a2eec0034183800a2ee40034003800a2edc003400180022ed4001418180022ecc001417f80022ec4001417d80022ebc001417b971a2e245d4417997162e1c5d3417397122e345d2416f970e2e2c5d1416d9702002a0b5cb13001505a6588800a82cf2c2c00541659476002a0b1ca3900150586461800682bb23040034159917e001a0abc8bd000d053e45d8006828f22e40034145916e001a09bc8b5000d04d64378002826721ac001412f90d2000a095c765000d049e3b18006824b1d8400341238ebe001a090c75d000d04763ad8006822b1d6400341138eae001a087c755000d04363a9800682171c9400141098e46000a083c71f00050416341800682071a0400341018cfe001a07fc67d000d03c633d800681db19e400340eb8c96000a074c6490005038e320800681af18fc00340d58c7a001a069c63b000d034631c8006819f18dc00340cd8c6a001a065c633000d03263188006818f18bc00340c58bfa000a061c5fb000503062fb8002817f17d400140b98be6000a05ac5f1000502be00385ef000902b600385ed000902ae00385eb0009029600385e90009028e00385e70009028600385e50009026e00185e30001025600185e10001024e00185df0001023e00185dd0001023600185db0001022e00185d90001022600485d30015021e2e58008810b172400440838b360022040c551001101fe2a7800880fb1534004407b891e002203cc48d001101de245800880eb121c0044071890a0022031c2cf00010186165800880bb0b240044055834e0012029c1a1000901160cf800480870674002403d83360012018c199000900be06b8004805b0344002402b818e0012014c0890001009e0428004804b01f4002402380560002010c0290001007e0028027000d00760028025000d006e0028023000d00660028021000d005e002801d000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x15c45fd856a81b3060c06c44cb8ade2e82264c5671741131e2b88ba089831f8c5ca44bf8fc22e5225ec7e7172912ee003886687870f0c5ce44b9800221ca25bc191162912ce00288c4832b06542e344b183061a1a257c997173912b64c98b9c85af000416b44ab932a2e72254c0030c85129e4818b9a892324045cd4171830205c21e0c3c117390f161e28b9c878f0f1c5ce43cb87962e720c7c18f09210f261e48b9c82ff062c3b3409182fe02421a7c34f173512960be8032869b0d345cd4317800a0c5a251c1910aa908461088b9283ef07dc5c841f183e22e420f9c1f3172107d60fa8b90893b060439442cd800e0b321abc35717350d461a88b9a892f1e445c8448f8f322e42246c8f91735122e3c98b90891323ec5cd448791fe2e6a242cb1f174111d63ef8b94827704ec5c7413982722e3a239c569174109f613e8b9884ff09fc5cc428185022e6212dc17f0c99091e4198b98801300242e6404d95ea0e9453e404b809a012c5cd86191721074e12d82471ace02e46b48b8f1a92353469b81d31a3a03e468f4247848e352209acf53026a3d520f7c1ef17210cb6196833302dd11be41c865f0d8111ae24b816e827f04fc5c74469938a27345d64435886a331a123c2471aa110a6214903c88cb10a481d41d583aa33ca210c4211a05118e5ca865d08b9118647e8b9a88bb2e5440887e288b74044581901286ef3c041bb8f0288b338dc40a8e38889f2e5440787330fcd112e7a989b91ea9111e0028178887f39d41208e72887b391471b8e3917f910de78089331e050d4e1a98b9a87df2e6c1ab8bc106a50ae617683c280db01b45c7425585760fbc0bd4217842e2e4a0d7c533035e13f2125c76b0ee205ca120cb8f05722e4a100cb99051209e20f3c24f049a05ba0f0cb9b019e035c47c41d982fa17fa0d3cb9b11962b9448141a5972a1f9c62187e283471cc43ef419f8e92203c402419992b225540b94143971e08045e881428253101c2018baa8017067c21b8199034607446c781a70496090400581a503b207846b78d7103ce04a468f8d5f0d5233c2094ccf71a16095468e8d5d19fe04a45c742559a32341c68b8d2d1a7e35246aa42418482349c12a80b91a75092e12a80b9049634fc6ab800b1ae110de0ce8db8833f37346e584371b76067c6de443783a2362c132826f04bb06746db41d184ba10dc1238d5703a2092c6a044379ada091c6a88d48848f074469e8d3b03ce074e0d08d2283a306841208d288343091c21b843d03a2074c21a81a0887b075467a44378842341221acb8f198601b466244339d02001c74144319d76001475e442f9d9223a4765442d971e3e3c2408f8c885710ac8038af7200910ae5cd842b200a2be4803442b972240142919006885340dc1d29034884f41740ca905e84a7419400490668497090469682530842076468442418496109c0ea8240884f1084683419d9b5a06745cc87731b5d109639c87de88472e4c10f805f0589108667f80bd1a0110666ae8d5f0e2e1c440bd42139df63c3c7888f011e063bd46078eec841f2e6c46a8a030c1223ea01ecb93041e00f4109440b82f6060c0bc44099736280c5cd8613119e23ea1fcc2ff065a0b5a1f7c88312050fb61d28b170ae10fae408880f05750f5649a83d487d319643f443e78fca2e521f0c7390fc90f5649d817a87a72b9c56d43cd91960efe5728ada87030e044998b9a87732a0462a8a82876f263c5ce43b58fba2e521d9c38306fa05e2059c0b302f10ec62b68ba0875f2e440dc850f03e10eb65248a4b02e50ea63ca8b90874f066c3b78b98874b2ccc5ca406d80da2e4a072c0e501ce05ba1d1c4a1093e05ba1cecb9d132a31544cb439793222e721cac57d092615ca1c8c7130e2a2eb21c5caab154e2a94554817b0e1a1c3c5d643759fc62ab47f24319939627440bd4311987a27c2187cb99055206ac140430d87120c62179ca1b144e2eb2167c7a90f4a2eb210ac03d02f105064678172826b27044de817a806b2fac10a4025955e2ad45d64023861a2e6a010c023004200941888035006d03a65298a5102e500ee46888fa807337a46ff403782822e3a01ac023006a00dc01c8311004a00ec010817d026a2e6c5c88aeb05e604745c98a0317362e3c1ba847709022e643b488c9059e1a5c074413393322e72074c9f101d204cc0b9413597262e6c5018b9115d60dd45cc883b061d04ce5cd8133026a23ea187c8c9059e1a5c187427984f22e621bcca9b18ae2a7a197c32f17210dd65c782a902850dce5c8810f065e20221b8d01d0322407a1b5cb9905460bd21b4c4930ae10d9646489f086b73d4c2058f5486b33f8c7f28abb157a05ea1aac143171d0d2e1c4856c817b02f45c743439e4a3cea1a0cf9b031e3e7219dd045068104f65c782a902790c46011803500720c4401b8b93004a00ec010800306860cec5cc834b05522e3a1a5c02306220084012820086772e6c5c88aeb1406232c47e892b10760cec0bd80f10d2e1afa1a4cc130add0d16249856886872e6c5c88201171e0aa41678b98862b0c540878a9c8327064c82843418326413a19fcaa7154a2eb219ec8d311f50cee5c8883b0eda04765c88795023a1e4a184c30917350c5618a8b90865f04940908790821f043c5c843198afa15aa18ac12702461e42189c73502f50c465e88b8e861f)) (q (ReplayFast.packedGroup 6 0x121663884848bb314fc27085411eea150c14185d88bc320342f04589901e16220d3cb9b1116069a2f3c739172117961448b91051e0f845ca412382460f9a2f1cb8f055204e22f0c8131759177e7a58f608bbb3a741778e9e8bb72e6415481c304ed0c0618082d685eb0a9417a40d18916034424745d98a923ed42e885d79f8e17567ed8fee8ba722b458089268ba313b4216819309ee097419d82528b9f2e64144830e8b9b20440bd45cb85562eaa2e4c3310656079a2e3ce151c5517163d584968b87118462884868b832e6c15d817b110a069a2dfc8110cd6201a2ddc00103cd16be5cd860f08c2165406b8c310d8516b6329825a8b5729f40918a8484fb2e6413b8bef04f90ea6308846101c60ea22d4cb9b15ca222c2d3c48901a6129a2c9cae5147e164a2d1c509035d16865ce888b16620e5a2cfcb9b0c262bd424445298a5213f22ceca110c26166e32f88430d7916665cc8287053a0a022cbcb8f01ee0aa409f459581ae034c35f40ff88ea03fc1f345938ac615b2177c89105de2e72261cb070a66247225ac4b50986131a2c7ca830ac6033c06a84968b172e6c2878049069d16263a488088b0b2e440f88be703ed0bae5ce82eb080a0f2a2c1c60903b106d60da816e8b0311dc070843886070b5c1c88303123915fe0d4817089bf2e7432b8b31173a222c26f4571960e14cc2b7c17b0576228c493456d950a2a0c442873702f5055e541815714f915ae1f582bb0ad31cdc25f4567948629140b9456590fa12e212ac2551735157e43d84d68457290c2af4225844a08ac163456395521586555817a806b2e4c01a82c48abf21fc26b446b892a11aa2adc2df05ad05de0bb81f48ab30b8c16b4557831205c22aac21b043e05e22a9c0f708ee10e22a8cb91008e087c0f94337807e071c2524335866a0cdc0b744eb914e12e2274c4e913fe115c5ce44e9940a2e6a270cf611ec60d6c7a38f291e65137e5ce89f9072d10867f3842089bb3efc7e942759f5e3e0c13a44db9eb23db2241cf2f1e9110fe7978f4288673c1c78e443183fa3bc2217cedd1de110ae76e8ef6885310cc21744279c7a394a205ce3d1cb10e0e7088e2686fb3844716425784ae37fa019c0331bb50b0e6e08dda857f00cc6ea42719b823752130c23d087e3c2211ec1fd08623bca0fec1fd047a09841388ea483fb07f476f423d857e08f42758e6a857f0afc2748e54857f099c2708e3e84cf097c26f8e2884bf097c26e8e1284bf095c26d8e0084af06741338dea833b00cc12f8dd68067095c0ce8dc2801f003c006817d00ce0b2c0194007907a001c1614265870624e44a1837d081502a615f80a8814f120c0534073890601ca02bc48300ad06860d0826483cb06846a681e50856359212bc1a104ae109c6a7437186e210a227dc37109f513b627684fa8a9f3f847fa454d9fbe3fd22a5cfe11fe515267ef8ff28a8f3edc7e645439f6e3f2a2a0cf79052114fe7a88f668a7b3d3c7b3453b9ea23d9229bcf4f1ec914be7928f3c8a4f3c9c79d45259dfa3c4a291ceff1e25147e77f8f148a3709ac77441fb9cbe07ea28cce6103f5145e71a8e488a2b38cc72445139c6a392a285ce071c39140e7048e1e8017002c6fb426f801637d2132cd4d04ad068613281a11a4909966908d3884a7414c129425da0a641620e8c1d11bbd08de0e88ddc801707440058de083a708dc6e241d18a060974137826503a607446c64503846e3722280c2371b8d094e82a82528327411c0c94429a06610a227dd03108511196817846489ef40b42324371a0060dc2276d00106e110d67ff8434885b3ff421a44219ff61082148cf8b05210a0e7c4828286833e1c1a0842d1f290d061a08fa2887f3bbc218c1fd1db509ae755826a84d33aa413442639d4e098a217cea304c107f6138842f08623a840fe8eb0886310c475f442f885e3b320fdce7103f509667378258848739b412144339cd208f2138c4eb04e210cc733843f1ced10ce2198e8489d73944274ce3b09c3389426fce0f09bb37f426dcde704cf374c12fc19d1b7d095e6b181e4833b10ac0ce826704be36146b08256833b06746d8442b9a96109e6908d3483ab32d40ea429399660752129c29304a6109c831425384a641aa149c2930856109c830442b84a641a21b8c371203610ac807437186e2409a21ac435203210ac806443586e24092210c421202e10ac805442186e2408a148c291085a3e62148c3411f4d0a0e141842d1f2d0a0e1a08fa484eb09d42168f9284eb0d047d0426b84d609d40fe8eb884eb10c4763426b885e3b52134c26904d607f475b426b88623b12134c42f1da5098e131826903fa3ad2134c4311d85098e2178ed084c3098413181fd1d65098e2188ec084c310bc76741fb83f6098421f8e7e84c310cc74642598522096421f8e7c84b310cc74542438506090c21f8e7a848710cc744423d84ea08f421f8e78847b10cc7434237846e09ac0e98d8904c508de0ce8db483cb0794134826104b2361a0f2c19d1b650756121842103aa08f40f282370869136639e8b94890312045c742999742164414c44d780022364454887287f31fb43f58a96872300041fc4369974215f41b4430d97420e242be830d17f615c21c5caa5154e0e441c541e9860607a2269c40117a20fea268c6bf18661b12267cb950fce30d43f244cd9742) (q (ReplayFast.packedGroup 6 0x19245ce46338c662e4a2e1c5c3173508ae4aa822a8ddf16dc1d28b190761066e0b5819b105e09da04fc1c9013d02760e48b8701390b0e21482c28ddb0cfc1c5883f0d811bae47388e502e51ba63668b65174100de5c7803717ba04ea373caeb028d1b964458ae509111b8e03e8baa8dbb197c36e46e18c1e124236fc3a305ad1b764458b3113351a6e4458b9a862327c4188869b04f51b6e7ba82828db301a425246d7818e1b0a242c48517411b565cd8aeb0c261222242c951164a1ed424240fd81fa05ba369c14702f50f0e5c8860707851276398849c8da32aa44528a9a8d57023c4a788ab0d5512f6396880f09791b3e16481728d9b126424d816e8d332e5434c84748c7b2e5442387390d3218f2365c47908710b26049808d0f620b22364c0ef01e605ba363ca3f067e07a2354cb8f027e2f1c01b45018a02150a1c0c6a907022eaa0cec19d04ae00e42fc8dce86ab2e3c09f8bc906a91ae67ae86b78cda3dc41a0415582aa2e3a359cb8f00d604f2358c6c118521b0a093c12702f51abe6af8d5d02aa2e3a1c0cf0107023c0a356c56710f212e2355c3ad10fe12e2354cf031e020dfc21b8b9a89b73c046078f0284eb136c13a46a792b60e245ce452d975614b411082c4828323540a046a580d62e4a351cba108e63054265467d9726070c33e45b78b6e2dcc5cc466f972207dc5e281f48b5b1ecc33785ac8d431a6c68f80b91a9108ce58082328d1b1a4c32987b30d191a7e0d981b702dd1a7639c8ae714f91a6662583b48d23388422c8e2b1c8119165c886130c89175e33485d6882f105c5ce444f972a210c227468f92c225940b9468d92ca19bc12d443d9c8e10f47108e2a8d1709fc5ec82768d13158c54f468785fe0e1c2ac468581e61292072c16f01ca1292341c0ef0121199671b86651c710d465cd835318020d4215cc4e9140627f45cd82b91739024605b80908d03036c06e816e8cff19a47e3467d8a6607aa33dcc01078d19e645784d287f70ff460383fa85df0bbc4478b9a8cef2e741e58bcd078919d6399817a8c632e4428786308ce727442b18641800610540bc4631809207ba30dc8ab0971159646785648b4f13640f945299dda3c2c78684371db210ba27fc4a70b4e05640bd423f89fe14a211ccde31bca08e411f8178817711f405d83f68bd307bc02981f08297052c0a68baa87872e4439c8ae709150d165d0857d0689013643e804c87832e741e08c11078517660c5817a88b72e7431884ac8527116c32085e91e223c8c785861a83a70a4c6e88b93172236f42fc81d31bb237b22e8c45b0c8217a42ec454188b61742280c6410a8109d62f4864104e9108622d8420868319041a04429852614020fec5dd0851075614985dd03aa07f477b42638bba098a134c5dd04d1146e2ee851a8ce30a4c0e9403383aa0a4c01941d18526074211ec2930bba075411e443183aa0a4c2ee843084cf0a4c0ea826684c3075414985dd04c23c7215fc1d505260afa12bc29303aa095a0cec29303aa067205cc29303aa02e212fc29303aa097c716450b8016142a281c00b0a0513b622d84ec86e3116c1b844fb88b613ea21ac45b086910b622d842c8a8f17a42a345438bd2150a141c64105050a463208f7b052119b62f48fb28cd317a47da41cd837a07040b741cb839607340b7466795ba2b8c5d64665904e208c0bd4661972a1ebc327c811034919360bd856311462a72325cb91051206e40f745ed915217b2324c4ad18a212aa319c21117e60862132cf0104ca3c0a20bc9fd0c65103e207841717550c86190832702dd17fe5ce8f2b06b617fa323cb910c0e1916421848a8c7f07541498dd104ad16d6024851d03f105ae3db8b9482cf059c0b58a9e84df16d42de8ba116ce2e6211bc8cb15b5002e149826f046e373c321863f001508de11b800a8c8717e46dd45e99f5229547d542939b0213646c141d58bd2075430a82928bd32e442f481d50c2e0a4a2f4cb9b0526013c0ea45dd8bba17a45cd46419efe115c7be463f83a607422f5cb9901be0aa42f542bd97422d0452782bc8c7b0a3c2f3847482ef086c0bb45cf9732037c2e7463b95822afc5504405880a134a0a2c145153d18e60328b8e859305cc074874b059115b65cd817b0ada22140ae84a6890b2e845a184848c6f072432f83c88c6b30c435f46338cbe0e5a318cc33026518be3168c310ad1016e010805b094915a65ca880f0ad118b65ca880f0e6e0f9a315c8ad154518a657d816915410b9641f884905c9189e5c8861315d6092c08e414788c2051c24446258c2e184c25281b7172118865cc884b108609ec0d58b90824311d409084c088af188450b84571735188650a8b9c8c3f0104252419781ae034c35d4145828a2a5a02bc057032d18761548b8e8c373c842eccf391e96176230ccb9b057605ec44284a68c0b3fc47e78fd68c073f5c7f542319bc608c46f241a1972a204432e81a08bff3ccc0f2cf471eb906865ca84bf187e130205cc1a1017207922f3c2890bce2e522fecee11de917ee6f187a31bc917e66f182231bc917de7a9841b1ea917d65c887330f46123a2f9cfc31fad17c612e82528bdf383470a43199ea60c647aa4101826604041cb45ed90f612e2198c331065605ba14fc29f04f517ae5cc8289035609ea2f4ce9d111e3a7a25bcadf096d0a1e14682871755) (ReplayFast.packedGroup 6 0xa0c7e28fdd0c0a153c27d81930be20cec27b84351f9e3f5c39040878dea01f45b68b9909de13d427889fd010e080c142827f053a2e4a043cba1010e0214345827f0762132c5ca86dd12b60e942be865f0d821af40d2814f05e211d2101c20309de13c435184c4840727f437a8b9b16da2e6427784e709e613c43bb82030dba0a2c1448b950cbe1af43c48078840713c427389fd0dea2e6c5b684f504fe2e540fc8203172516d627b833a80fb01f40b584ef09e21a8c2624079869e0d4c03c86e280fb13c40b58b6d0b6a27f45d084f102d613bc351857909ce1ddc5b68b950cbe2e6c5cc84f30dea185436e828505121af43c4834f06a601e403e8bab0a622e4a30ac6f513fa13c40b584e716da2e545cd84f504fe07e41018b928b6b2e3c2ed8b9283f316d40fa81f90c2a166a3bbcba10aea135404184ca8e83197c2ce87c103dd149e039806f827601b4037438d871a1e6429347078f321d020cec7950eee0672149c38d0f320a4a31fc7950eee18fa2e8c7990ba115063cc854088670e3421941d58f2a1ddc38381d48a5f0e342974343871a0d0a019c777006510c63bb87950861099e3bb879504cd09863bb838d0f2a098215fc777057d095e3bb879504ad02e63bb80b880731e5401c425f8f2a1ddc12f450b8f2a142a005c7950016381c70f41938f32064a19dc79906751f261c68f208f8f1e5470247c58f2a380a3e1c38d1e451e063e08b9b0f020d5a3e0ca110c2e1af23dfca110b411ef606786bc848f2b6412347bb81d21d2c54b47b98c1e18240bd80e902891ede5d085750b0e131a3d6cb49147e22b4550405980b212923a1c74312451e5e5ca865f1662116c3cb47a9829e1e5a3c0c4570f01173640785cc801f010400747a788ae0d3a0b8c17502e103d602080f5001d1e96020873c88df20e44fe869708dd08f63ca838d0eee08f4219879b04c11e8e20582428f432b9c3b34745855a1d1223dc47b00111e6e26d8eec8f3340fc5a590408a071e547028502887b38c421e42278f2e04aa112c225044e04a2095c6c118561b12091c12b024511be3ea846f0d7a0bc606782f0836306c45c9479788ea0bc426040c18c12030405a8b9b0a2e14741a9455782ea155a3cacdf902d637ea1d8cba1076213223c9c67f1fb51e4646c88df02e51e3e05680a50ac51e365548a84836b06ec0da478b884e07f23c4c615009e2e423c3c9f101821af23c2cb99054a1b2413e4781809e1af23bfc43f04e91dee26c8a7e8ef305cc34784b88ed71dac3bbcd1d1a3e03e45c747259c2e38ac392434b8b220d2a3bac3411df11dce5ce8a110cbe0eda3b7c8d111ae05ca3b6cae515090ec660d83b0895b2e741db8c6509591dae05c8d488ed32e842d8816b0d4e0d145ce8b950f6206623b3cc6115b51d9636e882b04f11d8e36186c10d62013c36e81ee8bb310544e585d88ec33c3c1098f011e061c9c77089390cca1d7e1218e411cad1d76780875b8de23c0a3acc81702fd1d5e2ff86b68eab0d8c1b083528ea327f43a8456b885615aa369c45d0da51d4e036806712451d4632f899a84871c1c12141fd8e0e07f212cc70704b11466383851883f71c1c0fd423d8e0e08f2218c7070861098638382608e9f01b449143c9973a05e416382e7079117662ec8178870f0e1c3a3c2fb05ad1d16235850709f91d0e26084750d76032417847419f9e0a0c7ed854f0a820dd47f7473f97320a8c13b473d81ea0194252457b8aee15ec37f41958af6065239dc441070a10e22ebc0690c49149e7708efb0426147c79185271e6e14dc7a585011ec2152436d85d70a81192e5c880490c95112e2258f3e8bdf391421e84590bdd1cb65ca83eb099d1cae5c7806b028518465cd82bb04aa18442e147299bc61eac6f247279e02250c78147259c86382c1c1412781a2049c24745118a222bdc5cd4723952e31a454c47219fd60dd238fcb8f0dba09e238ec9f906c91c560e484be8e271b7423a445b973a26cc22d436594460d92387cb99038a0daa386cb6517411c2e5d086a3172a0e942be84168e131c5430786ba8c7b0a245c88b310c791c1e73286dd1cc507460e88dd11bb10e3678c8f17071a256c5ce47058d26081a381c73911161c0653d8c6914f903ae075810b02e50c4663083108dff088410e8baa84b7195412d46fd975a204c59584c08df7079c36681708df336f41618b911bda37bc2fc8dcf04e10bd617a8b988def118c369c12102f51afe5a58a968cd33d747af844b1e7e10fa182c9bb0609160e0e486c48a2f07642c185168bbb0e344ab8b9c88b7222422d422f81e21b4a113c227045e0b1a2b5cf0b06ee14a228bc04f173509e65cc827917ba09fa289c5170a2638dc71c8e2f17fa38822a3c6cd0afa1332078c6bf01e21af22a1c56b17290a46148854684c70a442a142438486098a0e8c1d11be5151e3348546850719a47e4426b85063d647b9426984d217741358eea8cdb09a4773434184d23b92141c3410cd903f67bb828281f703ec07e46f581f22e3a379c0f9171d1b764258b948d5b227c3564687865a05bc23586868d57284436e45ed812a1aaa25ec4bd172905de0bb8b908bcf231c2f6428f85120a3c2f3848a8c5f18bc5ca4621907218822afc9550abd0cde19483368593026c16446f192720ecc4a185d8892b12541c382e307211a2e3458b988c93)))) (q (q (ReplayFast.packedGroup 6 0x944ad8b950cbe0e242d04037886210ca012cb9309e213bc3db802517422db45cc80c1172a197c0b5804911a6284427a8b010a5614c4299809d171e0aa418785cf0c420a2c0fc81a51756204440783eb08e200dc34980e90abe04444ef857100ba0b02088c4ef09e613c45d08b95171e0aa431081f91602234c2998471006e1a4c0b9874b01d20fac407881102d604445d08b4916960fb41b4814f0c921b4c208860f0cf21d0a088c165028a1ee445785cd0d760b5c38b81e70c7204f202ec60f01921aea01bc3eb171e1af4095860f02be173409e88a30e9d00965c98b9516622e845b68b9901822e54024805d02d61bd41368b8f01be093427986c9004a20fc424811109de0b5c4698a110406044427984ef16da2e645d080c1049a01240908b8f0d920b5c45782fb00022e5437a80df0b3a13c43db826d0cbe284427384f5160225640b286090d8607a426c81f50a9e15e4298821d171e14ac5d5847102be08140ef803683d3182427984ef05ae22bc5ca865f02d6234c5088b01097e01d41f58ac31246241431181e8840727c45b08a1b0d8d07a644185cc82cb1eec0b94025972a167432f88d31422139c27a8b01034a1af43e08165101a204c408880f07d6183c0f88b2f0ae205ec1118a2714360bcc01284b682232db45cc80491742030412684f302422e3c36484ef05ae22bc5ca86f501be09b446984e709ea13c45808b4b07da0da40b28111124e27745ca865f142216820b2cb950cbe1a6426c8740824313bc27384f309e206bc5c940c196da13c410184ef09e211cc5ca865f074a13241a28b6d009228445cc84f516021bd45a581210dea197c50884ef09ea13c43d887b3018218240b24121971e09e406f86dd08ba1af40d281210c1e18242e6814f12b207a40cc4203814e2e4a0fcc6950c121af20f4c74b0f71077e058855482cb2e3c06f87650d7903063b4817310f61c2a02ecba107362e4c27884ef09ea13cc5b68049018205ac5d08b9902ca077c3db88cb172a197c580852b0a6202745c7855308ee0aa41878621051606945d583eb00f604f40368065124601740f341df89de139c27984f1035e2e4a0b4c6930b59059607b8b8e82232d1c59d82e481b32cc431740c189e22db40608b6d173203dc5c740c19726029e2ed8b8e810f0a1414e827e80bb22bc16b404997422db45cc84f309ea2e6c043824d00ba012414b8041094a2e4c31c408390fe105a024c049172501f649c817a809313c42778b6d174201f4043805d0f6e2e645ca865f09ce13cc27a8b010a620274041804903ce1a4c34a800105ae03a40b98b8f115e01fc3a5830f152e1afc36e83ed08ea29b2024c53109e213bc5b68ba100ba1edc5cc84e709e6029c5b68ba100ba27f45ca865f1736012402786bd0dba0c3c5c740a780f20a2c1878b8e813b2e64142829d04f5020e5cd8b990082129403c820d05160a02038c94d144627c2037cb99050a0a7a030cb9b008212941af835280bb2e845b68b99010e093402e839f010501765b68ba11732021c279811100de1bd402e84d900fa01c40308ad300e9020e3648b8e80ef0d6c794407589e613bc16b88af11ba27f45ca865f1602020c5138a1b00ee212441f80750bc22044407807f004a05a40bd892301921b5a041c4f309de0b5c45788dd13fa2e845ca865f09e22c04181892715b22d745b080cd04a2066405a86bd0d8620fc0b28073097e0e9459584c7175a2d2c314407f915e2a7462281e880ef2e540d284750d7a1b044068811101e2cbc4b9896f019e05ec0398025096501ce408880f0bc224dc0bd406189e613bc5b68b991742021c37a805d09b201844fe806f00e20b5c457800109e213d4139826d11ba04445ca865f00fa2c041888a2714362b645ae8ad304a201d44068811101e1784039820702e601dc06080b51282248a03bc6bd03b21f4c03b814f004a0da45a581e880ef1b0c064817a80eb2e5432f84bf166101ce3f887ef152d01c612686c9171d01be27984ef09ce13c40d78b9280c32db45cc80f7171d017602e85311725017637a8ba116da2e640438b951736139c4fe84f509e6044413681f900fe09cc127824d09de2c045c780f30d9201745d084ef09ce0e7c041405d8a9e15f42bc855d00e20b5c03082350476017410e84c505f614e40bc85450162029c039809d01b20f3c037407197422db45cc8087049a0bc437a8b950cbe2e6c27389fd09ea13cc088876304da07e403f8b8f01e61b246a48ed91c9e091422c8e211c161a8421481d10f8e38647178e451cb609641a08f691a6609cc285851503f6146c81484ef09e22c045d5838100f2057c291804703be35746de86f9033a1f1470b83830d22109c20581fd04863b84109842b0f863c2c29787c91e7201c41cf84c480e33bb421784331e6a3d3429f839f05ae01d4226807100ee3ca47a984831ec21b6c14884cb00e235242fc82051ba204ec10183f31e7d132e6e784cb1e7e0bec101853904721514058852680eb2e6c1ab807506fe0dec46e82d7115e248c036813b016215545c9454f974213bc27384f309aa307c1cf82d7099a2d2c51f81e889ef0a5c1c844cb929a288c18844c589de0e42088c1110b150bc65b68b9901ee2e3a041cba10aea135404184cc810f2db42788087171e176c5c9420380f601dc6ae8f53047a3d7421f86b704ea) (ReplayFast.packedGroup 6 0x38bc7228e5b04b20d045fd824d049e05ac81485030a2607ec28d8b9b1f9e3cfc5c88ff71f722cc41ba8b8f0aae0c8423b80f704021cec6998f29082e18bc3b588890df210643e28e150d22395c1218ee104263bec3e1851f0a5e3cdc7a5853f1a9206741c1842703fa153c3e48f3309c23d1c13185490a823fbc7ed867f01fa01dc7ae85f704a208e46e8823c8aaf3da41ba8b951f723b6472784591b7a19c40e887c71c1638645d08b99048a38847178e451cb609641a08bfb2052140c28981fb0a363f3c79f8ff71a9202e437c87c51c2a1a4472b82431dc2084c77d87c30a3e14bc2e887c90a9e07f4213836f0705153e76c856b173501e65d085b7158a2b445c881b100f22e3c13c86dd172a197c5d08b9916621a6453c870b0932126c364827d05522e4a03cc9fd172a197c5cc8b91036201e45988b8f04f21b7431e8699020e08ac29c81730d2a151605f86bc8a732e543d986930a531b4c0d1c1a30d79149e60b8b4b0cf1145e5c98dd10bf2099a1b7cdbd17222e4c6e885f906dd136e3e484db0a51145677a84e6816b02d45c744499dda10dc22444f7870a04a4200418b831605e227ace5b04b113be6f687c489cf3c2c3e4436f84e200e2030cb9b063e0182103c7b3040d0c5e1b7831681832844060425b947e284455081650716195412d86c30cc6183c2b1417f8e922aac39b880f02fd0e3677c851f06863b6479f8ee1071a3bd47a98f55052627442738f0089d7140436d840a89cf3be428f83431db22e6c79f8ee1071a3bd42fb875b0525139601c8e1689c700e41c144c5858e02ca232cf531eaa17dc262433b88ca0cea268c42f0eba10ca265cee31de913164e885d8896f0e0c3c544b39e161f24799449d91161db2237cf3f1c5e17bc72d8259068238ac72085231df2395c78782430f863b8429784499dea0a4a212cf470d7102ce20083fd05fa02ca20ace570485104617f82d6867f28fc6228b4715c6199c19f8b3b153d102e2a4867f0baa15021fcc4e309ca05e21e6ca3f0799030615d80c087e7183c23040779e6a3d1c33480771eb90f3e3a5849c866f019406e833686bf29442f342f391162b9417942498492155a1a7cb310b250c4639984ce860713dc0b742fb886208f421983771dad0bce39b8a8685e310bc21942e590f6186a13dc7b10f6605ca12ac889150d08ee5ca8b31084908061cd84490b0104765c8861315d604720b0c88b076d00960128b9102c2210c5ca4161804a2e445ca865f014f029c5ca40b58296050a053cb31009f1ce434c402596ca2e84027802512b2255405386970d2a2e3c5ca865f166201d2053cb93009e2e845b68b9909e22e3c2ed830f0bd605ac36e823a804b013c5d08b950cbe2cc45b680250d261a545c7822b00eb2e540b98b930f621cc4389830e804b08ac46e8b8f15a62b1c56c8b9516da2e640128b31009e2e8427784e709e613d4278820300ea029c36e830f1725029e0128b951662197c4fe84e709e613d434c846300ba136439c827b051218c203ccb31111205843a84075973205ac1008078809f2e4c27884f309de029c5d0895b0dea2e3c5ca865f016a2db45cc80f3147e037c46e8b3109ce13d4580853100ea2e6432f8ba112b627f40b587b10eca09e42648049009e066203ac56904761b7441f8849108609e40f3807505ae1364398807f05f607d40cc8aa9154a2a9c2aa82f303060c0c311817a8477009451f8b95166227f427384f316020bc402e81f3988a08ea027c6bd03f20a2c2c3804e816b13bc27384f309e206bc5c940a7804a13c45d080a716da2e644fe86f5171e2e5459880df01e623744f88a1b15a62b1c5b08b5d15b213bc27384f309ea2c04115820300f2017436e883f04f20cfc12681e7052e01fc16b405d972a197c02e86bd019e1bda03ccb951662197c4fe816b0eca1ec43d986a300ba1a6435e81730e6e033c0fc80b502f6145c082834f07760e72027cb9b009e01e20d1c0cf0d81029e5b28ba10736029a070cb310345029e5c982e504aa2e84070802509de139c27984f509e21a5c05381f30dba0c3c5c741f396021a5c5ca8b310cbe2e6451f846308ea09ec26c873903e6079c16b807f171e29a42a9844113d6105a172cba107360b945c942f1947e2e54598862f0cbe139c27a8b0108ea117426c873904f6193432587bd0ec50b960708ba116da0b9436e830f171d0b9658084f109e6139c277802501c22e8412a8b6d09ea2e5459880a7147e197c5cc847508ba136439c827b0c9607cc02e81e705ae01fc2b180cf053f27f435e427b96622e6c50888cb040b16a42c941f38082187c10281f284e73114326425584aa2e4a136c87f09d509565ca84f102d603843d780a6848f197c3df41459422222c24440e1972a2cc40a28a3f01c203dc5c740e1972a197c37a8b011732038441c88a3048e0fe40d2416182c22a12070cb950cbe2e6441c8699034a2e3c070846e84a33d4c20a8f548477029405681de846b060c2aa420d9ea63d542fb86410631080e444878c80bb01740958b9a828b05143d78b94828b2e640a241e99152248a0efc56315420de4451874902f5051607b8b8e82432d2411941118e920de2012cb65004903062e1860f04a9021e0c1817a80bb13443c4812b0f4e1b0202cc6b10d86185c0f74049810e2e62010c02100b100965d080491422)) (q (ReplayFast.packedGroup 6 0x234c1728b8f14222b9444586ab16622a144d88b6116ba0674376407580ea2d945d0407597222e4c03a85cf171d01d603a8a3e819f288c2e94075972a0984030815d172627bc6308b9102d227f432f8b990b662e6c0d58b01166217b45c782a900ea09dc310817d02d6093412786c10d7a045419082b1019e1b2c220879684c305745cc80f7171d096e349869502e505765b28b9117422e4c0ae85cf171d089e061817282bb01844fe815d14a629445ca8169144608020aecb93173201845c782a917422e441138b9516c22d74630825b0c422c045ca81690cbe2e3c4fe8b49166217b403a819d0f0e1b044d38260822b27f45a488ad0466288c5508927022a065c0ae82af02f619ac4d7426187162a8212dc9fd0de601c2128c57d0d45089e2db8ba0840f1dbc1728172840b0abc355403980720df2100c6eb02e61a544f841f198c227c20f2c1e501f9074e0e987c483233c343e4415f88b239020adcb931ba217e411e413d9abe056c6ae40f584c210cc6af8d5d0d5e3c0478187110de103160d58b92814b07c42d38250801f03cc007406196da018204ecb31040901865c880c500c22e642de8b930bd62e3a030cb6d00c10216572888b0e622a1a030ca3f16ca2e84062826f17222e645c981ab00c22c045c780f705520c3c04e827d051607f45ca89ef0cbe09bc5c780f7055218840958a110d7a183c12181f916ca2e84127816b08ee0e6c4f18b6116ba234c5808ac50bce04f40af8711015e0644042860f02d62e3c15480f711a62e5432f8065014a17242eb40a58272081c07a40858d9a1edc0528bab044e021412d413d971e03dc5ca86b3027a165c03680bd05821c14100872c84b70e942634207817a081a100c10702e502be5ca865f0e321c6c05740f58ade0d7c25e8172815f1bf45ca40a5849e03dc05780a5015a15bc2e48201079e03d40338625028d06c62e687090bc103165b6806104b62e645b28ba1018a09142c885b700c227e45ca8b9103622e4c38782a30de61a2c13f86dd0cbe04ac35e860f04860ec41cf8189171d096e58081fc83132e64122878503120ffa121c34f020a1aaa0fecae503ef28fc3b340c5818a018458083cc818b2d945d085b7172203145c985eb171d03ae2c281f709b229f2062cb65174216dc5cc8061172a197c1af8b8f03fa1bcc062869301d605cc0838b930552188423a8b3083fb01846a48dbd0ce2074428187c71c1638642898e4f03f638847178b9508b2391472d825904d234cc3b586f90f8a38543488e57048619b421b852315a22d945d085b720522d845ae8f691e7e2e445808ff703fa01844fc88d313e212045ca835f15a22b145b28ba116c22d7458083671216245412d88d313f2222c12386ab120a0e2460b860908022d2c0b241fd9dda3be478787c30a5e2e4c2fc8dd106de0e0c21381fd1dc63bd478587c91e722cc47a5853f09c21b6c14887070d6e01dc21984311abe357438b87110716077c179827284b727e446989f109022e8404587b3040e02f41fd8c4504b50ffe07780f30d9205d437d43fb848e1aac1c48c1707fe0fec45786be86a71d3454f42499552228c55041a983520922100c1b3036e080434f404180820d4a231c0af014a02b4326423985063f6a030cb6d16ca2e840308b9116022e3c11c85cf172508e65c88b990b6603dc1158b951662197c0ce89fd147e2e4c154827d0c4205ac35e86c10c5a118c067864d188a077a076c30f17250186076806117422e445808238882f38841a5c245069508e646e8b6116ba2e3c4fe8b950cbe28fc598822b0ece067456e8a75047227c40b58a1b0bc212fa07ccb9903560aa413c827d0dba03e435e43cf849e09340f386cd0401094636e869881db01845d08ed917322c047dc8a3f0ece09440b5824517f638845b0822b11ba2b745718375172a2cc451f8f6920522e846de867103a2140c3e38e0b1c32144c72781fb0a3611647e78b911fee197c4fe862f171e35240ce80b913e21be450d87c50bc2385425f81a514e22984076883f0ea23114234863b00fa2454776846e84a301845808a3f0ece2e845c88b8f047308e42e78b9284732e54598822b0cbe06744fe85b7147e2e645c981ab04f21b7434c86bd0d8229c407680cf0ea2311408281de833b1bcc349869500e903b65988a7114c2105c3a88a9f153a0e2429340798f620f3a030cba117322e6c5c88079049e09345fd819d00c20c845c7847701ee1cec5cc80f7172a197c598841714f21a6436e830f1725018676c8e4f172a2e845cc8079048a382c5c88b8f036206740308d4901721be43e28e150d22395c1218ee11dda3da47108bfb02d640a479f80ed0b9e2e4a076cef513fa2e5432f8ed908b236f433881d10f8e382c70c8e2f1c8a396c12c83411df202e437c87c51c2a38ac3b087c317222e6c28e81b11fee2cc4317822b0472118c40886dd097e136453c810703de1d443c4810501da1b0c38280c502e508e66de867103a2140c3e38e190a2607ec28d8e2f1c8a396c12c83411df2147c29780b900fa3c2c3e48f391e9614fc27086db05221c1c35b8077086610bc0fe842706de0e0a03ecf011e061c9c03e406197361474126824f059601841cf84990821018612681e70d920182100c2970821067676c8e4f172a11646de867103a21f1c7058e1917422e6403c82451c42) (q (ReplayFast.packedGroup 6 0x172a158c3a917350a4e5988292824b2e54399848f024a133a151c65f0475080e2b18a8304060c4a093c12715050a4e57a8702845308a40bc4079838e01e2137c919122a0182109c58d175507f62c6847a837f0ef41d58472820f143c0d74079837e05ba030caa1188a2a72020c341056100ae51f81f2802b2c045b681070b6e010451f8b95005601e41ba8fb9002a393c5c88b930bf236f43b582c309de388433881d11c3638bc2f784f51c16385434884150cda002c289825d1f9e255c4a6895920523cfc03085331fee0e1c5cd8ed913d20ddc7708f690a46084c77d8243052612142154061802a255c8148959172a00ac0208079129a28fc1ba8fb91c9e2e445c985f91b7a1dac16184ef1c16385434884151f9e38840128ff7070e3b644f48f6904dd01065c9836f172a0bd432f810717220104015802503f901065c78b9917360d8428e8041079e0d8c0d582a9054609f436e86f300c10dbe00a8025172600ac5c88b99035623745ca865f171e2cc403c8a3f03e627745ae8b6103321d9c56e8a750d32027c31784bf102217342f0862307aa248217acb93172217ac5c7427398c61dca137cee1172a3bb47278b910bf236f416184ef0ce2074470d8e2f0bde13d43368e0b1c2a1164005851304ba11bc7808f0312720e341b7838282173c3c12141079742255c00a40f58f1611645ca4015804a0052015c02b04de255c2db8ba0810b10dc76c405d843619ba015c4b700ba12dc4f4802a80bb2e6c4698b9518ca28fc59885a915ca222c24480bf03321ec408380851552158c2e6865d097d00ae7108b93004a12dc7278b910ed625644aa836f04e63fdc5ca85f91b7a0b0c2778725082a3b8c33881d11c3638bc2f784f50cda084c77d800b0a26097428f824300560ddc5988a3f06ea3da47e789572052253479f8c6501ea197c17a80f5004a12dc7278b9117261dac1b782731c4228fc0158363173206ac5ca865f12ae2e846328b9913ce01740858475013e2e3a02ec51d172a07cc598805d0dba0a8c5c742f59f720a4c2158ed915ca222c17a8b5d16c2279c3b680bf07161b0a151cb99001e0f3c13c40f597262e442f58b8e80573da40158b910bd62e3a015cb951a66393c5c885f91b7a1dac16184ef06de1c9420a8ee31dda3bd451f81f30ce2074470d8e2f0bde13d433682130016144c12e8efb0a3e090c705838308b237444ab9029129a3cfc7fb80f5172a197c51f81f3166237444ab9029129a3cfc7fb8b91173206ac21b84e713ce081c7a5853f09c21b6c14887070d6e00ac2198b8f08923bb45ca84591c1618bc21840f59db210bc15182071e9614fc27086db05221c1c35b802b01ea3522224c10b013e11d21c6ceed1dea084c77d851f04863cfc2248ed9071a0a8c794820706b63d2c29b84e109d510c67278b910bf236f45c78d490bd634cc20c8430896f009400a448586de09ca240c5850b4e1c4a23acc650a8a0662231c69b09110f3e126824f05960f3a213c6dd0512197c0fc432b86561042200cb99049e03bc13e43ff9dda10dc1784073926a01ca1fdc0a106310c1e5cd8a110c120c1a020cb9b063e01021dfce150d2103065cd88cb01810e1e3b783be84e73884139435580da130a099c7a308b1040608084ff026503f67ae80fc864f2bc45528a84863719b477c4091852e0242181c3a306050be632d89b71335078630781e10d850bd60b9856705e71cc453e42538e6e0b520c9c19304a507ce0f9846285cb1a4420a42d786361b2a0d6ca4903590b0605c827085633be4157cf0f04010a8e27381910e4e10bc332878a84e72e547058459096d09be278801484db3b5c04a4269969222b439142619e9a3d8204ac42b086e139a047c08f012a1ab212ec51904d107ee0fd826884b3146428d424783f6146a0c9c19304b9090e3e1852e840f1f0c79c42018f863cda0e8c1d10f8d07b672e8258836f37bc3e2418983120bd2060c0c1173506c62a38ba0835b253c13641a9893606a203cca4500f105a61238b9c813f05ac3b2407785b60e1a015c0770bfd00a60158029013d003e0db800e82bb0e2c2b1865b025503e617c82d6802b2db400a4075864e01d2070c0e1172902be3a5812080eb06b43d2406186c21e043aa401597222e4c00a80610b9e2e3a030cb65174100560578b99172601841518b910356091400a86f50b6e09da00acb91172601d40308b99048a0a8c50881ab171e2d942db836b04fe03bc0798b950dba197c09580f90c1e090c0c486cd002a0a62057cb651741018603081b100c201d45088b99172602bc2d9815d172a197c5c782a901ee18840b441b1890a2e520b4c16903f203a20aec0af00ea2e4c0308b8f173203dc2d982a9172a18844f78b950cbe28442d686bd0c12081c3a58120822b1b3423940af80c201d450880af14a629445ca816914460802057cb93173201845c782a900ea234c5a48a11172206ac58082e50b6e2e5432f8169015e2c045c8806100ea2e645c981ab171e0aa42db815d172a05a432f88d305ca2d24508871d0de61a5413b862102ca09341278115115e0b2c00781e70dd20b5c14a85a0815f1c74379869504ee1884103816502d604543a584bd114a2d845ae81ed15be06c440280bd0cd60d543dc80af0d7507b65ca865f097a1d2c4698767020e133c40881ed0f72170a0aecb950cbe) (ReplayFast.packedGroup 6 0x11865cd861314061182174c2e9062d02e605c81b71ba20b02139c2731739142e22984e50a4636ea139c88b166209cc0b4446b8a1611aa0fdc00b0a2a144c13381fa81d703ac5c844f189e22e4a1b7c81106dd00ce158803284033c4410042079e22081a121cf11048514be787820687e719b41f9451f8cda3bea1a0c34107e507460e88e188a2b074470d400b83a2002a1bec63f06f90e0e31f838288a718fc70b42c38ed60b0a214c76b085102e605c82c287c32bd428a42978b660f82018c0311725057e16582968267057c09942a385462e520b0c16117390c7e28f8b9283ef2c040fb42d185a22e6a0b8c49b02e1004618f8010832b19ac297403b80762e6a04dc4530329024e049809a8a2b1ce42b1888b16622a1a235c51308d507ee27a81fa88d714540fd42b1817210a2133ce2108b20ac207ac26701e90e661cc8b9a888f3bb477a84da88431abc09e8447083106d60da846a8677108419d416196620582066c0cd123914be32e8811136e12c2053cb950cba029a293c61301e1148e2fc8b9289b7136c27341018b56040214dc29b05f1148635385dd174110be379869704ed064627381910f3610ba15ac2b509fd135650c84d486ab28fc1e94217972608641aa821680ab0c740e180548a3f01ac185447b8c0211ea28dc6350d850f8623c80f7071e10e2108cb9300d619f20f5cb9510860f820a8c21103d500b60168150872f2e741cb80248a331b945cd439785de0e5a28ac3ab09e907be2f481ef0ce61dea0c3cb930356061a01dcae510fa00ea281cb65174101761d28b230d4500c65c8803100b913c60c3859109e113fe29a81fc89e30e2426244eb81e2158a20ac8ab0ef1065614585a50a42065204bc38902de079c04b43f38a3e148c3cd8ef887d70bbc173833c84e31dac138436f9736203c1f583f30c31007e5ce819902d1006600f801906de2e72208c885155212f21d4c3a91262183c20841d396da074c1dfcb991c9e0efc20a418b8d5e04f40c5841889d3376427741ed89ea07b41df8e4c856f27f434982b689bf2e6c30986e6823b2e6c4698b9117362bac08e43af93fa01c2158ce2f1c8908be77684370a2904765cd8a030c260474158822e810f1ca404340479722087c02383ae89bb158c03044d593ee07c20c3c1870436123a1b2ca0306c908d611a8b9088e71a9423940cd819a249a233c83908cd133e3a48aab147e2a6a1abc17302820d5a261c88502f505160a28b9a897b2a146218a80896f1ce43ce44a9973a0b1c1de42d194220b42248c6590255122e57a87390c8909461288ba080a715f41c4805280ab141c29984fc80a716442b9403180a600c4247404580aa0114247432b85c60caa175cb9d070a0baa011c8a9062a008a16ec507004a13f211ac613091503e616e80f880b31d8c02c8b9a83b3182437241138afa0bb455684d4811b239c0ec408b811602343c88a2312390436086811281d7183c30b817b046a03aa208cc5308c1044e08983e6852f1b340b7829705c210420ddc1bb0652187a1b1c60b06c5039e51f869c807f19ac4db89ae8023039c01f8010891f2e4c10b8bcb0431021e2fd808704510f060e483c0877f09145ca8e0b077d09265808248824f2e4439c8ae702ae092c0934171849a05c21abc68f06ad0d165d081e70689017e02f8142890f314c24844858a5614c45d54467972a196433041af865a06ba054c0a908cd11ae0b7846b02e1055e39c8ae702ad11ee31181d888ef006c13244738e9a19f222fc66b060a26ba1c3c3871009115e35b835b1eb906b646d81ac884f2d2c391435197360d4425343cf8f122e6a109c587042502ce2c880b280b7016c0b743958b6e0e5219ac4770e75095e22b845e80a32e6c30b8050826704cc5ca415f84ae057a008c011079d01e603c8334824b04945c842b185622e42113c9f9084d07860f08b9a8137026c113435794860d5a1d4c3a91735041e18e810686932e841a484c887230e7c1c8438784820e1a00dc01f003608a202cc6c10dba01621f6cb4b07d909b61368b9a84072b9c10142d985b21d1a113cb9104962bac23941098212089a23acb95164618ba166c2cd1729108e5c982a9084511ce397864488bb2e6c15d88cb07e617021a8cc2b090d0b3632c845c8543143c1a8415185420544166421197da084204bc0970d0511be5cc81e70d92176a231c6df02dd08ee11d8b94889316dc5b2847286af21f430d414d89d2280c1ab413f971e0534238813e8843137421044339ebe1ada218c03100a618ca16acb8f0d0205bc0328142842b068c16a4027804e08521ffc06d1239048e07f812302f502ee2c880ba87fb2e6c445833d97362b9419e4391893e0e42144c6dd05121af21eac1ab17250f3e0e686d8877b2e7433d83c48757385471885ee802f006c00b80b1058e0ff2027cb951086013a1d3c65f13fa1b02017ca2311ba22b448e402d805e00b41e2425f874e1e820afc76b085237642778e1704be057c5ca42f994220be21d4c9310dc104ce1338132866b05bc19a873c87333b5c1ff438d973a256426f4231972a195c05342299bc637945c9823104510e1e05e813886df0b1c33b436397362bd423143618f5612a2162c5f50589037606e84a486570e641954313868614da15bc6550d61002615b80088477195c11d42f58bf61ca40bd429d853a))))) (q (q (q (ReplayFast.packedGroup 6 0x23745808355047608ac125408196da2e645c785cf1722070c0e28b0111ba0d5201fc8ad144600fa025c80f0621007627686b90af1004e5b2801316da2e645c780df173a0aa415985b10bb6093c0e18281003a0cb45c7806b0a660a342d881c30552037c39584ff08fa045c06e80e507460bfc27e837d06da020405a401d80262db45cc8b8f01be2e7415482b30b62176c12781c302d60a0436e85cf17221ce41c4801d17360cdc22a82ad0122079c5738b010ab60b7c4578b910e72237451f802b00fe012c063892300bf034c071404b8b9a048c0d283a5078100760098ad916da2e6400981c3171e0aa406f85b1160200ac51f85cf17222bd45ce83890e72176c0b582810dba0a3c068804b0c1603fc2e685e5034a072400e8001093e1b3c1f6865103bd00765ce838917322e3c06f85b10bb6093c15481c305020acc23782d500ca129408c84f9078e04e4263401b923a04243914019866e1d12009cb6516da2e3c2e78b911732037c0098a3f1602097c5b7836a80272db45c78b990552037c009872b00322e3c5b68b990b9e2e4457381c503ed006608d82808027004c51f837516da393c6a482b1171e173c6dd80b90a2a099c27a845903f638845c88fb91fee3cac5ce8b990552037c2a58b010686097c5b78dd105021a2c16083bf049a093c705833106b6017c1c4853b00363cac5b68e4f1a920ac45c785cf1b7602e428a826709ea004c5c88b6f17320aa451f8b0104be1a2c1df833103f6152c1a18b9d15ce07dc06f82810dba0d6c29d83891c16093c1268dd10582066c1ba84591c421ce47dc8ff704123f3c04b84e30e52021c3098a0301fe0fac00c401b973611547e781f3012e138c00d8087023e00741e441c1883a0c5a04bcb9d06b63cac3c58ee3088e3ccc13082630a9213b40c98523085a3fbc3c986db01fa3da424184450b020c841cc401396ca2db40098b6f173a2db45c78b990552037c14083890afa1a2c126824f02362e745c782a901be050c1d680650361004e5ce838917322e3c2be85cf172207140de81c1012e004c24c82e3036219dc1eb8b010ab223a41aa441d883a107c5d545ab8a9216822bcc2390af113a632184e88b4b148c0c940338172190c01940998a6e177c28080988b4313b42bccfef032610b4291454b9dda1494042834084d73d7413542838506152a2b7c2831fb915b633f854a8a7b3d347b1452d9e9614f2289cf4b1ec5002e005851289db40a427644fba05213ea291d0290b6903ae30980ea81ff15f407f44ef8a5a2e4a1ffc48f07fd105620a817288a72d945d043a987522e6a1bec3890add06ce39a852282e3114c1be4011836605c2006c00d0021114e0db8452846f2c0411b4033806613ba23fc5ab0ad90cce1a1853a845f2e6c76b822e838f19640d240dd80d6071c19980dc87ff086458083fe81c7038c24b4091893e128419b809703ce2e74598809087b7247c62f8922837701940dd412581a204921e8c129089a15e2105c0b704150eb65ce82d505c619dc1e883db0d51010676b8b9b1dda10dc020422f9dc208ba179c2ef060504065cd838d173a222c59889f915ca0eb41798100801311fc004409d813a2e6a2cecba107120da2291c7490a450576598815d093913861058b8e806b0d9c01a42d19e7e13841688f4a8a5f3cfc29e85371e960d6c794820085a314bc16882068773357c38b8d5c867f158c0ef8737067e0ee22cbcd5f1aba04f438b846485e33bb41788437006d0cc6776831b0855016e198805a89b73b8c77a84da881f021401b40b38166103c20644a78142028c03e442b855e0214100440b894e2e6a1f0ced704da10ac10341a1973a3cac1ad877e81b706841f040998db640a420540918746128406d80990121130e58087ac81ff0e94380862d01fe130a102c94d0409151e5c88dbb0bf6151a2c5c1911e6516265a485888b0b01b43a6863287d317341f44203947e080a086c10d01fe05ea1f4c3e902f5160e27382068573160c15c42019dc20802195c44f02f5055627280388197119c26e40c78196031c24b413b89320caa058cb8f0162055409d42018a3e08022a9c8a900c105260a48b90877b04e41de4325864a11042a9413987a20f6c09c41498e720522179cb3112b206641d682f28acb1a342b24153971e02c40a98471027515e65ce82ed0afa0f2a2bac653034911de5cd8a0315ca1172150c2a117350bc61c1878b1db22e6c178847704790b5e1c7844105ad15ce45480cc805319dc01483c48ae32c0401742298d5e08a22b7c5870aee13322b5c2671c1a0eaa233c467172915960b9868f115615922b3cb8f05521caa1cac3890729157e5cc85b30a89157638886590d75155e771842a8993256c4ab84c88a9f042c16882428a8f0b042714201855e0804168c79b1de908b6008816e80cf2e3c033822c82832e6c0a082d102e50f3e2d8849309f908d6122850282932e4457a823480bf2e3c0a4805e8587185c1e741b7858606dc6e882708a8b2e6407b82a904ed05460a88b9289032e543af845887a72e4428e848084ab132452a83d2824b049407f817b0ac6095201ecb9300d60aa401e441389c6190c1c1440d8aaa103420986fe86c70d8c5cd421197260aa4108454184e2138a105c06b041501ce03985cc894f222c4fc84a68a7f2e5432f8b31009d148e555879f0eb1) (ReplayFast.packedGroup 6 0x100c203822501c5024600f824f049a2fec2498091172501e60d08b651736007c501824d049e2b940fc837500f207f46de4079973a2e5400f81a1048a10a470581d104ce2e4c6e880d303da3b5c7958b6d077e08040e28fb906b63cfc0c7825906820d0c29b82631f9e15247708e4f17f614cc04c85f903720e2422c824d049e0cb4710827109c61e2c1368f3303ca1e4c7f7801904623f0c3ab8f69171e03dc14b82a900d604fc187806f063e110c27781d706fa127c03c41fd972a2e6c3098843025e0a7436741f982fa0bcc10741c59e7e0d6c2ef41a196ca2e820aec5f90a81052679f81a080e32e747958070828f2c04030412f97362bd443e84088257197c14f401f803e2d945d0411d85860292082c61d085d007e5b6801e81e3051c078410195ca2b4c20840f181e216bc0bd401f96ca007a059c1050ce9007e0598b951736007c56c828c8167007c5cd8b990166124c0dc85b7171e09e45ca825101c102ce2db801f173206e45c782790dba02cc2ed8b9281672d845ae8ad315ae2b1c5cd8a030b6e2e5437a80f301de05241d1805d0b26196416681f9025609ec1c5887d1509026615581fc80e308ec158401f9732007c5c78b93172a2e6c5018b910c26210c14e85b70552047434a842f01d207141144035973206ac154855f085e01c200fcb9b1196280c1d48b6116ba2e3c00f8b990b6e2e545c981ab055209e421786dd09860e2c2488562803f2e642db8b9517362e3c5018035003e0e2460a8521073e0e845ce835f0d3e09e41138b93173209e436e8b9d0cbe0aa40b4842f0936068c1d382a704f61ea200fcb93006a16dc5c78b99055209f420080f3016a007a01acb931c9e2e645c785b717360f5413c8e0b05161b745ca88cb14060ea408083751f722d845ae8ff70552157c2178f691f9e04bc7958ed70852063c12381d107120d6c6e880d305aa385427a83411e7e3b5c1a180990402010417282b508fa02ec03580b3006904be51f815c823b2e6c5018b911086184c14e8c6109be1b54575811d0a4e16bc1598ad1025d073615481cd04ed07665a48b9b110a1b44107874b0ac905a61608b9882c725340b1401f972a31845ce8b6116ba2e6c5018ae50a32102c0b4838d0c12279c0ec801e825f2b2c097831502f50b6e51f865f16621274355834f138a1bb216bcb93085237440698e0b1c290b5670583aa82832e444218b9b0c26280c14e865f03f20502070c6dd173a05a432f822712aa066413d80e085831b24154827c82032e6c5018b9d020218241fe41e59e7e0d6c0f2429b91162cc43988737053605ea0b1cb9b14222cc44458ae50b52076417c847e82832e6c5c880930c262bac0a0401f91162cc4508865f003e0edc39881630dda2a1a0a4c14917350ace5c8824b02390ac62808f330026098436d41498c1e16bc2ca848680772e6c5c886131086052401d824a853b194c17b42938c26210c293855d0dea159a147c4df08310a362458b90850f120c22b426186b6098211dc35b0a750446555811083b32e6c5088a49149605cc3b781d8846f269c4d081f0803b1b6c29d82910a920072118cfcf06ea180a116cb9b1406234c244422995d608da07fcdbb1a66151c07f413f88da04fa105cb9b11a62bac23040558b620152104c3e307e213320fdcba1037a0fd41f286cd099907de0af81bd971e0aa4077820a80ab124c02a406781e6019a0c7c1d10015052e17781c9131a0f1209fc43b087104e607b82d680273f3c009412788b605ea092c4db1e65048e6a48b8f1a66177c2898f471e66136c2cb80f4823f0e142dc832482373f142b7411986ea3fba08bceed081e08f208ac3750ad903fe20c838281cb1ae421985f709a210fa071c29d061500360068b651741037e5b28ba0807f253401f40b3843e086c110821d016503763c980db9fee168201fcb49007d034e27481b681733fdc21640b79fde10d205ac57d0229029e2be84990891025e16d8178803310d400c4091865a168a040c4e30452104a00cc4fb0b49004e3c983750b5500365b68b8f00322e6406f82a9001a0a0408d872a801b2db45c785cf003200345cc80df05522e440098b9b11a627e427080b7039a00045cd8b31147e0d8c2d4827b01b500365b68b8f0b9e00645cc82a901be2e4400685b101020a0408d872a81032c0451f825e801b2db45cc8019001a2e3c06f82a909c202dc00985cf172202440af822d00021ce45988ae7147e2c0438082ef0722097c3b3828103361b740404091973206f4126868a81032e44118824b017100662db8b6d171e173c5cc80df0552020400c8013173627e45c882810dba1a2c0b5804b11a62bac30880a680332db45c78b9901be0aa404082810d16093c1268019073e046c16a401981a602445b68b99171e0aa4040868b049e0cdc1d1824d055a2c0423780df05020a3400985cf17220a4c00c82e116ca14ac29884630f6e02d40a58287115e01b4238813f08a20f6c1ec809681a702445c78b6d17320aa4040868b049a0cdc2378001049e2c040b580df05020a3436e85990026173c5c888dd16ca034c5c7833707460ab4283801905c21edc295853108c60fbc24280b5115e0dfc3a740d3966228fc053823b024d02e65c88739166228fc5738124812f24cc0c7409196da2e3c2e78b9100262e6406f82a901020a0436e868b02d6)) (q (ReplayFast.packedGroup 6 0x2e6c5ae865f1406232c5988ae50a32069c1b784c10a8612fc304892f107e1cc40cc86ab16c211a2028cd4900262c045ce8e4f172a007c5cc8017048a34cc2148e0b03a2099c27a8f2b0082071479f8b9b086e3bb476b818f048e14943ba810b06b614dc5c78a0311962d9422c8e2117f605ac1ba8ae5147e0dbc1d48fcf005601146de81d3045e3ccc7a381e500a20a442ce8549169604440ef84190cb20e0c0d2878b0dba0e6421f826b04723fbc00c82311f8a05247b480f701d901467e783751e7e2e6c00984371dda393c76b84291732007c00b8e0b031e091c2928b95048a074413384f50eea042c29b8b6508b238845fd8fb904c615243c98fef003208c47e1826b087e0e6401d878a808b007c5cd8ae511962e54501836f147e2c040b58613059207ac2cf812f03fa299412d877100c20c24046403b972637440ae4029861e2e4a002c0ff000a0202010cfb906ea0cea00bcb651741004e009801702822e52009cb6d002500760338b8e8027004c5cc801f048a140a009c01f02d62e5400b8b9b11a600ec5cc80211736004c4698f691c9e2e4c2148dd101a614542b584f5003e0efc76b8ee10a3e002c12383410a9e2fec71080291fee17e47e78017172a2d9479f8e0b08b2393c32f8b9b1422007c0b58ed71a660dd4598853f0ad216a46de831904e2138c3c5826d07c20b4400e8f471e6a01440568419047a3522009c017172a2e640108013003e2e4c1cd8b9b11a617240d5865f142205ac598888b15ca15a419e840b147e011409d849902c2038407c815901d501162e4824d01f6175c0f3403b8cbe2e6c5088b310ad216a41024021972a005c00f8ba1164a05ac15e40139c9e3b5c2148b931ba2034c28a800b048e15ac27a8341172a116471080291fee17e45cc8017003e3ee438683bf17f63b84705853f0a3e153c6de827109c61e2c136803b1ed2008429782d10a021b6c5b2801280772e5400b8b9b15ca222c32f8a1113de27a45b08b5d03c20b6a014cb930a662e640d5801f0076093c126832d00522e5400b8b9b14222cc44458ae50e021cc4022883f1092083c0cc86ab1736222c5988ad315ae2d841938469013901165cd801711162e54598865f1422007c0b581010da6183c0cb848c80772d945d040298a120f3a010cb9b11a61a340b1401796da005c00f8b9917f62d945d0401796da2e5400b809900422e4c5cc8453171e00a45cd8ae5173a2e6400f8453049a093c5c78017172a28fc0ec802116ca15f401d88d3140605ac37a80f30d9216bc14a81b105c617340214029861e0a2c5ce8b9908a62e3c00b8b650afa00ec5c982a907121cac27083f507be12d41e5802900f602a412b4043947e08dc1ee8147078a29b4533871480432e4c2fc803b1ed200845cd8b99003e114c4698a03002e3cac7278ed71a6610a4705818f048e2e5412281d104ce13d41a083431ba2034c1df82011dc211647108ff702d63ee45b28d4900e22d2451f80950f16138c13882bf00ae36f46af8d5d077202ac31787490b1205fc0d98b5d0e361a24594816d02ce2eb201dc017172a007c5cc8453048a2e3c5cd8a03172601ac154816b08f203dc310803b1722184c575820b0d6615745a48069057500ee00b8b9908a62e741c7801f007615f45c98b8f01ee2e5415486210b9211e403585e316ca1a345cd8a0307be0fd40fd84b502fa18941e28357067a07243988a770d3100ee5cc8b93171e03dc229801f172a11e40358017048a05ac2f180bd1692067c5cd802115ca2e745cc801f08a6091400b8b95147e07646a48b651f722e4c2fc88d314063cac7278ed70852382c0c7824703a2099c27a83410686374406983bf040208ec77084591c423fdc02b84e30f1609b4799826104c6004c20c8d4917263cac5ce8b951dae2e6c699835b01fa120c0ad8051052636f200bcb951736280c01d8b6500422e6c5ce8b99003e114c5c78a031c9e2e5412284291c16074413384f51dae3cac5c98dd101a60efc10081c5031e091c1a0834304763b8422c8e211fee17e400b8f690db601e414880950f16138c1388dbd008500ee5c8861310860a7401d40439736234c36a8aeb172a210c3098ff7003e05ac0fe80130d2a3ee40788a770c5d005e5cc8b9303560aa427f847d00d60e24126824f0b9203dc14b813f00de110c27780890aee161c20384f7002e0bf417f855500b608640bc804500860b4a03ccb9d038a3cac7998f3f1e8e0d6c1ba8fcf003901a6087832f070e0dca02bcd3304e20afc1478dbc80a32e6c572845c804300845b68b988043024403c801f0342093c5ca8b8f0d1a00f400081cb003e093c1268b95048a1a3401e800102de0cb4010403d972a2e6c0498b911086096c1594021972601a42998211007a1a140798021031a015c02840999736280c346803a81232e740d0809100f1025e37a8697061d024600f824d049e2e6c5728b950d1a07e40488a55015e0d5a048c01f049e09345fd832d03722e4c2998099035e2d94286837d171e00f421182a900d60c7c0ee86ff0d0a054c181809702dd01e60d08b9d00f202445c88b9b003e2fec126824f065a12540e58aeb172a210c3098493047e1a1c2be8389140605ac5c9853301322374034822d079e082c26f850501c6052c1498197065501e65cd8a03172a01e45c8861310860a7401d40e39726) (q (ReplayFast.packedGroup 6 0x1440ce803b043605dc06283d280772e746e88d331b7a09c405584290a2a2e4c5c885f90112002c72784f504ba2d945d08b8f1c16055424083f3012e388401d84590f16027479483311dda132c046807500ae3cfc0918f690db60a4406c8f47006a05ac03483751a921084106811701d610fc1418275010500d65ce8dd11b7a09c405584290a2a2e4c5c885f90112002c72784f504ba2d945d08b9903562e3c1548e0b02aa12041f980971c4200ec22c878b013a3ca41988eed0996023446e80130062147420080751ed227f432f842f04f209dc01a86dd051203cc79f8fcf03460b0c36686a3074a029434c821b043e119405c873704c9025e0188b9317322e3c5c88b65174206ac11a873f035206240798499053100c65b28ba1012e2e645c88013171e03847948e4f1ba236f413880ab085214545c985f9011213d40d582a91c1605542408459048a388401d878b013a0ddc1578b9d02d601a459880510cbe06747dc800b04ba0fcc03a8f69017a004c7a98f55041a272c02286dd006102f61998fcf0a0202f436d85df00ae3cfa070ce4f1ba236f413880ab085214545c98b910bf2022427a8b6517422e645c78e0b02aa120422c8097048a388401d878b013a3ee4005825d07e601d47b48f29173a3bb4198805709963cfc04681230a021b6c7e780bc812f2d945d08b9d166201445c88b93173206ac5c7865f033a3ee46e88dbd04e202ac21485150bf202240058e4f09ea0974705815509020fcc03a8f6913fa3ca413c86dd01c2068c07886991db2253439b82011e7e0c6419985df0a021b6c7e780bc811b0234225809680eb2d945d08b9317322e440d58013171e0aa407b80750a8a18840f3800113d203c65ce89fd0cbe2cc41ce814f033a0112075cb910bf236f47278e0b01d503b63c580d881d73cfc219843f08b201e2019c2c913fa096c01986ce81cb073c0f1827881c727f43498215056d0376126824f02bd036e21280d99dda0492069cf29173a1ae41fd8eed01c903161618288817b3ee41ba80bc8107046c06d40818b060214041407b80f6021404040c1813a10ac06085010a9202640c9852301421e4c36d8261096602142c540b590861ce405a40c186b60cca05ec54901b902e604e82af0bbe1b6c14884cb09663d1c35c82390a9a02640c9852306ea028205ac15707d102b609980f51dc60752055c42901a62e4a054cfef09f5028e7f7837081433fbc05c409d9dc6147a04ccff709d9025e121852c812b0d0c2964093821614da048c2430a6d0236121853a8113139421e40838322081a040c1911e6901ee2738f3480f30bec08b4071839a2e62037c0b5174100f601e8b9480d303645ca40678b6604e2025c04b172900e62098b92805f00bc6e882bf0a1600e45c9406584ba152a02dc4f508d6152a01cc0390c8605c202bc1ad166223741d7865f033901465ce8b3112aa020a022c9fd172a197c34c83a70346094a021ce0b1a6638843da845908ea0bc2020c2e7038100de12d803280472e4442180228067181c2cd402f80662e4a014c0f30375008e3b883c2803f210c3098a030539005e7108459006d004e5b6801300461d245a4801680331d245a4801795562c0451f862a8027008c00f8b9502d62e6c57280450026222c06083071662197c05080ad10220a6c25f40139736008c00c8ae51196014400f8b950026005c0118b99048a2e6c126816b102219ac01e86dd005e2e5400f816b1732005c01e86dd0046204400c8041173609cc2be824d17f62e3c0148a031726025c18783890d920da41718042805f2e3c3468b93061e1b240008b49100a2c041e68109005d014615d835114d6130a022c023172a0262014cb9901ee00a2020cb9b173209140b58045018a0102022cb9b15ca232c15d835114d6130a020cb43173200f42df86dd04820a0437a8b8f01ee258c1b240198046007c5ca816b1736232c57280191662051406082cd0d6a065200cc023172a006404c403d8cb2193a00ccb9b002610dc7768e4f1dae10a45cc801f002e382c0c782470a4a2e5412281d104ce13d43ba810b004609cc795804104763ee402281d3045e3ccc13082631b7a2d9446584591c422fec0b58a03007a0ea45c9803b0dba04d43c58399090603f45c7830f01ee3da41438fc30ade045408c82310031011600f8b9502d6210c01ecb9b15ca232c501847706de071a011c01f172a05ac0228b91108600f422786530156028c5cd8b910c262bac3138b0114a2008a01ec04517222e6c57588cb172a210c309801f1732005c501829d041600f407882bb171e000437a855d03ce2e4c03282a902850116022801f172a05ac02b40459726352400b8b990026007c5fd8b65173a3f3c79f8e4f172a09142148e0b03a2099c27a8f2b00820d6c2ef8b9b086e3bb476b818f048e14943ba810b0a6e01447fb84591c42019c1178f331e8e0794148805b014602ac1ac854909da064c291842d1fde08e41358045087e36f4034839880b701447fb8b8f00b501a601d878a80cf007c5cc8017048a393c5ca82d705c9016e5cc82a91736007c00b8bfb1406004c46583a9048a2b945ca836f1c9e34cc2148e0b03a2099c27a8f2b00822d9421b8eed1dae063c12385250eea042c0b585c1015a196420c81a5006618841df80f7045e3da403c4051972a007c028816b00af) (ReplayFast.packedGroup 6 0x28fc5c78b9917260aa40028b49028e2a9c55281ab0e462d843a6838b175a178424783e704461fcc25d401d96de2c047dc8b930bf2382c0058b8f00262e64018800501be0aa446e8fcf00ce3da40358e4f1a6610a46e880ab0a2a0eac27a846b0356026c5b28a3f06ea1a345a48459144622b400c805704d2130c057802b02ca3cac3a68aad04b610642478151043a088429a8367008215540c1856308f6188c12589291b7a24c41388ed902aa0d043af805901ea3522005cb93173206ac51f800501be1a345a48b8f0ae22c0446e8a23115a033426180af0056077c2e68659003a030c20a8a6514d216dc005401d8ece298452f8b6f00171a6404f84be800b002c0028a3e80172d945d04005800a016c72784590ebe35245c780311c1634cc6e880ab0712171c0178e211abe35741dc80bb0e2222bc067400596ca00c45c7805b0016210c22c801f17322e4c0de80391b763f3c1ad8f3f0a7e3cac7278d330852382c0e88dd1015611ac1d584f507e60c4c1ba801300ce3da41bb83891a922c04070802b16de014c00e816b1c4200f400282f50f1602b404e858300e900e61c480130a3a003c0d886cd02be2d2c008817500f1007e018835b1e7e002c29f8f2b1c9e34cc2148e0b03a23744055846b075613d41f9831300262e645c7805b00ce3da47dc85010e722d941bb83891a9211647e780830db607141578201013a3b643c5801f045203841258b6f057e00e4026841680a72dbc5cc805300de03cc038405b9a663744055800b16ca237458080310712352422c8e4f1c16016c3af83bf005e171c6af8e210b222dbc5ae8b610dde28fc1d88255188e1ce4034405b947e00c46e88e4f00162d941c48d49171e11645cc8b6f00ca01ec2be834b1c42016a034c38b150500166e88d331b7609c40028b9280b73f3c6dd8f3f06b634cc05584290a2a382c1d5805b09ea3bb418d808516ca2c0400983750a7e00ac0708f2b01fe0cc43c581c501b23d1c0f282910a9202640348523014208e435c826b1ed210fc22082eb010e045a03dc06500162dbc79f803106b6374405584290a2a393c70583ab00b613d4776831b010a2d9446e8b011a9211645cc8fb906aa14fc7958331038a098c03983a5069638847e7802b010603fc07681e480e71ce45738b011086013c54186590ca6158c125805f018e07a2032cb6f006237445c78b9917260aa45b28389002606ac2fc80bd1ed201942be834b1c423f3c5b08b5d16de3cfc018835b1a6602ac21485151c9e382c1d5805b09ea3bb418d808500162d9446e8b01108635245c7845917320d5429f80e10ee21df479582bf02fe138c3c580b91e06129c03e8073007a023437a819a80cb004c0188b8f17262e640d580bd1ed2002c6e880ab085214547278e0b16ca14fc7958fcf0121002e0058b651741002e5c784590062393c5cc800b00ca1d7c7058b9108fa0e246998dbd036e35240b885c7027a38841528591030e1312032cb8f00262e645c8800b001e2d94018838900ca14745c981bd03ee1b340d8801102ea28fc5a580798e9a044c5808a9e80cb3ee47278d33085236f40db85151c1611ac1d584f507e6004c5cc8031171e002c0338f6908fa0ddc5b28389172235241ad8f3f08b22e4c6e88fcf055206ac2fc80e101ea0274049850101061b6c0e28081015a388405d84f106ce108a005cdbd036e2e4422c8e4f172637442fc82711c1603040188b8f071203840188eed1c9e2e445c985f91a6636f40db84290a2a3744138808909ea0c6c6a48e0b01ea03740e28f3f06b6002c032808500262e3c5cc81ab017a3da436d829109962d940588fcf0afa11641ba8549013201a429180a104721ae47a3807b00f238842db834a81c3357c6ae871107722c0451f802b09ba077c0c588af16961012058cdbd036e2e4422c8e4f172637442fc827101c202c43af40e19f9e34cc2148dbd036e14540058b91172617e46e882710112393c27a8065002600c45c78b99035602f47b48fb91dda2d946a4835b1e7e116418d80850a02020c36d81c506620374795878b012e382c28b4097960200ac51f8d5f1aba0ee420c87190e361c4419f40919f720d6c79f83ab00b613d404b40859dda024404980850bf9037677684cb010101d60e284b30db63d1c14886b90a9208e403a40cf96021372062cb010056173451f884309ba22a4059c0b30495023646e8b01108628fc1aa80b30f061b3c0468552812f0c4c1988501038a025a060c1550ebd02f65cc82a90b6603dc19a855f0802093419040b38f6615d2058ce0b02a9029e15c851a802f374400b40a595ca28fc50188d30026033c47688ef126213ac25e40978db6020a046cb5d16c20e2c46e8b011086146c36289d30cb2194c2b185730495020e7dc83750ada1e4c03ac0990142148c034cb6f0325014e1c980a6803b2e3c152801d048a1b3402940598aae030201dc5570b1500d65d080f301de1b3435183a5029e1a6405984aa806300c45ce853e80632dbc51f8b6517262e7432f8075006200d45cc8b8f05522e445d084010026003c366806b0a3a06ac4fe847d09fe03740af842f04f21a8c0ba801105160a241d280590aa21d3416180b1014a10342aa82fd05d22c041fc8a9f04de2d2c26481f0806b00d40b58b91002600c428e8b6517422e4c5cc81ab171e2e744fe865f1662)))) (q (q (ReplayFast.packedGroup 6 0x2e4400f8b4b0b0e163460a801509262c0400c8b8f055200a4200801706460ab41a280111481005e0028b9900262e44014809b05da15f4249850f038616c41e782dd002e0874024828503ce011c0bb8077005a05e200cc005172a2e4c5b68b990b62070c0098b91002a2c0400f8b9d171e0aa4014840100320c8c0f381b504f21d3436e802e80332e440028b990b620aa420080130052197c4fe84930a1e070c1e782dd16ca0b840f381b5020a09e435181ff05120e9408e4017800a14ac00983d1090900565c7800517262e545b68b99038616c40098b910052005419181e704f200e404d801f0b0e16340248381055210041568fcf06ea3ee405e8f691c9e34cc2148e0b03a236f40db846b075613d42c884591c42171c3af83f30062041c776831b003214042a4835b182a2d2c2fc8f3f01c235241c1878b01ba132c0e286db0f26005c51f800500262e442d882490dba2e5402e81c3020a06042878b0113fa197c1158b65037e04ac34c8539034605cc35182c309b2169c0ef822707760d342bf857b03060dec01340179e5612cc7a386b90be63fac05b80a30326008400b8148802b007c7e783751f72004c5c88b93000a2e545b68b99038600e45c780bd1ed2393c69984291c1607446de81b708d60eac27a859108b238842e3875f07e616c401881071dda0c6c00c85010a92143c1ad8c150bf23cfc27e80e1004a00140098b91172a2e4c5b68b990b622e3c01881070072007c2c884591c9e382c6de81b71c42171c3af816b049a0052012cd4907061e2c06e81c50db61e4c0128f2b01b23d1c35c85f31fd602dc05181930a46010c0104025800a2d940df80248073007c2c88e21169600140098b9117262e545b68b99038616c479f8b9d0cbe2cc45c782a9005200c42008b0100720c8c15681e704f21b7434c802f09b21d342bf40399c9e34cc2148e0b03a236f40db846b075613d45ca84590b8e1d7c1f98f29000a004c5c88b990b6200c40838331012a070c28782a9173a2cc432f805106ea3ee47e78a3f09fa09240888b65033a025c01282ef095a011436e862101ee3da428085491a920e0c3c580d91e8e14f436d87930152064c29180b71fd617cc06986b91db23d4c2fb834703dd007e5c9800516da2e642d88013003e2e440838b8f00630014250849f173216c4009802908dd007e5c9800500262db45cc81c30b6200c4249801f06520c8c0f38105072a2e742648038803f00145ca8b9316da2e640188493003e2d94186401f800a004c5c8850f03860f3c2d88493173a27f432f802505c2007c0f38029171d007e5ce82a7003d00c6002803109f201040028b6d173216c4009803106460ca40f38b65069100c60208b9316da2e440028013173200c40b5824503a6093c1268015074600a45c74031800a0104026849f094200145c88b9316da2e642d88169171d00560098b9517262db47278d330852382c0e88dbd036e0eac27a846b0a963bb418d80191c4200145c8850f173216c451f81c3160207cc7e7835b07120dd47dc84590bf23cfc27e803108322e3c05e802908de3da416f8501002a15247958331038a1b6c3c98d4907061e2c06c8f470d7217cc7f580b70146064c2918021008705246e88042809b2db40028b990b622d941a4404197262db40028b99038616c40098b9d00820ca419181e7020a00e427c84c8808300140098b9117262db45cc8041048a093c126804d074600a45c7404d800a2e4c5ca8b6d1732070c0098b910a1e16c45808a3f03e62e74598865f13fa014427e8015072e0bbc4ad83b7171e0aa4014846f033a0b64031804509a61b74310841b008e15540bc81f5086204c409683f6808300145cc81c300262e4428785b1172a2e74598865f13fa007c24f84a102d22e3a01ccb95173a2cc432f89fd029e12ac38f8044803f2e7400f84fc806700cc32f89fd1086038c14e813702b20b0c3a98684806703a426b8032806f27f44aa8037033100c631783ed022100be5a58b95173a197c4fe80511662109c34c88a30e62096c02283b714ba29a41bc401f89920e5a002c00517290076580806080333cfc1ad808506ee024a005cb9d16620064093400596da0012003cb99049e03bc13b400596020014346800b17220b2437580230d1e1b3c0478a3f0c3622ac4218b5d0e722b9c5c78b9917260aa45a4835504be2d842678aa10e462a94535838b14ca1d3400e848f003605ec2e680b50cb219ac3f984b1000e0c1200ecb910d1a008c36788ab16921c8c3a68a3f05921a3c375861b154229944218b5d071629ac55284cf0e722b9c5c982a90ae2288c06380c507fe02d422f87f3000d006e5c8805f018e18341b0400b800a002c00d8a3f12c22394455861b14d6051a00dcb0116de00c4009800b05da001451f8b8f17322e4c15480df0d1a2d24200801b001e1b3400882cb052a05bc18081650d2a2d745b0800501be002c5c780131732003c3668b9300d6147401882ed147e0aa45a481470e46298c089838b0e9a1d9c0ba8151017e0b2c14a816f0a3615641ae814c8023004c28e81750022044c1a9401b947e2d2446e8a23115a130c00d8a630ecd002e0028a3f171e2e6406f80130016003c00e800112c22394455861b03ce051c5328a6916de00c45c7800501be002c0098b9900ce2e4c0d5810504f22d7426a86dd1602) (ReplayFast.packedGroup 5 0x2e3c5ca8b9d0cbe000400280130b622e4c1548b49000627f42398b310a7e2e440838a3f00621b4441c86970f5e14a2001cb95173a000401f8a23129a22b446e8b01019a002a000c00116ca2e82000c00517262db45cc85b1038600440018b8f0552001c00b80050926070c00980550b62237412682ad002a2c040b582ed05ba2d941868b4b0afa0e245ca873905920aa4421803d15ce28fc0ef860d0002001400982ad01ae03540648923092e22bc01484628003029c61d86f304b61aec00081c903ce18e41de401797262db45cc8b8f000a16c400180110bb6005c0028493071215f42244017800a070c2d88105172a210c5ce89fd0cbe068c1d382c916ca00dc01a4015972a0b240b580050b62124c0098b0110862e744fe865f05ba012c01b82ef05c212bc0f3817d0065000e0028b9516da2e642d8801100322e3c0098377002a047c421801702d6091401e82a31e5638840018dbb036e0efc7dc8e4f1c163cfc1ad842903a236ec0db846b075613d41f983131ed214041ba8fcf0a922d9422c8005160200ac17a8dd104e2138c3c5809d055e071436d87930152064c29180b71fd617cc35c8f4700763b6456c828c80330dd47dc8011172a210c00b816b05463cac79f801506b62db472784291c1607440018dbb036e11ac1d584f5077e0fcc1898013000a2e645c7811f1ed2140419881c50db615b4122803d08b238842d88b0116ca3f3c015879305ea02a46e8819304e2148c2718019016d005e0018011172a1ce4421800517262db45cc81c30b622e3c15480070bb603cc1d1805d009e196400b8ae7147e006a00bcb95000a2e4c5b68b990b622e3c15481c3000e176c07983a300ba00440018016803700242c7801b063d00667f5878b01b617ca00bcb950e72210c5738a3f0012237403980d0801328fc5ca8739009e055c54186590ac1000e00a8389172a0044421800517262db45cc85b100262e3c15480290062100446e81071602000c0b5824d03ce0ab4000855b007a2b9c51f8b5d115e01fc26e8aa7154a18340668a1b144e0b3c2f080b3096d000e5ca8b9316da2e3c0188005173216c402e8011002a004c287809b055210040e18049009e19640e4853f04f2076c07283890e722b9c51f80e715060bbc55685630006005c15684f30afe061425482c70aee18dc19c844d0946084c0048baa802f2e545c98b6d171e00c40028b990b62017400880150026143c04d81c30092013c1c484fd009a14ac29882130252113431b401580222e5439c8843000a2e4c5b68b99038616c45ce89fd0cbe0a8c598816b076a041435881a30206080a008c00517262db45cc85b10026)) (q (ReplayFast.packedGroup 4 0xa45c7400b800a124c1284009972a0004002800b0012127c250868d171e1b240078b9110861ce45c981c30a660aa40358ae708e60c7c00a80011692295400286d1172a2e444218023002e0b240b9846711560042007c0050012127c2508b8f0d92004c005800f03ce2e4c5b685da8013004c0058b8f00022e543468005063a28fc5c981c30a66041c15484fd063e2e44011851110861ce416486cf0d1e005437588ab09720024532801c802f1a240bd8acf058900565c8860d0b8900465c9800514aa176c0b5803d16021372005c0050016070c5c9400b972a002c421800505922e3c5738001144622b446e8b01019a00245b68a3f0d1a130c09084dd172629943a6803d0552105410b816b04fe076c011400b9722002c5c98b6d00622e3a005c001144600145c88b01115a2e3c5c988dd123a01b4154800b09e605443a68268801728fc0028b8f00262e445c98029055206e400080af0016096c2dd842e801700044568a23000a2e440dc801316022e3c5c988dd124e033451f84dd03060aa448e82690b0a086c1d980cb00062e54005800500262e445c78b930372000451188ad160223740668003147e032c26e81830552247413485850aaa00a436e827900ee079a005c0a5007a0a840b581d704f1001e00088ad0116030c323400381be) (q (ReplayFast.packedGroup 2 0x6000800911ba000c5a48007002600140048003001e0ca41918b6503ce002a007c0091726000c5b2800b049e09340074007972a00145c887391086000451188ad160203343468b65001605ac0088ac3000e03a2008c001115a0184119878f021a299a007c0050026000c24982ed0afa00041c4820908c6) (ReplayFast.packedGroup 1 0x172a000c0008b6d1731000e0068b928003001400085b101bd000606f80050012004c00080551725))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008a008008000008040006000000000000040008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008a008008000008040006000000000000040008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008a008008000008040006000000000000040008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 102, 157, 158, 174, 183, 207, 219, 229, 231, 235, 251] 0x80008a008008000008040006000000000000040008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
