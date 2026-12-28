import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10760740c)) (leaf 0x3705e09d1342504601c)) (.fork (leaf 0x9e12c2380f) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x158900)) (leaf 0x1aa33462885)) (.fork (leaf 0xfa1e43a855) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x13365f27c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1c21842c821) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19226444887) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x11de34270)) (leaf 0x15229c51827)) (.fork (leaf 0xf216424819) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e2384688c9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1546a1540)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd618c2582b) (leaf 0x620b414825))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1ee39c718a7)) (.fork (leaf 0x114195) (leaf 0x12c8a8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x111e1c268)) (leaf 0x1c62ac528a3)) (.fork (leaf 0xea1742a853) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1d63346588b)) (.fork (leaf 0xf21d434859) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x142e7e284)) (leaf 0x1762dc59893)) (.fork (leaf 0xde19c31827) (leaf 0x3a05406805))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1c237468861)) (.fork (leaf 0x1622844888f) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x128e4a492)) (leaf 0x3a05c0b015229044028)) (.fork (leaf 0xfe1842f857) (leaf 0x2023fc6f87f))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1b235c64899)) (.fork (leaf 0x1021fc38841) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x16fed829e)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x10616f) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfc5f125c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 24 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 39 [37, 35, 7] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 37 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(inc h 31 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 46 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(inc h 27 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 41 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(prev h 34 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x10c611266)) (leaf 0x1c22844e899)) (.fork (leaf 0xe218428849) (leaf 0x1fa3e47a8b5))) (.fork (.fork (leaf 0x1520a412809) (leaf 0x1d2324638c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1408d0)) (leaf 0x1e230458891)) (.fork (leaf 0xda1a432863) (leaf 0x73))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15626c4788b) (leaf 0xe1dbc24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12363f272)) (leaf 0x15229c52829)) (.fork (leaf 0xc21742a81d) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x161ebc296)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1942682d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1422644b819) (leaf 0xf75e73cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x116e2626c)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xc21642b849) (leaf 0x2023e46c879))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x14c69128a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf21c434829) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1d2394718c5)) (.fork (leaf 0x16a2744a893) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12de54278)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xc217c2c851) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be3746d8d3)) (.fork (leaf 0x113183) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x17e6f52a6)) (leaf 0x1822c450841)) (.fork (leaf 0xe21b428831) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11519b) (leaf 0x1025fd260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 26 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(up h 40 [36, 48, 56] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 50 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 29 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 44 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 35 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x109e0c416)) (leaf 0x17e27c4d88f)) (.fork (leaf 0xe214427849) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2bf)) (leaf 0x1ae32463887)) (.fork (leaf 0x108175) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x13f84e)) (leaf 0x1e2304588af)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x5a034))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15226448889) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x11fe38270)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xf616c2981b) (leaf 0x1121fb))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1ec3783f) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15aeae55a)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe21b43284d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1d239c648a9)) (.fork (leaf 0x1ae2644b817) (leaf 0xf55e3258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x11462126a)) (leaf 0x1c62cc51883)) (.fork (leaf 0xb215c29817) (leaf 0x2023e47b879))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1f43d85b) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1448d8)) (leaf 0x1ea2d452895)) (.fork (leaf 0xd219c24829) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1a62cc4b893) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x13c8c8)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1021f430841) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1776e72a2)) (leaf 0x1171bf)) (.fork (leaf 0xe21bc34851) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13a26c4581b) (leaf 0xfedf625e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 25 5 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(start h 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 31 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 48 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 28 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 56 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x10e615266)) (leaf 0x1822844c821)) (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3e47b8e7))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x108177) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x13e6754e8)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xea19431825) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x13a2344280d) (leaf 0xe55c3250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x126645274)) (leaf 0x1622a452829)) (.fork (leaf 0xfa1742a81d) (leaf 0x1fa3b46e87d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021fc3e879) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x168eca29a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1021e430859))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b22644a819) (leaf 0x12e8ac)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x11a62d26e)) (leaf 0x16a2b452825)) (.fork (leaf 0xb215424819) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x150e9a28c)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xf61b435863) (leaf 0x14226410819))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13225442815) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1306594b0)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1c21842e859) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b634c6589b)) (.fork (leaf 0x3105208c11021441004) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1857032aa)) (leaf 0x1aa334648c5)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1422744a81d) (leaf 0x105603404)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 26 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 40 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 36 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x108e0a412)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0xde17c2780f) (leaf 0x1e23bc74871))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x2b7)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x13466127c)) (leaf 0x1de2c45788f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x42004))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x13222442809) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x11ee36270)) (leaf 0x16e2a453827)) (.fork (leaf 0xba16c2981b) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469853)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1576a7290)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xe21b43582d) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2644b887) (leaf 0xf45e1258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x11361f26a)) (leaf 0x1c62cc538a3)) (.fork (leaf 0xea15429815) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da334658c5)) (.fork (leaf 0x1f22043c859) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x145683286)) (leaf 0x1141b3)) (.fork (leaf 0xe21a433849) (leaf 0xb21240c809))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1c236450861)) (.fork (leaf 0x1a625449883) (leaf 0xe8dca252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x129e4c496)) (leaf 0x2e0580a914c29044028)) (.fork (leaf 0xfe1842f81f) (leaf 0x1fe3ec778bf))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43c861) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1736df2a0)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x10c16f) (leaf 0x15229444885))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f82e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 25 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 37 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 31 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 34 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x10d613266)) (leaf 0x1822844e821)) (.fork (leaf 0x1a21c428849) (leaf 0x1f23d45a875))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1d232462889)) (.fork (leaf 0xee19c2b837) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x13b66f280)) (leaf 0x1101b1)) (.fork (leaf 0xea1b432863) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19a2b44688b) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x124e42274)) (leaf 0x15229c44829)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023f46e87d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c69897)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1656c3298)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21bc3582f) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23a464869)) (.fork (leaf 0x1b22844c895) (leaf 0xf85e93d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x118e2a26c)) (leaf 0x1ca2a452885)) (.fork (leaf 0xf21642b819) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10817b) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1468dc)) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21a424829) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1da394718a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x12f65727a)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x1c21842f851) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be36c698cb)) (.fork (leaf 0x18a29446885) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x181efc5f6)) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1e21c434851) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1181ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x131832)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [36, 56, 104] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 39 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 33 3 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 51 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 36 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 59 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x10ae0e41a)) (leaf 0x1822844f899)) (.fork (leaf 0xe21842884d) (leaf 0x1e234458871))) (.fork (.fork (leaf 0x620a413809) (leaf 0x19231c43847)) (.fork (leaf 0xfe1e43b857) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x13766727e)) (leaf 0x1822c456831)) (.fork (leaf 0x1c619431823) (leaf 0x43))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3846f8db)) (.fork (leaf 0x19226444809) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x12163b272)) (leaf 0x10d1a7)) (.fork (leaf 0xba16c2681d) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x15e6b5294)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21b42682d) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x114197) (leaf 0x12d82a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x11562326a)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xee15c29847) (leaf 0x1f23d474879))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x149e8c288)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21a432849) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1d639c71863)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xec5d1254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x12ce52278)) (leaf 0x1762bc5582b)) (.fork (leaf 0x10c15f) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f236464899)) (.fork (leaf 0x1021c430841) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x17aeee2a4)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1e21c437831) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17626c4981b) (leaf 0x130830)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 40 [38, 48, 56] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 38 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 32 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 43 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 35 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x10fe18268)) (leaf 0x10e1a1)) (.fork (leaf 0x1a616c29813) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1f21e43b875) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1428d4)) (leaf 0x1762d459893)) (.fork (leaf 0xd219c31847) (leaf 0x3205404805))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1c237c50861)) (.fork (leaf 0x11718d) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13b8c6)) (leaf 0x1d22c454889)) (.fork (leaf 0xc217c2d84f) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3c871) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x16c6d129c)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b226444819) (leaf 0xfb5ef25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11c63126e)) (leaf 0x348390560a814a28842024)) (.fork (leaf 0x1b21842c849) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1a233464851)) (.fork (leaf 0x1fa2043e85d) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xde1ac3184b) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13a25442815) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x13165b4b4)) (leaf 0x1da2b45288d)) (.fork (leaf 0xc216428821) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1c23746d89d)) (.fork (leaf 0x12e23c43883) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15787e)) (leaf 0x1aa32462885)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x119802))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x13a2544681d) (leaf 0x106605408)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨(up h 41 [45, 9, 105] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 30 7 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 36 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x108609264)) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0xde13c2580f) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2b3)) (leaf 0x1ca33462845)) (.fork (leaf 0xf21d432855) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x133e6027c)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1c220430821) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x15226444885) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x11e635270)) (leaf 0x16e2a453887)) (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec5d87b))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e234464851)) (.fork (leaf 0x1fa1f43683d) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x156ea6290)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1c43686b) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13225c49817) (leaf 0xf3de0258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1358ba)) (leaf 0x1c629451883)) (.fork (leaf 0xea15429845) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e43a859) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1438d6)) (leaf 0x10f1b3)) (.fork (leaf 0xce18c23827) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1c236468861)) (.fork (leaf 0x1a625c4a893) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x12964b494)) (leaf 0x3a05c0a914c29044028)) (.fork (leaf 0xfe1842f84f) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc30841) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1706d95b0)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x108a0f) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xfcdf225c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 25 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(start h 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 37 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 48 [64, 16, 112] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 31 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 42 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(prev h 34 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(prev h 54 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x10ce12266)) (leaf 0x1822844e891)) (.fork (leaf 0x1a218428849) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x1521a414809) (leaf 0x1b232462889)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a66d280)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xd219431845) (leaf 0x7f07e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13a8c4)) (leaf 0x1d22c4548a7)) (.fork (leaf 0xc21742681d) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x14c868)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1c43786b) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1b22644b819) (leaf 0xf7de83ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x117e2826c)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xc21642b819) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10117b) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x14d69328a)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xe21a424829) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13a2644a885) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13d84a)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x1c21842f859) (leaf 0x2023fc7e8f1))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x18a25444885) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1816fb2a8)) (leaf 0x20230450841)) (.fork (leaf 0x1e21c436831) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1422744d88d) (leaf 0x1035ff260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 26 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 40 [36, 48, 104] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 39 4 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 44 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x10a60d418)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xc214426849) (leaf 0x1e23a468871))) (.fork (.fork (leaf 0x105127) (leaf 0x1ce32463887)) (.fork (leaf 0x10c175) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x13666527e)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1c619c32863) (leaf 0x5d03a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3746685d)) (.fork (leaf 0x1922a44c889) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x139842)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0xfa1842e85b) (leaf 0x1161fb))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc3785f) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x14a864)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1c43684d) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf5de4258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x114e2226a)) (leaf 0x16a2a4528a3)) (.fork (leaf 0xee17c2b853) (leaf 0x1f23dc6c879))) (.fork (.fork (leaf 0x10712b) (leaf 0x1da374668c5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x148e8a288)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xe21a432849) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d639471863)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x12c651278)) (leaf 0x1d62b45582b)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f23846c899)) (.fork (leaf 0x1021e438841) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1528f4)) (leaf 0x1822fc588a1)) (.fork (leaf 0xe21bc28831) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1762744d81b) (leaf 0xffdf825e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h 18 0 2 (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 38 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 43 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 35 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1348b8)) (leaf 0x1c230450821)) (.fork (leaf 0x1a616c2b853) (leaf 0x1fe3e47b8b7))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21dc3a869) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x13f6774ec)) (leaf 0x16e2d459833)) (.fork (leaf 0xde1a433863) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1c237c6c861)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe5dc4386))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x126e4648a)) (leaf 0x15229444829)) (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021fc3e861) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x14e86c)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe1c43784f) (leaf 0x1021f43085d))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63bc758e3)) (.fork (leaf 0x14226444819) (leaf 0xfadee25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x11b62f26e)) (leaf 0x16a29442825)) (.fork (leaf 0xf21842c849) (leaf 0x1fe3f47d8bb))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1478de)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xda1ac3182b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1d239c718c7)) (.fork (leaf 0x16a2744a885) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x130e5a4b2)) (leaf 0x1da2c45688d)) (.fork (leaf 0x1c21842e851) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x188f0a2ac)) (leaf 0x19a32462885)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1422744681d) (leaf 0x105e04406)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 40 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 33 7 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 30 5 (by decide))⟩,(up h 82 [90, 66, 18] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 36 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x10960b414)) (leaf 0x14227c4b88f)) (.fork (leaf 0xe21442784d) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x2bb)) (leaf 0x19e32463847)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x134e6227c)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x4e01c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15222442809) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11f637270)) (leaf 0x1ce2a453827)) (.fork (leaf 0xf617c2d853) (leaf 0x10f1fb))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1aa34c49853)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x157ea8290)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf4de2258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x113e2026a)) (leaf 0x1c62cc558a3)) (.fork (leaf 0xbe1642b853) (leaf 0x1181f7))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3346588d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x146685286)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xf21a433849) (leaf 0xd212414809))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c234450861)) (.fork (leaf 0x1a626c4b893) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x12a64d498)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1be1842f81f) (leaf 0x1fe3ec5f87f))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b235464899)) (.fork (leaf 0x1021f438861) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x151872)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xe21bc36851) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13a26c4981b) (leaf 0xfddf425e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(start h 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 37 7 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 31 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 28 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 34 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x10de14266)) (leaf 0x1822844c891)) (.fork (leaf 0x1a21c430851) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x13be704de)) (leaf 0x1161b1)) (.fork (leaf 0xda19431825) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10d1df)) (.fork (leaf 0x15a27446885) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x125643274)) (leaf 0x1622a452889)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3d47687d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x14d86a)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1c437867) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b22644a889) (leaf 0xf8dea3d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1378be)) (leaf 0x16a2b452885)) (.fork (leaf 0xf21842c855) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de33c6588f)) (.fork (leaf 0x1fa2043e87b) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x14fe9828c)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1d21a424829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16a2644a885) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x12fe584ae)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xc21742c851) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6989b)) (.fork (leaf 0x3105209411822042804) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e220438831) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1422744a88d) (leaf 0x104e02262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(inc h 26 6 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨(up h 40 [48, 56, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 33 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 36 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1338b6)) (leaf 0x1422744c891)) (.fork (leaf 0x1a21842884d) (leaf 0x1fa3e47a8e5))) (.fork (.fork (leaf 0xd20a413809) (leaf 0x1131c7)) (.fork (leaf 0xf21dc33837) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x13866927e)) (leaf 0x1e2304588a9)) (.fork (leaf 0x1c619c31823) (leaf 0x64048))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19623c4688b) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x12263d272)) (leaf 0x1622a4538a5)) (.fork (leaf 0xc21742a84d) (leaf 0x1fa3ec7687d))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba35469895)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x14b866)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfa1b43284d) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1f23a472869)) (.fork (leaf 0x13225c4a889) (leaf 0xf6de625a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1368bc)) (leaf 0x16a2b4548a5)) (.fork (leaf 0xee15c29817) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1458da)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xd219424829) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d638c51863)) (.fork (leaf 0x16a2644a893) (leaf 0xecdd23a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12d653278)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xc217c2e851) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1b23244c859)) (.fork (leaf 0x14621441803) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1538f6)) (leaf 0x2023045f841)) (.fork (leaf 0x1e21c436869) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x10614b) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1015fb260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 38 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 35 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x110e1a268)) (leaf 0x1151a1)) (.fork (leaf 0xb215429815) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f21e43b869) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x141e7c284)) (leaf 0x16a2cc51893)) (.fork (leaf 0xee1bc33863) (leaf 0x9211404805))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1c23746c861)) (.fork (leaf 0x19e27c4780f) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x128649490)) (leaf 0x1d22c454829)) (.fork (leaf 0xc217c2d81f) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (leaf 0x820c414811) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3c841) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14f86e)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1de1c43782f) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xfbdf025c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1388c0)) (leaf 0x1131a5)) (.fork (leaf 0x1b21e430859) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c234466851)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x153ea053e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf61ac3184b) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1de39c718a7)) (.fork (leaf 0x1aa2d44a885) (leaf 0xf25dd3b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x13e8cc)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1021842c821) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x18e23c43883) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x18c7112ae)) (leaf 0x1ca32462845)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xb0559232))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10d1ef)) (.fork (leaf 0x1ba2744681d) (leaf 0x106e0640a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 27 5 (by decide))⟩,(bitC h 15 1 4 (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 41 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(prev h 34 3 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(pinD h 31 1 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨(up h 44 [48, 60, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 46 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x132834)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0xbe13c2580f) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x18ff182b0)) (leaf 0x1ca33462885)) (.fork (leaf 0x1ea1f43c875) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13365f4bc)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1c218428821) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1922a444887) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x11de34466)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c234464851)) (.fork (leaf 0x1fa1f43685d) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1488e0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0xf35df258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x13583a)) (leaf 0x1c62cc528a3)) (.fork (leaf 0xba15429815) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d63346584b)) (.fork (leaf 0x1f21e43a869) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x143856)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xee19c31827) (leaf 0x5a09406805))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1c237450861)) (.fork (leaf 0x340580a012223044010) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x12964b276)) (leaf 0x3a05c0b015229844028)) (.fork (leaf 0x1be1842f857) (leaf 0x1fe3ec7b8df))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f871) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1706d929e)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x10716f) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3605009912c25044018) (leaf 0xfc5f13e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 25 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(up h 39 [37, 47, 7] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 63 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 37 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(prev h 31 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(inc h 34 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x10c611420)) (leaf 0x1422744c821)) (.fork (leaf 0xc214424811) (leaf 0x1fa3e47a875))) (.fork (.fork (leaf 0x1520c414809) (leaf 0x1a232462889)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x139e6c280)) (leaf 0x1e230458831)) (.fork (leaf 0xea1a432863) (leaf 0xf3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1962ac4788b) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13a844)) (leaf 0x1622a453889)) (.fork (leaf 0xfa1842e84d) (leaf 0x2023f47a87d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1626bd296)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1b42682d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1b22644b889) (leaf 0xf7de825a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x11762726c)) (leaf 0x16a2a452885)) (.fork (leaf 0xf21842c857) (leaf 0x1f23a46c879))) (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x14ce9228a)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1d21e438869) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1d2394718a5)) (.fork (leaf 0x16a25449885) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x12de544a6)) (leaf 0x1622b4558a5)) (.fork (leaf 0xc217c2c821) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14a23444885) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x154878)) (leaf 0x20230458841)) (.fork (leaf 0x1e21c436851) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1422744d895) (leaf 0x102dfe260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(prev h 26 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [36, 48, 8] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 39 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 50 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 44 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 35 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x10a60d264)) (leaf 0x17e27c4b88f)) (.fork (leaf 0xe21842884f) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x63e)) (leaf 0x1ae32463847)) (.fork (leaf 0x10a175) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x13f8ce)) (leaf 0x1822c4568a9)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x5b036))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3746689d)) (.fork (leaf 0x1922a448889) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11fe3846e)) (leaf 0x34c3985b0ae14e28843026)) (.fork (leaf 0xc21742d84d) (leaf 0x1141fb))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x15b6af55c)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21b43282d) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23c4748e5)) (.fork (leaf 0x16e25c49817) (leaf 0xf55e33c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x114621440)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xbe15c29847) (leaf 0x1f23dc74879))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1f43d83b) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x148689288)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xf21c434865) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ce39471863)) (.fork (leaf 0x1a626c49883) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x12be50278)) (leaf 0x1762b45582b)) (.fork (leaf 0x1be1fc2f857) (leaf 0x1fe3dc5f87f))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1c236464899)) (.fork (leaf 0x1021e438861) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x152874)) (leaf 0x118a2f)) (.fork (leaf 0xe21bc34831) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xff5f725e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 25 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨(up h 40 [39, 48, 56] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(finish h)⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 31 7 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 48 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 28 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 43 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 35 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 57 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x10e615428)) (leaf 0x1c230450891)) (.fork (leaf 0x1a615429813) (leaf 0x1fe3e47b8d7))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x10c177) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x13ee764ea)) (leaf 0x16e2d459893)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1c237c6e861)) (.fork (leaf 0x19a2b446885) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x126e46274)) (leaf 0x1d22a452889)) (.fork (leaf 0xfa1742681d) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc3e871) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1696cb29a)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1de1c437867) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22844c889) (leaf 0xfa5ed25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x11ae2e26e)) (leaf 0x1ca2d452885)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x14785e)) (leaf 0x17e2dc53897)) (.fork (leaf 0xda1ac3184b) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x130e5a27a)) (leaf 0x1622b45282d)) (.fork (leaf 0xc217428821) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f636c6989b)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x15687c)) (leaf 0x1ca334648c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x105e04262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 26 7 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨(up h 41 [42, 9, 105] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(prev h 40 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 33 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 36 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x10960b264)) (leaf 0x14227c4d88f)) (.fork (leaf 0xc21442784d) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2b9)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1346614c0)) (leaf 0x17e2bc5388f)) (.fork (leaf 0x380400610bc17028020) (leaf 0x4c018))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1922a444885) (leaf 0xdedb636a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x11ee3646a)) (leaf 0x1ce2a453887)) (.fork (leaf 0xbe16c2984b) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b635469853)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1576a754c)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1b43582d) (leaf 0x820f41882d))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13225c43817) (leaf 0xf45e13c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x11361f43c)) (leaf 0x1c629c51883)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x112a23))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ba3346588d)) (.fork (leaf 0x1f21e434859) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x145e84286)) (leaf 0x16a2cc52895)) (.fork (leaf 0xe21a433829) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20238468861)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x12a64d276)) (leaf 0x3a05c0b015229852088)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43c841) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x173ee02a0)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21bc36869) (leaf 0x19231444885))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762744d893) (leaf 0x12f8ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 25 4 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 37 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 31 5 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 47 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(prev h 28 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 34 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x10d613424)) (leaf 0x1c22844e821)) (.fork (leaf 0xe218428811) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1b234464889)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13be70280)) (leaf 0x1131b1)) (.fork (leaf 0xda19431845) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x19a2744888d) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x124e42482)) (leaf 0x1d22a453829)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1fa3d4768dd))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x165ec4298)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1de1c43786b) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1f23a454869)) (.fork (leaf 0x1422644a819) (leaf 0xf8dea25a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x13783e)) (leaf 0x15229442825)) (.fork (leaf 0xc21642a849) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10c17b) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14f69728c)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1d21e434829) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1ea394718a5)) (.fork (leaf 0x13a2644a815) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x12fe5827a)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1c21842f821) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x18a2944a885) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x15587a)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1e21c434831) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ba2744d895) (leaf 0x1318b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [48, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 33 3 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 51 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 82 [84, 66, 18] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 45 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 36 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x133836)) (leaf 0x1c23045089f)) (.fork (leaf 0xc214426811) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (leaf 0xd20c414827) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xfe1e43b837) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x137e6827e)) (leaf 0x1822c454891)) (.fork (leaf 0x1c61ac33863) (leaf 0xc3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1922a444809) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x121e3c272)) (leaf 0x1131a7)) (.fork (leaf 0xfa1742d81d) (leaf 0x1fa3ec7a87d))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x15eeb6294)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1da1c43684d) (leaf 0xa213424845))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644b895) (leaf 0x12d8aa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x115623444)) (leaf 0x16a29451885)) (.fork (leaf 0xae14c23817) (leaf 0x1f23d46c879))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3346284d)) (.fork (leaf 0xfe1ec3585b) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x14585a)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xf21a432829) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1ce38c51863)) (.fork (leaf 0x13a2644a893) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x12ce524a2)) (leaf 0x1762ac5182b)) (.fork (leaf 0xc217c2e859) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f236464859)) (.fork (leaf 0x12621441803) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x153876)) (leaf 0x1822fc50841)) (.fork (leaf 0xe21b434851) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17626c4581b) (leaf 0x1308b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 38 6 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 32 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 35 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x110619268)) (leaf 0x1141a1)) (.fork (leaf 0xea1642a853) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19e3346584b)) (.fork (leaf 0xf21dc34859) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14167b284)) (leaf 0x1762d459833)) (.fork (leaf 0xd219c31827) (leaf 0x5209404805))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1c23746c8a1)) (.fork (leaf 0x19e23c4580f) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x128649276)) (leaf 0x1622a444829)) (.fork (leaf 0xfe1842f85b) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1021fc3c861) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x16ced229c)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1de1c43784f) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xfb5ef3dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x138840)) (leaf 0x10f1a5)) (.fork (leaf 0xf21842c819) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e2384688cd)) (.fork (leaf 0x1fa2043e83d) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x153ea028e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xde1ac3182b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1de39c718c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf1ddc3b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x13e84c)) (leaf 0x15a2944682d)) (.fork (leaf 0x1c21842c851) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14e23c43883) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1578fe)) (leaf 0x1ca32462885)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x119882))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x1ba2744a81d) (leaf 0x106e06262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(inc h 27 4 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 41 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(inc h 34 3 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x108e0a264)) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0xde13c2380f) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2b5)) (leaf 0x19a31442845)) (.fork (leaf 0xfa1d432855) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x133e604be)) (leaf 0x17e2c45788f)) (.fork (leaf 0x380400610b816028020) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c23746689d)) (.fork (leaf 0x19226444885) (leaf 0xde5b524c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x11e635468)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xf61742d853) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e238468851)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x156ea654a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe21b43584d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23c4748e7)) (.fork (leaf 0x13e2644b817) (leaf 0xf3de03be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x112e1e26a)) (leaf 0x1c62ac538a3)) (.fork (leaf 0xaa14c22815) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1f22043c869) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x144e82286)) (leaf 0x1111b3)) (.fork (leaf 0xf21c434867) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846c861)) (.fork (leaf 0x1a626c4a893) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x129e4c276)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1be1842f84f) (leaf 0x1fe3ec7b87f))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1021f43c871) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1508f0)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x10a16f) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xfcdf23e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 25 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(start h 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(prev h 37 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 31 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 47 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 28 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 42 4 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 34 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x10ce12422)) (leaf 0x1c23045089d)) (.fork (leaf 0xe214424811) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1b232462849)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x13ae6e280)) (leaf 0x10e1b1)) (.fork (leaf 0xd219431825) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x13a23445885) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x124641274)) (leaf 0x1d22a453889)) (.fork (leaf 0x1ba1842e84d) (leaf 0x2023f47687d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14c8e8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe21bc3584f) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x105145) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1422644a889) (leaf 0xf85e925a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x11862926c)) (leaf 0x16a2a452825)) (.fork (leaf 0xb215c24819) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x102a03) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x14685c)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1d21c434849) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1da394718c5)) (.fork (leaf 0x16a2744c895) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13d8ca)) (leaf 0x1622b45582d)) (.fork (leaf 0xc217c28821) (leaf 0x2023fc7e8e1))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ba36c6989b)) (.fork (leaf 0x18a29444885) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x181efc2a8)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xe21a428831) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1ba2844e89b) (leaf 0x103e00260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 26 4 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨(up h 40 [36, 56, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 39 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(inc h 33 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 29 6 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 59 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x10ae0e264)) (leaf 0x1822844f89d)) (.fork (leaf 0xe214426849) (leaf 0x1e23a458871))) (.fork (.fork (leaf 0xd20a413825) (leaf 0x1ce32463847)) (.fork (leaf 0xfe1e43b867) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x136e6627e)) (leaf 0x1e2304588ad)) (.fork (leaf 0x1c61ac32863) (leaf 0x60040))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3744e85d)) (.fork (leaf 0x15226444809) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x120e3a272)) (leaf 0x34c2d8570a814e28843026)) (.fork (leaf 0xc21742d81d) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235469895)) (.fork (leaf 0xfe1dc3783f) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14a8e4)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xfa1c43682d) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xf5de43c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x114e22442)) (leaf 0x15229451885)) (.fork (leaf 0xbe15c29817) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x14968b288)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe21a432829) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ca38c51863)) (.fork (leaf 0x1a62cc49883) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x12c6514a0)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x10aa13) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x10b133) (leaf 0x1f23846c859)) (.fork (leaf 0x1021e430841) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17a6ed2a4)) (leaf 0x1822fc58841)) (.fork (leaf 0x1e21c437851) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x1005f925e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 25 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩⟩,⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 38 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 32 2 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(prev h 28 6 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(bitC h 20 0 4 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 43 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 35 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x10f617268)) (leaf 0x3403805089e13826048020)) (.fork (leaf 0x1a615c29813) (leaf 0x1fe3e47b877))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21dc3a859) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x142854)) (leaf 0x1762d4598a3)) (.fork (leaf 0xee1a433863) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1c237c688a1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13b846)) (leaf 0x1d22a452829)) (.fork (leaf 0x10915d) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021fc3e841) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14e8ec)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1c43782f) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b22844c819) (leaf 0xfadee3da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11be3026e)) (leaf 0x1ca2d452825)) (.fork (leaf 0xc216424819) (leaf 0x1fe3f47d87b))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a233464891)) (.fork (leaf 0x1fa2043e86d) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x152e9e28e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xf61bc35863) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2744a885) (leaf 0xf15db3b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x13165b27a)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1021842e821) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3846e8db)) (.fork (leaf 0x12e23c44887) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x188f0a612)) (leaf 0x19a32462845)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x106605262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 27 2 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨(up h 41 [43, 9, 105] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 30 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 46 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 36 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 61 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x109e0c264)) (leaf 0x1be2844f88f)) (.fork (leaf 0xc214427849) (leaf 0x1e23b474871))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x2bd)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x102175) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x134e624c2)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x54028))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3546689d)) (.fork (leaf 0x19222442809) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11f63746c)) (leaf 0x16e29c51827)) (.fork (leaf 0xbe16c2981b) (leaf 0x110a1f))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3785f) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x157ea854e)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1c436865) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2644b817) (leaf 0xf4de23c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x113e2043e)) (leaf 0x1c62ac51883)) (.fork (leaf 0xee1642b853) (leaf 0x1f23dc7a8d9))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1f43d86b) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x144858)) (leaf 0x1ea2d459895)) (.fork (leaf 0xf21a433829) (leaf 0x5a0ac0680b))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x20238450861)) (.fork (leaf 0x1a625c49883) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13c848)) (leaf 0x15a2ac5182b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f438841) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x176ee62a2)) (leaf 0x1101bf)) (.fork (leaf 0x1021c437869) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0xfe5f525e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(start h 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 37 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 31 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 47 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(prev h 28 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [5, 6, 21, 22] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10de14426)) (leaf 0x1c230450899)) (.fork (leaf 0x1a615c2a853) (leaf 0x1fa3d45a875))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x106a0b) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x13de744e6)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xea19431845) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x116a2b)) (.fork (leaf 0x19a27446885) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x125e44274)) (leaf 0x1d22c4548a5)) (.fork (leaf 0xba1542681d) (leaf 0x1fa3d46e87d))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1be35c69897)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x14d8ea)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21bc3384f) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13225444819) (leaf 0xf95eb3d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x119e2c26e)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xc21642a819) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1fa1f43d875) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15069928c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xde1b435863) (leaf 0xc216410819))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a885) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13065927a)) (leaf 0x1622b45288d)) (.fork (leaf 0xc21742c821) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f636c698cb)) (.fork (leaf 0x3105209411821441004) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x184f022aa)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1e21c428831) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x105603262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 26 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(prev h 40 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 33 5 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 30 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 36 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 60 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x10be10266)) (leaf 0x1822844e899)) (.fork (leaf 0xe214426811) (leaf 0x1fa3e47a8d5))) (.fork (.fork (leaf 0x1520a413809) (leaf 0x1b2324638c5)) (.fork (leaf 0xf21dc2b837) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x140850)) (leaf 0x1822c454831)) (.fork (leaf 0x1c61ac31823) (leaf 0x6604c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x13623c45883) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x122e3e272)) (leaf 0x1d22a4538a5)) (.fork (leaf 0xfa1842e855) (leaf 0x1fa3ec6e87d))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x14b8e6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfa1b43282d) (leaf 0xc216428849))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1d2394648a9)) (.fork (leaf 0x1422644b889) (leaf 0xf75e725a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x11662526c)) (leaf 0x15a2a452885)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023e474879))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3344684d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14be9028a)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21c434849) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a25449885) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x12d6534a4)) (leaf 0x1762ac4582b)) (.fork (leaf 0x1021842f85d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23644c859)) (.fork (leaf 0x3043085109211421841802) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17def42a6)) (leaf 0x202304588a1)) (.fork (leaf 0x1e22043886d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x10714b) (leaf 0x1da394668ad)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x101dfc260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(inc h 26 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 29 2 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 44 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 35 6 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 58 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x11161b268)) (leaf 0x1c629c528a3)) (.fork (leaf 0xba15429845) (leaf 0x1f23dc5b877))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1b63346584b)) (.fork (leaf 0x1f21e43b859) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x14267d284)) (leaf 0x1762dc598a3)) (.fork (leaf 0xde19c31847) (leaf 0x11221404805))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1c2374688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x128e4a276)) (leaf 0x1d22a444829)) (.fork (leaf 0x1be1842f85b) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021fc38861) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x14f8ee)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x19214424809) (leaf 0x1d638c658ab)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xfbdf03de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x11d633270)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1b21842c819) (leaf 0x1fa3ec5d87b))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e234466851)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1546a128e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf61ac3182b) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x132e5e27c)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1c220430859) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18e29c47887) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x158880)) (leaf 0x19231442845)) (.fork (leaf 0xfa1e43a865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1131ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x107607262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 27 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 41 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 34 4 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 31 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 37 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 48 [44, 64, 112] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35ec782416b819205ae08f816b82fa05ae0dd816b9e5e05ae796816b9df605ae77e816b9dd205ae775816b9dba05ae762816b82da05ae732816b9cee05ae743816b9d2e05ae753816b9d3e05ae750816b82d606be3f18d0c82db3bac0b6cee902db3cbc0b6cf2d02db39740b6ce5f02db05b40d7c7e51a19008e0c0802380463caa0c0cf1d0303060478f4023804606be0bc81af805206be78c81af9e3606be78181af9e0a06be0d781c79d52071e76481c7836e071e77d81c59dd207166ba8eea836f3b4477041af9e0a06be78181af9d3e06be6b58ea0805305e4014c0291d5d05e60bc81af83763a620bcc179035f05f47444179823e05e60bc8e7880470324011411f8192047e08f8e66819303240d7c17b1ca5032606481af804e06be0d681af9c7a06be71f81af9c6606be71a81af9c4a06be70881af9c1606be69f8e0c8047008c0d7c11f035f05e40d7c029035f06ec0d7c17d035f3c040d7ced1035f3b840d7ceff035f3bac0d7cee9035f399c0d7ce79035f3a240d7ce99035f3abc0d7cec9035f3aa40d7ceab035f3a7c0d7cea1035f3a5c0d7ce87035f39dc0d7ce65035f39740d7ce5f035f05bc0d7c7e91a1900a601481af83763a6a014c029035f05f4745402982f200a60148e7a82f3047c0bcc1c71cd5047e08f817982f6395208fc0c9023f071472140c9804e03260db8e26804f387c013c1791c41008e01180279dca3b42011c0270047071c011c029004706ec011c17d004705ec011c1b700473b2c011cecd00473ad4011ceb700470324011ce55004739ac011ce7b00473a2c011ce9b00473ab4011ceaf00473a7c011ce9900473a24011ce790047399c011ce530047008c08fce27023f38f408fce33023f047c68540239c3e008e0118e2081930714064c1b701933904064ce43019338d4064ce27019303247104027835e009e0dd802782fa009e0148027838e009e0bd8027838a009e0db8027835a009e75880279d66009e74f80279d36009e74580279cf6009e73480279cd6009e72e80279caa009e72080279c86009e71980279c52009e01381c99c1638420e3c17b038f072472b417b9c9605ee0bd8e4c835f06ec0d7c1af1d3906ee74781bb80063a420d7c17d035f06bc746417d9cfe05f60be8e80835f00a40d7c1af1cf900a60e68029839200a673680299cde00a672e80299cae00a67258029805239320d7c1af0377073473841af837606be0d78e5a8377071c0ddc1bb1c91071e0e581c7838e38c20e5c1cf0397072c70e41cfa422073e9078e08839b06bc0e6c1c91cb106be0dd81af835e391a0ddc1c7037706ec71741c78396071e0e38e1a8397483c0e5d20d1c0d07260d781c9838a39120d7c1bb035f06bc71641bb838e06ee0dd8e18838f48340e3d20b1c0907160d781c5836e38aa0d7c1bb035f06bc70b41bba41606ee9048e02836f06bc0dbc1ad1c2906be90481afa40e38020d6d207035b48146ff41a7834e47420d4d1cf034f34848e6400b801642820d1c00b213d0686005909c833f002c84d419da132002e68c909480130024005cdbd0015066e004819b9b76002a003c009000f36e40054005800a001e6d78006833300140cccdad000d065e00281979b56001a0cac009032b35fc0054003800a000e6b2800680030004001cd5f0005064e00081939aba000a0c0c0010303356c001417d800205f66ac800282f700040bdcd51000505e600081799a8e000a0bbcd2302ef346c69841759a4205d668c8d2e82e7346c0b9cd231a5905c668c81719a4234aa0b3cbbf001505865de800a82bf2eec005415b9766002a0accbaf0015054e5d6800a82a32e0c005414d9702002a0a4cb7f001504e65bc800a82672ddc005413196e6002a097c00b025f2d74004412d801604b65ad80088257002c095cb59001104a6005812996a60022093cae7000d0496572800682432b8c003411b95c2001a08ccab5000d045e5568006822b2aa40034107954e001a082caa5000d03ee551800681f32a7400340e5952e001a071ca95000d0386486800281bf242c00140dd909e002a06dc84d00150366424800a81af210c00540d5907e002a069c757000d03463a58006819f1d1c00340cd8e8a001a065c71f0005032637b8002818f14f400440c58a5e0022061c491000903062478004817f123400240bd8912001205dc487000902b624280048157117400240a988b20012053c4570009029622a80048147114c00240a1889e001204ec44d000902662238004812f1114002409588860012049c4410009024621f8004811f0014047c439000d0236002808d886a001a045c005011710cc0034089800a02262188006810f0014043c42f000d021620480008107101c00040818806000203fc3fd000101f61fd800080f70a4c000407383420002037c19b000101ae0c9800080c3038c002405f81c2001202dc0df0009015606e800480a7036c002404f81b20012026c0d70009012e06a8004809303440004047819a0002022c001008b031c00140438002010e062800280830004020c0c3000500fe000803f817e000a01ec001007b02ec001403b812a0002019c093000100b6047800080570234000402981160002012c0850001008e02680008043012c000401f8092000200ec0470001006e0218000803301040004013807e0002007c03d0001) (ReplayFast.packedGroup 6 0x29aa1b2c8e106cb091c68a436394ca347a1a6ccd91a490d261a6834886c31c2c460435d9a3e0d761f8835d9a8a0fda1adc4bb06b713040b842f790c60bda16dc6b505b50d5e1ab8d0a86b30d0c1acc29d06af0cd41abc10f026d0d460a5835182aa05c21a7cd15069f0c4c1a7c061062d0cd66858335864a0cd617f83359ac20cd21a6c34d069f26d468a4345868a0d3e1ab834f9a2e0d264de8d12830b02dc0c243439a160d0e07f834381d204fa1a0cc750683338c128433f99fa0cfe5e98cb282bb057419fc16302e107e60fc833f83fa349a19ec9b313d10cee1f68d1e842308440ba433981d20cd60798170866731dc199c65f1a490cc65e18cba865f2e8c197c25518d9063e413850c80cf0fbc68f405f831e3432026cd09009b013402fc05f00cf00e4033c0671a150cae689832b85e20cae49d832b859a3452194cadb060d0c966858325826e0c9669c813a85e30bc4689431f98620732027c85d1a1d012e689804b809e012e02582f0863b24bc18ec93506370c5468a43199a3e0c661cb83ec86230e2c1f6430d9a4a0c3619e830d8c3608ea184cac506132ae40b9430797423192182c1851a190c0e077830381ce05c2180c85b060324dc4af42ff826a342a17ec3c51a390bbe1778d1285f72fd417dcbf702ed098e43f826285f3342417cc72f05f327d437641e983d20be64338d0e85ef1dd44a942399a2608e611c898285eb308417accf718c90bce56d82f389063472176cd1d05db27d4176c70b05db2e9c176ca7314590bae61082e996260a2a170c2e122910b7616e91a085cf0b848a542e585c24532171c2dd23450b868a182e18332451216ed19d05bb066c8cf422b8456343a142c8d1050908ae6c2822a85b712ec16dc4950a190a5614a916085b30a548b142d7852a459216ad17305ab132c8ba42d3a37a0b4e2dc91be85a326b4168c9b305a326d4168cd1305a33494168c61b05d90b3e24f844a858f001c29942c58b5a0b162d28174858726cc4f542c1934a345215fc761057f1dec0b942bd85ea344a15dc22b1a1d058e3ea816382c63452159cd170567209c159cd0513cd0aae68e82ab87920aae6d083ca85530f2468e42a588e20a962338170854326b44f5429f88ee3472119c233053f319414fc131053f2e4c0bb429d88de0a7623281708537345c14dccef014326ec4f5409d9a4a027604e80a181421aa20e4ccf903910a6656d813c84132224104c2091a250a5e57b8297960605ca14ad15b052b00148ae429390ae2322148cc2f1a210a3e2ac8532851b2c14145cbe119650a261598289923e343a142c8cd02ed0a0e497895a8503061413fc0af1a1109ae634826b9bea319204ac04b012b09ac04ac0950a0d09d60038275979e09d213ec72f14c109ee565827b957e05ca13cc06704f31c34684427594062dba135c50904d7141c135c0a704d702b40b8426797c6099e2cd8d1e84cb1434132cda50a1103360668172847308e4131c88702ed097e5c7825f973605da12cc32f04b30d340e942578de6342212acc3f04ab30dc12acd1304ab189c692425390de094e42c817684a3308465d424f8caa093e6428d24849b08f4126c24502e90926078895684831aac692423f88da08fe231817084771aa469242399a2608e643f82399262260a0eacd1703ab07544f341b9837208e60de823593ce345a119cc6b046737b46344231879a3472117d203242505e60bc911c845b05e488d422982f24462113c179222d05b60b68fd6844b05b47ea422182da3f4a10ec16d1fa1086e0b68fce843305b47e6402380463d9208ec11d1ea1085e08e8f4e842b04747a64213823a3d2a107c11d1e9106060c08f28841b0604793420b83023c92103c1811e4508160c08f20805300a478b420380523c520b5c16b1df107fe0b58ef6823f047c76041fb823e3afa07ac0f51d4907de07a8ea2837706ec74a41f583763a4a0bec17d1d0907ce0be8e828193032473a40b98172398a0f8c0b91cc105ee0bd8e5083df05ec7274027804e38920f5c0271c4506b60d68e1283cf06b470841e1a40a37f20efcd2318910776690862c83b7348430441d99a320eca0ebcd0903af00bc0ebcd33006107560da8d0a83a727ac68b4039807234220e8c92f03a324ec0e7c2f31a2507366108c6c83972e6c63641c9984231920e3c881038f22340bb41b79a3a06de1c581b7882a0f120c9c38b078905e688881798002444a0b6cfc902db064c7e5402982d600a677e8029805206da0b5c11f02d705b40b5402982da00a60148ec8823f03d408fc11f1d4d05b608f816d82f23aaa07ace9f01eb3a84078c0f101eb343407ac77901eb342c07ac0f51a1103c60788d0a82d73b140b5cedd1da1047e08f816b83763a5a08fc11f02d705f4743411f8192047e08f8e76819302e4064c0c91cc902e672e80b99cbe02d605c80b59a1a02d639880b5816a3422011c11d0047008c7a9411d9e8a04760ca8f468047008c08ec029023b05e408ecf41023b3cb408eced1023b05ac08ecee1023b3b1c08ecec9023b3ad408ecea9023b3a7c08ec11d1a1505ae0c0816b804605ae064816b823e05ae0be816b82f205ae0dd816b9e8205ae768816b9e8605ae794816b835e05ae78a816b9df605ae0b6816b9cca05ae73b816b82d6071e74381c79d2e3aaa0d7cf2f035f3cb40d7cf03035f)) (q (ReplayFast.packedGroup 6 0x87421941ef843610d20f5c3c703d73ecc10c41bb9e62083a07acf070409032606480f482fb05f40fb40c9819206ea0bec1eb03e90326064817c83d707cc0f5ce7303d707c40f5ce3703dd07860f581e183c2383a199c33307750bde1d08d10852701d4149428f85ee3442003c007051d0b3e0cb82ce82f705ec68641818302343225bc9eb1a2d0c4e1898d14861f0c3c68a44b58d4a3492256c9a91a29129e4f48d16892327b468b448f9346345201ac0351a1100c60188d08891b25f4689448b930a344a244c9831a25121e4bf8d12890b256c688448392b2344223fc199156d11f65188d1c88bf066422f44798d4e349223ac6a31a4911c63568d2483bb09540ee446d94ce347a235ca371a39119e0038b6e827704ec68541df84aa077a230c8c71a1d11764618d0e88b7232468744599182343a22bc7ff1a1911563788d08831306246864137826e342a09ec13d1a1504fe09f8d0a88a7254c688418b831634320c6c18d1a190fc61f88d1e8897065c2254187830e343201bc0371a1100be0178d0888a328bc68e444f94663472226ca2d1a39112668b8449904e27a203bc0771a15111e5308d1e826b019409a424f8666093e1278d14888b2e7c222cb9102ed0d0e685834384f20d0e385834386863422221c0ff0887043c0b84441832e2a820c9c417032701940c9443f9a1e10fe13188c6887b128c21dc4190a0d10e646884399796240221bc92f0655009e0138e38878f0f1c7ee4435878e3f7a219c3c71fc110c681a9038885f40d481d4429a06a40da213d05d20c1109682e9062866f0cdc8384423866e41ca1e2c3c522790f0e1e1916c87830f048cc43bf877e46a21dec3bd23610ede1db91d687670ecc8ef441f878e3f8a20ec3c71fc9106e81a903c881f40d481f440da06a4102205d05d20c9102682e9066880f41748344405866e41d2201c33720ed10061e2913e87ff0f148a043fd878645ba1fdc3c322e10fe61e0919a87ef0efc8d543f5877a46ca1f9c3c71fcd0fbe19b907887730ee48f8402980523d8a1f6c3b723b10fae1d991e08047008c7be43e99a220fa606883e992a60fa63be817285270194149c07905270a4c684431586a20c521f3cd0d07cf126c1f3c15503150f9668583e581e20f963ba83e585fe0f960318d0887c7218c68440fb9a4a03ee07d83e3820e336a1f0c87307c3216c0bb43df9a160f7e38583df8e360f7e68483dd81da0bfa1edcd0f07b7230c1edc0d511810f6623f8d0a87af343c1ebcba307ab247446040d19a2203464ad80d181a2254a1e9cc6d07a730d469243cf96260f3a1e8c2f71a210f3e5e88cbe879b2f4468f428790c60a1e42e828790ce0a1e6848287815e0a1a1e5cc2b12a50f26498895c86bb34941aec6531a29080e06882c083cf24bc4ae41af9a3e06be24c81af86ba06b61e881ad87ae349a0c0c0bb0303030c0c6417b815a05ee060818c82473424091c02f024734d401a411d8a1e04766d4850c81733b4476c4023804600a608e80299a1600a60c08029823e00a607a8029837600a60be8029819200a605c802982f600a601380299c7200a671980298052048e79e81239e5a048e0fd812382463ad20c0c181035b05ac0d6ced11db1060601481819e7e060610681819e7a06060d78f10804f009c0c0c1ad030307840c0cdfb030337e40c0c1e70303382c0c0cd371c1900a60c080298052080e0ff82039dd6080e774820384060f2678183c99aea3c121e3c2891fb50cde1e383379a2a0cde1e483379a2e0cde8368337866e41aa1e3c3c7079734941e5d06d0797272483543c9a0da0f261a4906a878f41b41e3c34520d50f1689b83c5832e44e21e1c3c3078b34341e2d169078b12ac8b343c3a2d20f0e58b9166878346541e0c007232d0efe8d383bf871e46921ded1ad077b00248d743b9a3d60ee68f683b987720eee63f8d14877347b41dcc33323d50ede8e983b7984647521d9d1db076709548ee43a9858a09021b8d0a306e327dc852436b82060dae0848d26837b2174460416782ce34420b7c0e902df03cc1ad416782c2059e0ad816784a2059e21081679a3a059e20c81679a3e059e216816782ce05be610816f997e05be589816f962a05be686816f837a05be196816f82de0dae1b8830482df059c0b7c15b02df10b40b7c41902df10840b7cd1d02df05840b7c25102df34340b7c32d02df0ea40b7c16f06d70ecc1b5c36b1a150ece07883b3865a0ece1b283b386de0ece0f489528763260468943af8e1634221b5cd0d06d7347c1b5c0ed06d70dac1d7cd0d075f02d41d7c733075f0c141d7c0ed1a110e8e68a83a3935a0e8a166c935059b0b3468943ab83c60eae0f682c4875334341d4cd1f075306241d4c18b075302d41d4cd4106d50e9e4ae8d10874b47ec8fe43a3925e0b0218bc3171a290e864ac83a192b60e8607883a19ba20a021bec37d1a490e6e7b3839b91123da21b8c0b706e10e3e2b3838f975234721c4c497071312840b8438588ee0e1603a82fe87071bb4684437d986a0df21c0c3c7070334f4118437f82f602e21beccdd1a490dee369837b88ea141a1bcd0a306f3281c8524377a16e0dde85c837787560dde1d88d2686e3347c1b8c0b506e302bc1b5ca6706d727d4684436386d60d8a1b7c2871b190ade6198c6a85130adc144c2891a2d0dae68f836b9b9e) (q (ReplayFast.packedGroup 6 0x13e6221813a89eb024c1a8424b8496349a272c7d709c913ce63a8cb889e3124c0b844ef9a3e13be539844689db2c5c276cb1509db3434275c4a51a3d13a60e384e980120292273c86d1a1113960ae84e58f9a13960cc817289c72e1c270cc3b18d911064fc844089bb342c26ec07509bb0a9417f4113822605c226cc2f309b311dc26cc38718cd135e20c8d1e883b2f2420ecbdb02ed0e1e5d38d1c83bf224426b41ad93a206b620e81de80cf347c033c1ad00cf0e1c033cd9b00cd135e4478176870b0e14685444793ea111a269cb131a3d0e1e68f838787e20e1e19d8387870e06b203ec06700fb0cec03ec03b00fb01f469341ad821206b608181ad835a110a07dcd2501f730cc07dc0fb18d5134607684d187c6114a267cd170569133668584cd827613366a4813e8997016469342498492132e07683e285031d8c14044c7847a0c5a236c5991a3d0e36851838d871a4292123cf9b048f091c7cc441b8716106e059802e870331ec1c0cbc719750dce5d3841a85f7344417dc93105f7215424241e983d23442108c3811a39082668f8209882e11b2034c069036d08061b9823483bb38cc0eec0771c6906567f48195859a3faa0b5cf6902d708047b340a584120842042c085014b02940b5c0c702d707740b5c19502d705ac31841959a4a06560ba81958b7e06560ca82fa88db347c236c0b30621055e775815782ae3ba2188c3111a3d0ec661a83b0886b0d740e944338a8e10ce2a98174886345cc218c3c522e90e0e05a8383816e0e0e057838282633194098c13118d50e0e1c1843193ea347a217cafb08532f8465f441b884234721e2cb29083509d65c98274858f0e4c163414380de050e0a183c4884f2e34213cc3b18d110961c8817088372c9c0b9440fa192103e862840f881e106a211cb87083f30c4636441ba1ba106e86c841ba1e6106e877841b8802106e1ff841ba252106e893841b8836107e203841fa3120a521aec9ad06bb26ec1ae43f79a4a0fde4d98d1486f710841bd4121888e0486236812181c60486090817281d703ac1fbc0f702e10f1611f850c8783434c87643bfa1a643a21ded0a92175067685490c081eb03d40ce437f87ee067219bd007078907de80381f683df07bc7f741eb83d63fba17bcf851f3d0b9e7c28fa485cb3d6c7b641bb9eb63dca0bec17d037503d607a82138782084e1df8213877a07be0f7821386fe084e0648336840f0bdc68640c985ce032617280c98426032608f8206804f009c06441fb804e07ea05cc02701711016013840481eb009c07a43c1804e0f021dfc027077d0ef601383bc83df009c0f7437f804e0dfa19bc027066d0b9e01382e685cb009c1724213804e084a103c027040d047e013811e883b274c626435f86be13621dac5c5076905ae2e285c2817302e40b5440581723bca0fdc1fb080903260648eee880b032477a411f8192047a1dcc3b923e90b6620291f4834f470c0d3429585b246ea112c2950449106e14a917e82f343e40bc4403a1f2100a207d0f70805103686690e087f74334871400b801642d21fac3fb216508761fa821c87e70fcc10e440b9ffe405a1ddcfff203105b67d7816c85c73ebc1dd402380463e5a106c0231f2907fe0ff820c82d705ac17140c981923b52204d1f923f9078670681e085bb383416e42d785ae46e2112c2252301101e112917a844308848bc40c981923aea05cc0c901710ee68f483b8880b479c1dc41a7a396069a0d4d1c903510b668c682d8852b44b414a4179a21e05e2201d10d02f108b6885822c880344241164229a20e08a21ffd1050451089e881822687fb4404113400ba126002a1fdd0910015068e84681a2834342240d0419fa10a067a0ced0810339087682c821c8437415410d4219a0a608621fcd0510431083e827820e840b413410740f581ea08121fbd049040903d607a904a87eb40cc20643f3a06210321f7d02f081d0fb6816840e87d740ac20d43c7a052106a1e2d027085d0f0e812842e87830f0421841f7a04210c207ac0f503ed0f0681180f581ea40121dfd00901eb03d47f643bd81ea3fc20b6cfc502d90eee7e3816c83eb3f0c0fa43b79f8207d20f9cfbf03e50ece7de81f283e33eec0f843a19f7207c20f7c3a103dd07ae7da81ee81eb03d40f543a19f6e03d607a8f9c86ff3e8407ac0f51f050cde7c380f581ea3daa173cf6f01eb03d47ac42e581ea3d7210bcf3b042d085679b821484270b9410941bb9e66084a07ac0f503750b9607a8f34841b3c4c10642e39e220832105cf0d0415081e171820682fb3c2410340f582fa03d2171cf0b02fb05f4776411f82fa3bc205cc11f017107ee0fd80b882fb3b4c0bec17d1d71009e013837e845f47fc11742e1a40208ba0f0cdf903c10b766fd81e0834f069c1f541a983520eca0d3c1a707d906a60d483b685b30b641fa42d785ae0ef216cc2d907ed0b5e16b83be85b30b6417142d785ae0b7216cd19307f10b5e8c883c0852b0a541fd4225844a0ff2110c22107850a5617082d6844b089416c422184420a52170c2e122b108961129156844308848aa42e1866e0b92112c22505cd088611082e0866f44d41ff4225a2661002110d1310789087620383ee84371024201421988161012107c42508450816213833683ef407c214416d82da0fca0fac225083907ce110841e83e3) (ReplayFast.packedGroup 6 0x31b2082c44f020b041422644c7898e344a17ccd0905f31dd417cc70b05f1161623c85859b2611c22c1c6bf1a4916062c08d1688cf2f64233c9f308cd160648e823488af1dd422bc72f08ad0dc61c6837186e2347a2bfccf905d515f6148857d8cde15ee1998cba8af3345c2bcc9ad094d13be5d38c6489170954245c333091733141a2cd25068b0d1411d44759a3e11d658284ee851b0a3468f41199a4a046611d81199b8211d2066c119019b0334245457787b215de23d8c64824b0944092c125196515d65f0857595f632ca273cd1109cf03c4273c0ed09cf139c229456f8ade343223ecc3902e5118e86784638a520ef21aacd2506ab13241aac35504750bc62628d26847f118c11fc389047f15b411fc50b047f12ec11f420388fa080e6f2845080c3018417840cf819e080a2b9ccc518d5147e116851f844a147e893822987fe08a6114851f8a3e43aa2b8c61b0c9915be0c6856f9ae60c122accc7b0ab115b6287856d9b6e141a261cd8912010f1626183c487630ec468943c5897e0f161e2856d800605c227dc333062d01a60348d1c84fb347c13ec9f504f90b8e27d82e28ad7014c0b84569884215a623b850689133e24244cf8b09133dfc244c16b05c9046624481198232122a152cd0b054b110c152c2a5026d06be216850681630424058c10f016303fc058c1030163347c058c4af016306bc058c0b10ad30c64221415d9dd60576774815d8a4e05760ae8d1482c73bac0b1c1631dd10b5e8c282d785ae4702080ceb50203040475b4001800234a22b3c21509550c3605d830d815a0c3223fca0f08fd0a567cd829591a63e62112d129044b089414ac4070529158e2b190b88ab7156c2b3c39d0acf0a742a5452b8a560bfa2b1ca17216d157655d855d958e05ca2adc4930ab712ec285439d82e20e7614e839d893a141a1c6c39d071b0e346844295a3120a520efcf6903bf077c7b343dd80c60f721f4cd1107d321b41f445599a2215662ac8176832b3fa40cacfeb032b06542adc93b1a2915661298557926e12122aacd130aab122c2aacde1090d15468e3855185a6069a233cb9f08cf30ac233454f9a26153e497848a814b02947b3454d815e1536684854d90c60e0a28ec51d00bd118e231854b898214222a4c35b0a11151606c84848a871294182451d89420d42279c9ad09e726cc279cd1309e7186c69244eb974e13ae1b982fc881f342c207c477081f019409e414180ca0506221814086af342c1abc06506ad0b8e54282e39502141a109c4bb0a19077617f81dd84f20f5a0b6c51d02db150c207407983ba01e603c821281930774064c0790191008e011816c842f008c171402780f2009a0fdc07903f5047e03c811e837707740dd40b98172085a202c079080908962a1822485cb077417242958a3a0a5216bc51d05ad101e2a184068443150c11040f580f203d60ee80f483df01e40f7c1dd03dd12ae0ee8f5e88db07747b0402980523dea1e6c4a5079b0f341df42c795020b1a1fecc2108a50efe25583bf895232ca163ca85058f29d4163c4eb0a0d09e613c82c780ee343a154c34505533494154c9bb055326cc154cd130553096468a422784f2089e031845c841b308427940a9813a02a605482a88413439c104ca4321c900b6018802d83ae00b60168d2683ff1554163408387fa020e11380838a3e0efa00cc0190107020c69341c588da0822011c02900470834011cf8100473dfc011c023038b3d9c0e2cd831ed102e603c80b98172071678281c59e0607160e281fe8a3f43ec28fc51f21f9150e8a7854387b2454228ed1b70a3b099c8da4029805207767aa81dd83d23d5a03cce3500f301e40eecd1d03bb077428ecd0f0a3b1c6c71940799c6a01e6685807980f238ca011cf79004507fe20281fe871b0e3428ec51d1a39150620885fa8a7f11ec21d407d821201f6081807d888601f604b807c882f347c20bc4b30623105c188c3111a3d0e568518395872a429218ac3151a29073e27481ce862302c41884025860a0096012818a87b7308c1edcd0b07b7343c1edc3db0a7f09e429fc2ff0a7f0bcc29fc64518c914f602d817087530ea469242f180a60bc229dc38b005d14e620a8539894a141a29bc3d90877129421d45359dd614d63ec8ee88a6731b4299cde718d514c62598d1e8937126c298c4b10885061625981848a2f24e424144619a1e118628b84608a5f21a4297ca0308cd131e497823885933454164c2c9098d14b607e81708a57025409b443f985610fa278c49d09e114a685c85299b3a42da1ced0a3073b0e7485243d19a220f4661083d08a4f3bac293c7d51dd1149627685259612141a291ceb50a47044475b452180b2148608581368a3f439c28fcda321c913be68f84ef8e6613ba28ed0a30a3b27fc852451b972a146e4fd84668a03342c280c0750a0114667b48519838e3d9a21fcd0f087f10fc28cc2630a2f375422d4515840a14568938515833e14561ff8515a15a14568788515a17e4352289c3050a2735d40c84511813e14460a7805e8a0b13b4282cb050a0b2c24282c1851a3d140e68585038e16140e13c85039a3a140624082fe895f1264257c4af02e113fe23d850689fb219427ec85502ed132e08584cb8042132e0b884cb81220aaa038c071099513ee53a84ea87c7343c1f1c27907c701941f1c3e308b1)))) (q (q (ReplayFast.packedGroup 6 0xd2c165405599f2345a01cc40f0073015401c4213892e084a0f1c0af03c50136222804c86e30dfc1b8c37103ed1726293802685cb05f417244f989f2342a2c3c5871a290cc663d83308b6734942d9c6530b65169e6398cb886230c4468f45a1888a1172161c2c31a2d0e6668f83998b420e661cc833a858733a416142cb9a2a0b2e16583148a3f147c2d3d0c50b4d171e04b803085970b2c0b845c5851208d20f1c1e30b8b08f41b745bd833e16f628f85bda18a0d4a1d8cd13076324bc1d845a7a1be0d4a0f0c1b30b4d005e2da8017882617ea008cd0900230b74008c1e10023004400bc0171a4d0d4e0ce8353a1b60d4e2318179a1ea05e20dac3531a4d05e60bc81b48923378c248415782ae05ca217cc7d085d0ffe2de83a4834306841ff42f189920bc22e1c5d508f1156e582855a8b83267424243a1874214a22dcc149089d155e42a85568b5f33a42d7cc750b51051e060814781860d12035c14700d505d61d481758c2e05d22b3c19f0a3d061e02f81879af2061a0a2c14500bd0dc617b81ea807300e46844195931a1212026c2631195002e2d7800b832a002e026800b86e2002a231c37108c5102e026856680f3065403cc04d00f1032602680c882fb01340be43bd86e20ef20cec371033903d60ca80f5809a03d21fac37107e907be02681ef832a07ba0f5c19503d5008e011840b832a102a1ddc1950777008c1dd4529832a3fca28fc371215914762d79124805300a47d5406d80da3dda26ac0291f5910d60ca8ff6884b06547fd43ff86e242ba1eac37121610f062d79126872b16bc89441579dd6055e0ab8528871b34941c6c14b0b710de628e8304837b06f46874225886a345a0b6c5af02db43240b6d0c502db437c0b6d0f302db10040b6c17902db08940b6c16d06f3449c1bcc4cb07fd0a5656884ee85070f5468740a5814a3da20dac5af0369085e1418d1081070f0404141b5a1e2147a011c0290047085c011c1b500473454011c023052b0a547d841b5805206d61238216805301b4014c029036b3dd40dac379036b344c0dac1b5071b05ac7bf437980da0de601483799eea0de60da837987363e020cac1951a210dc61b883799a3a0de61c6837986f2347a10bcfab042d0cf6612845281730cf468b406d81720136797804d82863cb2017c06d005f0134017c425005d0de61bc8395872a342220dc41b1a110d7e276835f960a07120b4c5a902d332e40b4c4ed038905960b2816989aa05a61af81688b7f24cc24145bd8aa20b6226bcb1309af135c29243c99a220f2642a83c885f3342417cc86305f1155649885548b7712942b745298fba3452203d0c9080f4374203d0df080f433c203c52921850b5e80783c68443101c110c22105af462416b45b982aa16e61ad85b982e216ce30c823a8a3730ac28dc8730a3516c64fa812088e30d6c23845afa24216be216911e8b5b283c0bb42819a1a0a0607882808b5732cc2d5c1591971169643185a58ec616922d4ccb90b5337a465d459d84f2342a1ffd0bf07ff0ffc2ced0db21dd156e67f8cb287bb0f7468542398ab6342a095cd13025704ac11c40db81b6097a232c4650b3912b6029831a82c334540b0c9ad02c324bc0b0c3a302c305842564039807216a669e80308383050c0e0c1c1046913865c784e08b4f10842d3c4770b4f1b342d3c4a90a0d15ae060856b814e15aa100c14304030a2410045a59272257a2cfc4150a0d167635a859d898214322cdcd0f0561013e031804f809e070a2adc06305fd100e2768403894a100e25484038516347a1b3c1b103a90aa61b382a985120aa615481d286d3050c1b4c369094d0ff635f855a842b344410ac86307f9002e80e800b8172002e7ba800b8052002e7c6800b9f5a002e1db800b9ff6002e809800b87da002e10d800b8046002e205800b87e6002e0d1800b801608568588215880a085610582158ace08567b882159f1208567d48215876608567fb8215a01e08561e3821587f208560d08215a15e0856864821587f60856013821582fa0856172821585ce08561d082159fe608568058215878608561028215833e08568568215a18a085686f8215880608522c8c3d90b23342c2c8c1b30a0d080e1018d1c8ae311ec2b8454b8366152e237854b8712152e232854a88df142c237c50708df11bc1ad42f385e604ea2c7c91303a516362f185068b1711ec685458985121626156823489974344265c529219d12c623d8d0a8287050c685437d8ca60df211ccc3b04710fde32883f78cb20fda1c3cd0d070f0c141c3c05f070f06041c3c4b10ad5070e03181c380ca070e0e18387870e343a236c2ff0387018c0e1c27908b100a60148f92836b00a47c840b9817211b20a1c1b5028734340a1c8290287070c68b40fd81fa132a035c06b0285021634a808483cf079c688445788ae3432275c38f09d50f8e03a83e2830b0cb40c2446790ca119a2c3c2cd062d14565e88cb288c74354231d0d708c7118c868426b88f609ae1ec826a89571254255c49f0885122668b8489923a122668084b6842b101410ac20b042b0854244c4ab0913344c244d01d0913148c244c3c70913009c244c3f9091305f4244c1a1091306ec244c4890a2b42bc28acfa30a2b430c28ac3a10a2b436428acff30a2b43d428ad00b0a2b100428ac3c30a2b1454112444d820e) (ReplayFast.packedGroup 6 0x9ec0cdc3b50337066c0ecc14903b3000c0ecc5a503b30e240ecc35b03b3152c0eccd0903b3117c0ecc42103b3104c0ecc05103b10f6e04983db894a0f6e24b83db9a3e0f6e22183da881324bc241425784ae0ad2200c4ed080319fc65943db9a260f6e61d80d8875f09541d7cd17075f0a241d7c2a9075f17541d7c42503a504860578121875e04821b0c28906c3343c1b0cd1106c302bc1b0c25d06c334241b0c28706c1095e20083da82433444090c0b5024302bc090c54d024316c468440d39a3e034e68480d393ea034e68880d38812034e16380d3820e034e09080d38b62034e069825688c72e342dc444184521106413843a87b7345c1edcd1107b730841edc53307b709541edc28907b70aa41edc23507b7074c1edc44107b70f6c231c57d08c7118c247c241091f26cc247ccc5091f32fc247c7f7088f081c223c4470609118e22084638562118e2ea84639a1e118e14a8506888f09742c3444187b2110627784358562343a1edc3db086b347c21ac229086b209c21d4401894a100668f84019a22100633f84019842100627684019972100665984018a661006144840187b610060e9840189b6122a1edcd1107b730841edc53307b70a241edc2b107b7343c1edcba707b70f7c1edc3db0803100422e4425998a090220fcd1f083f1ccc223440b99d20282204cd01060d0ffe1618d248517307c145cb0d051508be1ff822e874b0e941174407881208ba13ecd1f04fb2c4c13e4275983a09d2200c14d01b10b862778d1c845f08bc170c22105c107d67d381f48623014469341139a3e044e2ca831082033ad4080ceb70203040408940ab814e02ae0558344818f08ec063c0c708f10cee0b8833b8c4a12d20dac5ef036b179419d419d833a118a039c36900e70904039c07303690ffe1ff8d2487e3111468e43b78ae6074a038cd0b00e306cc038cd1d00e30514038c18700e30c14038c071076f349c1dbc155076f03f409e439580be0e5627a856e839f09341b740c38186342206dcd1301b718e406dc0db039d07d626a81f4805300a41db406d80da3e3a0ddc06d1f1905f60be81ba845b08b41ca41f583ea10921dbc3b7084907ce0f9843487670ecc21a402f805e34220bac6b902e90f566f5853a81fb003c07e42b7856e345a114c2291a1905160a28d0c8503155c688412b8ec20a02094c12902550f4e56885908783163c68b41ed8b2607b2029c0531a19061e0c38d0c87272f3428d43698b0a34921a8c34906d106160c28d0c83b70a440ed42f384420bce36982f38d7e0f4a160cb130a290ade4d681d283ff402c0ffcf8903fd0a9686e82a5880e43420f8c1f10a5108a605b8542836310041ca41a383460f520bcd0d502f1020e1148083810606c20abcee902af14d40ab426b85ca0bda073c0ef01cf342c073c07501cf1334073c0e70549046e562811a81df342c077c08901df022c077c0ef09b90886361822199c63492050c0a11a2d07fe7d183a083630f040d8c51d0441067e0508d16831b43240c6c19f031b0fec28f416586a2017a093cd11024f21b408ecc2108a5046e581844081f7209c07dcb0901f71cb440440db983a0e4a06ccbc701b32f640bb40879a16021e043840a807700ec68840cf92260d9a040c1770103097c20f403b8d9a00ee2e8803b99c600ee685803b81e200ee610803b807602063fd80818eea020665c80819a12020663980818366020615f80819866020667180819a160206369808198d60206299808080771b6401dcd0b007706cc01dc5d10077338c01dc03b019f1b34067c5cd019f1b4c067c289019f342c067cc21019f03c4067c1d3019f033c06ccd1d01b311dc06cc2ff01b309e406cc3e301b3019406cc07501b32e3c06ccb9b01b3342406cc86301b3116c06cc0db01b331c406cc17701b3036424240db8b52036e2978d1e819f3084067c533019f3314067c5a9019f14bc68f40b9974e02e65688c6e81030f64040cd1d00df019417f40538316014e6a9818c80771b4c01dc6d90077345401dc5d10077173401dcd17007702e401dc6cd00771afc01dcda90077344401dc7f10077345401dc9b30077342c01dc1b1007731d401dc0cf007703c401dc3410077308401dc20d007707fc01dc267007737a401dc0fb007713b401dc0f90077347c01dc173007702dc01dc0050077049c01dc11b0077063401dc3f10077036c01dc3a3007700ec029c1c900a709ac029cd1300a70474029c08100a70bcc029c06f00a7014c0b2c10f02c907fe61081ff841a07fe29d81ff856e0a5a0adc06505fd036e24780db8582036e0ad80da83db07b40ff452f816e16ea1c9cb9b07272f6429741a5872609320a2c1a5028917762d5825e8bb715ac189429390aa0a4e242829385fe0a4e06c8292835b06b44e645d18d7e349229dcabb0a77157429dc297030331f465c417b82f606060c081188187019429d40ad815a030e08c80c38186174605d818a815b02b42e8c0c10315102e23484f88417082c205446b88d617466e584508b9f2f442ad44759a3e11d65f084748a7b156c68f43e787ce1372253cfa3094f0e8480543158a7a0c520d8c143036306c425342bb9a1e0aee6c082ba8b9b343c15844cd9a16133626685cd81fe13722d8cd1f0b631d8c2d84429960a10a22e5c2cd09090d46234835188e60d42165cd150597)) (q (ReplayFast.packedGroup 6 0x81e68882079842081e1448206849713b4125cbc7049714c42d5420787b6343a0cdc4ed033733e40cdc131030f34440c3cc21030f342c0c3c289030f11dc1494183815604f20adcd2702b716d42a04157927a257a092c3850015048617d825e801733e4005cd11001704ac005cc2100173474005c5330017002c090c15702430efc090c2b10243343c090c4ef02430f64090cabf02430f4c090c50d024310b4090c5370243347c090c121024b119c092c19b024b0cb4092c321024b04940adc25102b734540adc27b02b70d040adcc7b02b70a040adc00302b734940adc17702b70d6c0adc44b02b727dc0adc2ff02b7167423140d39a22034e61080d399f2034e19480d3858e034e1df80d38a66034e68480d384fa034e10380d3860a034e17f80d3816a034e2ce80d282af34440abcc2102af33e40abc29502af343c15841018a0a056a005cd1100173084005ccf900173474005c533001704ac005c18700170cb4005c32100173454005c2b10017343c005c295001713bc005cba700170a04005c3d90017002c080c3d302031434080c42d02031064080cd1f020316a4080c5af02030364080cc7d02033494080c149020309ec080c21302031304080c00302030bfc080c17102031674080c44b020327dc227400b9a3a002e688800b9842002e67c800b8562002e687800b89de002e55f800b830e002e190800b9a2a002e565800b82ae002e685800b87b2002e14a800ba306002e140800b9efe002e821800b864e002e83d800b865a002e8f9800ba006002e299800b84aa002e867800b9da2002e8f1800b9f62002e276800b879a002e0c1800b894a002e250800b892e002e2d5800b9972002e106800b9e0a002e68f800ba1f6002e080800b8666002e63e800b9a4a002e117800b97b2002e06c800b84f6002e16a800b8a32002e2b1800b89c2002e001800b8b4a002e689800b8016092e2a5824b86b6092e684824b85fe092e1b4824b86aa092e7cd824b9f32092e209824b8856092e028824b8b6e092a0c3cd11030f30840c3ccf9030f34740c3c533030f342c0c3c2b1030f343c0c3c295030f13bc0c3c3d9030f14dc0c3cd1f030f061c14ccd0f05332e9c14cc2670533342c14cccf90533344414ccc2105330a2414cc2b505330d8414cc23505330c1414cc2f905331fc414cc4530533215414cc0d903af05340ebc22705fd061e68e81879a22061e29b81879a3e061e610818799f2061e25481878b52061e1998187892e061e25081879a1e061e5d3818784ce061e1448187856a061e15481878572061e1b08187854e061e0e98187875e061e2458187998a061e69281878a96061e26281878992061e26081878006061e13d818798fa061e68a8187862a061e1a781878486061e0a581878532061e6938187830e075e02882f883370c140cdcb1302b732cc0adccbf02b7165c0adc24f0d1104ae095815b9a2e0ad2095cd1102573084095c1d70257056c095c401025715f4095c19b02573474095cd0b025711dc095c3b50257343c095c4210257141c095c25702571414095ccbf025704ac20b43b583ae0ed60cd83b5870a34720adc1d702b7066c0adcd1d02b70e140adcd0f02b734440adcc2102b7342c0adc47702b7056c1dac539076b347c1dacbc7076b0f6c144415b83ae056e0cd815b9a3a056e1c2815b9a16056e23b815b9a1e056e688815b9842056e1ea815b865a056e193815b8642056e68a815b8502056e220815b876a056e2d2815b82b63422220cb43088308d414443d583ae0f560cd83d59a3a0f561c283d59a160f5623b83d59a1e0f5668883d598420f561ea84419a3e11065e3844187b60a221eac44107ab0a241eac2b50469095e68882579842095e19682578642095e6a9825784a2095e2ad82579a2a095e68f82578502095e63d825784ae0f5612f83d587aa319220bc289082f308420bc2b5082f0aa420bc2b3088d04ae610812b850204ae095841798f6105e63e841784be105e2ae8c6480df01bc68443db9a160f6e14983db84be0f6e1f182fe85270a4c685413184ce04c66888131984204c60e4813182620f6e12f83db81b20f6e2d583db9a3e0f6e20b83db830a0f6e1e88d08876b30841dac5ab076b0f541dac25f0391095e06882578b4a095e0f480c2825704ac28b41db9a16076e03a82fe83b3374424141d799f2133a0cdcd11033730840cdc25703370cb40cdc3210337354c0cdcd15033714cc0cdc2550337066c0ebc57d03af10040ebc12503af09440ebc34103af31ec0ebcd2503af0ac40ebcd0f03af0a540ebc4ef03af0a040ebc3d903af041c0ebc3d303af09ec0ebc50d03af084c0ebc00303af24e40ebc0d103af16940ebc07f03af13240ebc4c103af05c40ebc48303af07a40ebc86503af10ac0ebc09703af0afc0ebc03103af05dc0ebc1d703b3014c0ecc02b03b330ec0eccd2703b3344c039c5b700e5066e688819b9842066e12b819b864e066e299819b8642066e68a819b865a066e158819b9a1e066e14a819b89de066e1ec819b8336076628381d98832076668f81d98b52076619983ae833734440cdcd0b033730840cdc4ef03370f640cdc29503370a040cdc533033709540cdc4ed0337024c0cdc4a503370f6c0cdccb9033708340cdc1db0337347c0cdc299033731f40cdcd25033718440cdc0d90337) (q (ReplayFast.packedGroup 6 0x2d600580b586ea02d603b80b581ce02d600580b5816a03e607c80fb98ea03ee35f8d2481f301dc07cc0e701f3002c07cc6cd01f303e407dcd1101f733f407dcc2101f7304c65d40f981ce03e603b80f9801603e605a80f9858603e635f8d2481cf039c07cc47b1a15039e07380f997a203e668f80f98da610ea073c0b501cf3444073c0fb01cf2474073cd0f01cf0414073c0f901cf053c073c0e702cf24bc241414f9a22053e078814f9ba2053e11c8d0881cf039c0a7c1050905039e07d80e7923a039e68780e79a26039e07c80e78da6039e68880e799fa039e08280e7879a039e28380e7885a039e28680e7816a039e49c80e7829e039e19680e79976039e63d80e798ea039e63e80e79a4a039e10980e78982039e68580e787ba039e07381678606059e68481679a3a059e17f816789f2059e1f0816784f2059e0cb81679712059e0b98167941e059e55f8450829f01dc0a7c6d302bd03e608280f9890a03e607d80f9923a03e668780f98da603e668880f999fa03e608280f9879a03e628380f9885a03e605a80f9926e03e649c80f9829e03e619680f988a603e665980f9997603e607880f981f2059e63d816798fa059e17f81678a02059e11c81679a16059e0b9816784f2059e68e81679a12059e1c9816782ee059e50781679712059e55f8450829f1b4c0a7c07702bd04166108d1081f702d407dc0fb020b33f4082c105029f0f340a7c507029f053c0b3c24b02cf0c9c0b3c2c302cf074c0b3c34902cf13cc0b3c5d70481053e03b814f816a053e07d815e820b308468840fb8dae03ee35d83fe81c7194c34440b5816a038e03b80e38bda038e00580e38366342a06ec5331a39034e19080d3813e034e0a78190800f001c12640b580ee02d668a80b5864202d668580b5836602d6369815e80ef344403bc077016b308405accfd016b245c05ac1b9016b02d4069c86d01a73424069c85d01a7343c069c3dd01a70ca4069cd1d01a711dc68540b5856a02d668880b5922e02d65e980b5984202d667e80b5846a02d60e980b581a602d605a80dd9a2203763fa80dd8fe2037648080dd9312257a05acd11016b33f405ac077016b308405ac917016b075405ac0d3016b0f3405acbd3016b074c05ac0dd016b09cc05ac305016b08a405ac0b501c702bc071cd1f01c72404071cd0901c710bc071c43901c709d4071c8cd01c72624071c99101c70a14071c23301c7257c071ccbf01c72e1c071c0e301f71d8c07dc47d18d903760788452813b02740c140d39a16034e68880d39a2a034e67e80d39842034e48b80d384e6034e0e980d38692034e5e980d3846a034e2e580d381a603763fa80dd8fee037626180dd89f632fa069ccfd01a73444069c91701a701dc069cc2101a73454069c1d301a7172c069c3cd01a709cc069c34901a70374069c0fb01a70754069cbd301a715bc069c22901a7062c069c0af01a709a4069c14b01a70554069c31701a70a74069c1dd01a70ccc069c25101a70f9c069c0d31a3903ee078845281bb344406ecc2101bb00ec22940778da601de48b807799fa01de0dc80778b1601de12b80779a1601de273807785fe01de688807780ee037668580dd9a1e037642e80dd84f20f5a03bc58b00ef095c03bc27300ef344403bcd0b00ef0f7403bc4e700ef342403bc50100ef0bfc03bc13b00ef347403bc07701bb037407dc47501f702dc07dc10501f70c1407dc51301f70f9407d410589da0416259833e81bb347406ec2e301bb139c06ec91701bb33f406ec3cd01bb141c06ec50d01bb0374082c2350559037668880dd99fa03761e680dd9a12037643680dd81ba04161f2845281bb342406ecd1101bb347406ec39301bb21b406ec27301bb2f4c06ec91701bb33f406ec30501bb062c06ec0b501bb02dc06ec56b01bb240406ecd1f01bb107c06ec19701bb059c06ec38301bb27d406ecafb01bb1d8c06ec45501bb05cc06ec0dd020b076c0824257984234420c4c0f10a0503ae0758189892e06260aa818881d702bc075c0eb06f106560ca81d2849719d42bd420788d634720edcb8902ed066e2d6817282bf342c0afc15f033703c40cdc0ed033734240cdc2150b35057e144815f9a22057e685815f8016057e0af819b9a3a066e240819b8a02066e687819b9746066e1f182fe82bf34440afccfd02bf0a240afcc2102bf2e840afc5e502bf0ad40afc5ef02bf0ac40afc23502bf057c0cdc82703370f3427f415f86c2057e1e6830482630b3468a400b9a22002e005813181e204c661081319a1604c6076813188a604c6684813190c604c668782b08017002c098cd17056904ae196812b864204ae1c08d14824b057c1b141018fe2120a005c1250017002c080cd0b020333e4080cd11020304ac080cc21020304c4080c101033733e40cdcd11033730841df4131801604c668781319a1604c623b81da820315a4080c2570201049600581259a1604960928131833604c62b481318262081e1ec820799f2081e68882079842081e1448207856a081e103824b846a092e159824b82b2092e5e3824b9676092e65c824b830a347a098c00b02630494098cd0b0263066c098c5690263343c098ccf902630a24098c2b50263061c098c23502632d0c098419b8016066e092819b9a1e066e0cd824b87b2092e688824b9842092e67c824b8496) (ReplayFast.packedGroup 6 0x1214038c33300e303c403840cd98423442018c0150063151c018c5530063003c018c0730063342c018c1b3006314fc018cd1f006300c4066c5c10b5101ce19080739a2201ce0f4807390c601ce13f81ce80633084688400f99f2003a012c3df08b1003e0078025856a009611a8288801f01cc007cd15001f342c007c1b3001f14fc007cd1f001f3444007c015001f0e3c007c097001f03dc007c5a9001f16bc007c333001f003c012cd13004b26b4012c289004b0ad40e9400f8366003e692800f8426003e15a800f8c36003e066800f81e2003e3f8800f85fe003e27c800f8276003e0078025811600962508025847e00960128031885600c62098030819b120c066c98d019b074c14440739a2201ce00a8073871e01ce6858073812e01ce0d9807381d601ce078807380e6033613c82fe80e703ac039c0f100e73454039c01500e73444039c55f00e73474039cd0b00e706cc039c53f00e7347c039c46700e70e3c039c0f700e716a4039c38100e70a04039cc7d00e705dc039c0fb00e7344c039c073019b26b4066c92f019b221c06640fb802a03ee68880fb9a1603ee0d980fb8a7e03ee68f80fb871e03ee04b80fb9a2a03ee2d780fb9a4a03ee10980fb89f203ee04580fb847e179a07bcc211a2103ae19380eb9a2a03ae68580eb836603ae29f80eb9a3e03ae07580f7890603de2d480f7931a03de0e9828881d7308468840d38786034e19b80d3a03a034e0f580d3873609aa04bc3d9012f11ec0e440739a2601ce4d6807398f6131a00bc575002f0a2c0b94015802a005e68580178366005e68880179842005e67c80178016005e20180178ad2005e68e8017802e01ce68782b0802f002c00bccf9002f344400bcc21002f217400bc4ef002f034400bc537002f09ec00bc5751a3d005667c8015856a005600a80179a1e0ac200acd11002b342c00ac1b3002b14fc00acd1f002b005400bc0eb002f16a400bc333002f005c039cd2500e70a24039c40b00e7344c039c073012f342404bc863012f114c04bc485012f03c403840739a2601ce11a807388f601ce0d980739a2a01ce04b8073890601ce3f88073864a01ce0878072812f03b404bcd1300e33454038c32100e311ec038c1b300e33444038c2ff00e304ec038c00f00e3040c038c10f00e303fc038c38900e3141c038c0d300e310ac038c41300e3349c038c23700e30d1c2c34017802a005e68580178366005e29f80179a3e005e07580178b52005e07b80179a26005e00b8071833e0a2200bc015002f342c00bc0eb002f344400bc067002f06cc00bc53f002f347c00bc5a9002f03dc00bcd13002f11ec00bcd15002f0c8400bc333002f0a2400bc2a9002f0ac400bc2b9002f0a9c00bcd8d002f074c00bc235002f005c038c09700e3114c038c48500e303c4038c7f100e3161c038c96100e31444038c25d00e3118403840979b1a025e190809788f6025e0d980979a22025e4318097850e025e684809784ba025e1228097847a025e0768097812e03ee02f80fb863a040207bc47b01ef06cc07bc21301ef345407bc32101ef0ccc07bc61b01ef0d2c07bc2c901ef193407bc0f701f7333407dc1d3051103de68a80f7869603de30d80f7847603de1d480f7898203de30282ca81d73084688409782ea025e1c68097873e025e25080978c0a025e07b844a80e70c84039c0af01d5005600a82b080bb06542d440159a22005668780159a1600560d9801588f6005629f80159842005668f80158b5e00562d480159a4a005610980158512005615a80159a2200566108015832a005600a805d90c609fa018cd25006301cc1b540158666005669280159a22005623d8015984200560d9801583a6005615b8015832a00561a4801589e600564c68015868a0056689801583d2005643180158482005632680158492005626280159a1200562db801585fe005627c8015864a005602e80158c0a005604b801586d600561628015802a00c2072c89d0a9d033606680e582920396072820281df332c692406780ce03be0d98d0a816b13cc21b406799fa019e03380b58b1202d667e80b580ce02d668780b58b020ad2033c0670bd901de19680778cf20c12033c0b500cf342c033c0fb00cf01dc033ccfd00cf3444033c00b00cf057c033c32d00cf0c84033cd5300cf173c033cd1500cf059c033c10500cf0f74033cd0900cf053c033c93700cf24e4033c92f00cf344c033c11b00cf03bc033c50100cf01d4033c17f00cf04dc033c2af00cf0a8c033c27100cd046e198811b9a3a046e540811b8726046e0c0811b8236060e0bb8183830606265c4820682371df408d4181967606060c083088307060c0c4ca0f052d060e65c81838b56060e63e819a820b059c082c077020b02d4082c15f020b0c84082cd15020b3444082c0fb020b0cb4082c5cf020b354c082c327020b002c082c827020b33f4082cd0f020b2474082c2b7020b074c082c2c3020b13cc082cba3020b04140c1cd090307218c0c1c4530307062414141059a16041668981059a3e04160768105864a04160828183821e060e07f818389f2060e2578183872e06d20b3c07702cf002c0b3c47b1a15053e07d814f9a22053e0ec8484820b051c082c49900a503ee6108d1081f324c407cc85b074d039e0f483a6816b02d4073c1b31a1502d603b80b581ce))))) (q (q (q (ReplayFast.packedGroup 6 0x344c00cc349003300cc00cc06b003313cc00cc03100330064029c47300a70bfc029c64d00a709e4029c22300a71814029c45b00a706f4029c48500a72e6c029c4e903a100c64d9803189e600c61a48031801e00c667f8031828e00c60bd8031904e00c611a803186da00c61868190804b043c012c0ff004b126c012c4af051900666898019888600661958484800f342c003cd13000f0d24003cd11000f00cc003c06b000f003c003ccff000f019c003c071000f0a24003c201000f0ac4003c2b5000f0a9c003c2b9000f001c00cc25d003302bc00ccd53003302dc00cc09f0033342400cc50500330a1c00ccd1f0033140c00cc45b0033116400cc38f003304cc00cc0250033345400cc47b00330bfc00cc13b0033040c00cc36b00330064018c2df00630c5c018c333006332fc018c54501b100661c78019869200663268019974e006668e8019882200662fd8019803200c611880318b9600c606280da804b08d4012c827004b344c012c349004b13cc012c9b3004b02b4012c02500631934018c4f90063180402e402595ae009624082ec800f003c003c289000f3444003ccff000f0ad4003c235000f209c003c2b9000f0a9c003c2b1000f0804003c033000f01c4003cd0b000f344c003c06b000f001c012c38f004b151c012c553004b179c012c025006309e4018c45900631174018c8650063218c018c073006313a4018cd0900633454018c2d1006313cc018c9b30063043c018c0b1006300c4029cb0500a70ccc029ccb900a70cb41c34007801e001e144800799fe001e15a8007846a001e41380078402001e019800780e2001e68580079a26001e1a4800780d6001e02980079a2a001e1908007802a001e2b780078a0a001e02f80078276001e24d80079972001e0aa8007821e001e22180078666001e1ca80078122001e326800784aa001e30e800785be001e05c8007862e001e68e800784b6001a029c00f00a70a24029cd1100a733fc029c2b500a708d4029c82700a70ae4029c2a700a70ac4029c20100a700cc029c07100a7342c029cd1300a70d24029c06b00a713cc029c9b300a70154029c64d00a705ec029c2ff00a704ec029c4f900a709e4029c60100a7024c029c28100a7014c03ec30500fb01f405ac12b016b156c05ac25f016b036405ac3e3016b117405ac151016b347405acad1040501c613380718b3201c62cb853c80d73444035c0f109a1018623d8d0a80ab342c02ac48100ab347402ac46900ab11cc02ac9b300ab13cc02ac00f00ab33fc02acd1100ab0d9c02acd1300ab0d2402ac17b00ab110c02ac17100ab02d402ac13f00ab0b4402ac06100ab0d0c02ac48500ab087c02ac28100ab017c02ac05300ab219402ac32d00ab13b402ac5ab00ab071c2d0403398423442012c349004b0bfc012c13f004b11cc012c63b004b0054012c443004b3454012c9b302f500561908164801f3444007c015001f33e4007cc21001f003c012cd0b004b0784012cd1d004b1b34012c1b3004b002c012c4e7004b0094019c2b11a1d0096144802589de00965d3802587b2009617f802584f2009611181bc802f13cc12040159a1600560d98015801e005623d8015851200560f080159a3a005600a80178562005e6878017974e009200acd0b002b005400bcd0f056100560d98015801e005625480158d9a005623d80158a0e00562098015885600562cb8015865a0056688801590c6005614380159a120056153801584ba005607680158322005603580158066005618882fe801f003c00acd0f0561003e685800f8366003e688800f801e005636980159842005635f80159a4a005636c80159b52005601d8015844200562298015842a005642a801590ca005600a80179a12005e04080179a3a005e0768017815e005e63880178b56005e5d3801789de005e2d4801784a2005e2768017812e005e565801784ce005e0a980178a1e005e18c8017878a005e1a680179366005e68a80178ade005e3fb85c4802b308400ac855002b218c00ac865002b020400acd09002b31c40b4400f9a22003e00a800f871e003e00780179a1e005e2b080179842005e67c801798ca005e1ec80179a16005e0d980178016005e21d80179a3e005e2ba80178ac2005e2b280179a3a005e1c780179a22005e67c80179842005e63280179a16005e27380178366005e1ec80178a66005e083801787d2005e11c8d08801f0054007c38f001f3444007c00f002f217400bc913002f015400bc1c9002f308400bccf9002f0f6400bc1b9002f31b400bc43b002f041c00bcd1f002f034400b4055801e015648980559a22015600a8055871e01562af80558ac2015668e8055837a015668580558b1601560d983de801f003c02ac00b00ab06cc68540318ba600c61548240801f003c018c2b500a9003e00a800f8a8e003e2a9800f801e00c60398031849a00c619080319a2200c66858031836600c629f80319a3e00c6018807180e2033668980cd819a03ae2d480eb890a03ae19980eb859a03ae18b82a8819b151c066c553019b01cc066c55f019b3474066c561019b0e3c066c0cd01d73424075c70b01d7116414440cd864203362af80cd9a3a03362b080cd9a2203360f180cd8866033614480cd801210fa038c07300e306cc038c53f00e3347c038c0cd00e316a4038c45300e3) (ReplayFast.packedGroup 6 0x4ce5e68176802b005468540a5a08a029668a80a5848e029601480a5a026029620280a5841602960dd80a59f4e02961d980a5a01e02961f780a5843602960d180a59da2029668580a58776029610e80a587ea029668980a5a03a029629180a5814a04ce1e38133804e04ce1fc813381a604ce1728133834204ce102813381860632069c17d01a707fc06940ed81da347a035c06b1a2d04ae61c812b957e11fa02dc05b0959049e3ba8d1082370b6c19a411386520a7a083cd0b020f1afc083cd25020f3444083c221020f0a24083c6d9020f1b4c083c6cd020f08d4083c1d3020f001c083cc21020f3434083c2e9020f03bc083cd1f020f041c089c7ef02272c44089c11b022731ac089c3d90225046e610811b9866046e618811b998a046e0b9811b84a2046e5e4811b883a046e129815682273084089c1cd022714cc089c38f022701a4089c1271a11041e36681079a22041e11081078512041e0e08107800e041e68681078da6041e610810785d2041e68f81078db2041e35f81079a4a041e0e981079972041e6628107876e041e0e681078a66041e1ec8107871e041e034810787ca041e0938d0881eb0dfc07ac0f5020f149c8224105957e0416688810584f6041615f85be820312ec080c4950a1502be0578eea804b00946884031852200c668880319a2a00c60188101842e04063f1810182c213f203bcc2100ed03f605f80fd8176143207dcc1f01f72c4465c40f7962603de5ec8cb281df2bfc2d340ed81660e62075d17501d70b5407740e183f6038610580e19ee203867c480e19f46038617380e1848e038617280e18b92345206dc3f901b7086406dd04301b70f0c06dc247094d034686380d1a17e034686e8178819f343c067c057019f07f415d404b809613e2066d0db019b4364066c4cb217d03160a1818e81873454061d0450187091c1b840b988320ff205bc37f016f083c2de40b5853a1522058c0e1016304e40d640af89ca3ba2056c49f015b1254056cd25015b0d6c056c5b302e101ae48e806a813f001c04fcd0d013f2c4c04fcd1f013f1b4c04fc41900f902760df809d8356349a048c1df01231464048cd13012305ac687407d800e01f6686807d828601f62588524802f0d2400b4077800e01de686807799fa0b02039d0c9054901c667c82b680d733f411a40679a22019e43283ca80c30c6c030cd87061d017e12a8c6c80bb070c17f405587b2015623d805588ee0b82029c27905fd013e14884528077124411a4033849e0df2018c2910811003e1c882ce801725946364007800e002e1588d0e800f3444003c00700173084005c00f001733fc005c29500173474005c20100170aa4005c00b006300cc018cd0b00630a24018c4e7006300c401dcb9b00772e3c01dc03b009f347c027c04f00a7014c02ac4b300ab044c02acd0900ab0a3c0c24053800e014e6888053801e014e67f80539a16014e14480539842014e005805389ce014e1008053852a014e68e80538062014e6888053800e014e6108053801e014e67f8053852a014e68e80538402014e0c380538a0a1772027c273001500ee242803b9a2200ee214803b866600ee2ac803b9a2a00ee190803b859a00ee130831680673444019c00b00672174019cd0f0561002e007800b99fe002e688800b8402002e144800b800e002e610800b9a16002e0058033856200ce6878033852a00ce03580339a3a00ce01880339a2200ce0038033984200ce007803399fe00ce15880339a1e00ce14a80339a3a00ce685803380d600ce1448033856a00ce1598033807600ce1008033830e00ce10a803384be00ce6848033815e00ce1af803380ee16aa018c2f500630f8c018cad705fd00b60f4802d90c6030a003c6d3000f001c016cd0f0561009649980258ec60e9a003c00f000f33fc003c007004b0a24012c2b503a500562408134800f342c003c1b3000f0054003c007004b26b4012cd15004b0d24012cd11004b342c012c033004b01ac012c00f004b33fc012c321004b02bc012c505004b3424012c863004b0974012c019004b161c24240198666006200acd0b002b06cc00a401986ba32e200ac007002b26b400acd15002b26ec00ac349002b342c00ac033002b01ac00ac00f002b33fc00ac067002b01c400ac321002b0a2400ac2b1002b0ad400ac2a7002b0ae400ac235002b209c00ac56f002b017c00ac0150033144400cc1450033055400cc019004b0094016c38f005b157c016c459005b0f7c68e40259a4a00960358025804a00b64b08484804b1184012c45b004b3474012c279004b04f4012c0fd02b500660a5801982aa006619080199a4a0066688801983d200664318019850e00661228019847a00661858019886600660ba8019803200962da80258bf6009603f84788033342400ccd27003300b400cc05100330e7c00cc09d02e1001e003801984ee006668880199a160066003801980320096007802599fe00960678025922600962b08025871e00960de80258abe009668e802580c20f7a00cc00700330064012cd15004b342c012c00f004b33fc012c0cf004b244c012cd13004b3444012c033004b01ac012c031004b0bfc012c13b004b0094027c04f00a715bc029c3d11a1100c623d8d0a8033342c00cc00f003333fc00cc0070033033c00cc9130033344400cc85d0033)) (q (ReplayFast.packedGroup 6 0x12e103804b8d92012e67c804b8402012e685804b88f6012e283804b8092012e15a804b8512012e11a804b818a012e03f804b8552012e04f804b86f6012e21e804b8bc2012e153804b8562012e68e804b9a3e012e687804b83c2012e0258079833e01e616180799a2601e61928079814e01e61b58079848601e603c80fd8d1203f619980fd81fa063e19c818f9842063e685818f88f6063e364818f887a063e68f818f997e063e5f0818e80f319bc03cc6010bb5012e364804b8402012e685804b88f6012e283804b8bc2012e2ea804b8646012e15a804b8512012e11a804b818a012e154804b9a4a012e329804b809601e63448079848201e62ff80798c0201e630b807980f20d6a0c7c323031f342c0c7c47b031f067c0c7cd13031f0bfc0c7c325031f0dac0c7c243031f026c0c7c36f031f07a40e1415790ca098a0a4c14902af33e415441499a2a052615a81498512052616181499a4a052600b8149840e052667c804b9a16012e23d804b8d92012e15a804b8512012e11a804b83a6012e100804b8292012e062804b89e6012e16d804b8a0e012e689804b8096055e2f3815786b6055e30085708097344c025c08b0095005e00b8d0a815b3444056cd15015b0e8c056c18f02ad016e2e18508802f0a2400bc01700b733e40e0401799f2005e15880179a1e005e23d8017841e005e69280178cfe005e34380178ce6005e3648017856a005e144801783a6005e15480178416005e00b805b864a016e68a805b80b602b2107c2b5041f0a24107cce9041f067c107c201041f342c107cd13041f11ec107c4ab041f0c94107c20b041f0ac4687420b83be342200bc9ad002f005c105cd130417174c2b842078366081e67f82038512080e15a823481eb342c07ac33901eb014417f40d3851208d2034c0d301e9001e003806980d203d20ffc28f01e907f626b80f48053001c01440af815e03d2018c03101e9029600380a4820b041407a41ef856603d207bc0f701e903ee07d80f481c303d4070c00701c1031606280f481df03bc07a41eb858203d20f2c00705c905f6003817c83c7001c10541e185f203d20efc3d101e907762bf80f482c7058c07a415d82ba03d20edc00703dd076622480f483ab0f3c07a41d187ca03d20e7c28f01e9072e17580f4838f0acc07a41bf857e03d20dccaff01e906de58980f4836b1dec07a41b3904e03d20d5c7ef01e9066e41280f48333205c07a41958ec203d20c9c77501e906463f380f4831f1f8c07a412781ea049e0f28127824e34220c6c0f5031b307407b418181ea06062cb818083171b342b4416584aa05961c7816587b2059631d8c6682c3064c68e414181fa050624a81418b2e1a2208fc0f5023f342c08fc143023f11ec1f241178646045e0ab8d14822711ec08941158d9a10f2003c0071e0503d60038d0c81ab0e3c23640ab937602aa069c2b305110336432833c819303c409d40b79a2602de43f855480f309341a74007800e133a036c0f102ad00a6014806d880a01b6105806d804e01b60be806d80da01e67d38079876601e680a8079819201e67c580799f4601e61d08079a02201e61f78079843601e60d18079877601e610e807987ea01e617b807983d601e6806807987d601e61fc8079834201e6864807987f601e6039807981a601e605b8079819201e617b807983d601e60fb807980f203361cd901c80eb33ac2114069823e01a6172806985ee01a60f5806983ee03d2007c189001f2e1c007cb93001f003c034c93700d304cc034c16102ed003e685800f8312003e5d1800f9a1e003e5c9800f970e003e1c7800f9a3a003e066800f9a1a003e0cc800f80d2003e68f800f879e003e63d800f98ea003e0bb800f9a4a003e03a800f801e035668980d5987a035663580d5822a035624380d581aa1212007c0cd001f3434007c2c1001f11dc007cd0f001f045c007c457001f3424007c00f02830704144400f88ee003e16d800f87ca003e19c800f82fe003e0078140822f050c08bc3e5090501d606680759a1a01d623b8075831201d65d180759a1e01d62ae807594f601d66358075822e01d65a88075828601d61f2848280d33474034c07500d311dc034c06902cb06dc0b2c95f02cb34240b2c30102cb05941f040699a3a01a63ba80699a1601a60348d0883131134632418784f60c1a0c2cd11030b30840c2c1cd030b25942424183800e060e1e88d0c8303099c0c0c5990303134c659411d823a34420bfc291090504c649d813082f7342c0bdc47b02f710642954179852a05e6277817987b210f20bac4770b3d05ae02d817082cf03a40b3cd2502cf05bc0b3c0f306750596099816198f632fa0afcc250395056e0bb815b87c20cf2066c2b5019b001c68b40cba18a0332000c11f0003009c000c2dd00030044000ceeb0003032c0004157881234420aac3331971054e68b8153935a12da0a8c4ed02a3128c65941238926048a056c6c90159053e1ac8d0a8163333c058414b88f6136200bc9b3002d03e62058d16811b03e4688406180c23452038c0711a2d014e0a18052807700ec68b4087811a021a0a4c2a11a2d051e685814780b2051e084813680d311dc03440d788a6035e06b8482828b050c0a2c3d905fd04e602a82fe82473424091c38b024702cc091c49d0247048c0b84133978604ca09ac5211a15) (q (ReplayFast.packedGroup 6 0x1e039800780b2001e17f800781e2001e09a80079a22001e0068007a1f6001e68f8007807e001e01e80078082001e021800786ee001e02280079a4a001e1d280078052001e0058007a38e001e2a8800785a6001e0078007a3e6001e0ee80079842001e0db8007845e001e1dc80079f62001e09080078b56001e8f180078352001e1d08007a016001e1e480078306001e03f80078786001e06c80079a12001e0088007840a001e61d8007866a001e003802d8ace00b6637802d800a00b61de802d819600b60ce802d820a00b687a802da1e200b6868802d8362020a007cd25001f0ad4007cc21001f07fc007cd09001f046c034400b923a002e5d1800b80ee002e15a800b802e002e007800b801612da014c1370053009417f4027802e47ca012c221004b33dc012c4210129008667c8200803f166c00fcd11003f008400fc01f004b0804012ccef004b0b546924021a2ea008625f9172803f051c00fcd13003f04d400fc059003f045c00fc335003f065c00fcd09003f218c00fc025003f0b5400fc4311a49007600e801f82c6007e014801f8216007e0ae801f99f2007e014801f8216007e010801f8b36007e02c801f9a22007e006801f9a3e007e100801f85fe007e19a801f8132007e0f082aa803b008c00eced1003b006c00ec1fb003b078c00ec1bb003b07d400ed013003b087400ec3f5003b3e9c00ec59b003b344400ec00d003b43ec00ecd1f003b00fc00ec03d003b010400ec043003b0ddc00ec045003b009c00ec17d003b3e2400ecfa3003b07cc00ed00f003b0fbc00ec21b003b068c00ed0c7003b0fec00ec01d003f3ec400fc289003f217400fc029003f042400fc01f005b344c016d01b005b3d9c016c3c7005b0794016c3f9005b0bdc016c1a1005b07c4016c073005b430c016d00b005b0f0c016c205005b159c016c16d005b0d4c016c0cb005b0824016c37f005b0344016c1f7005b4344016c1db005b0044016c193005b1c2c016c12f005b0234016cc25009900a602c8029826e00a667c8200803b3b4400ec01b003b00f400ec041003b010c00ec59b003b011400ec029003b077c008401b9d6a006e0868eb6801b33e4006c00d0037343c158400d801a006e251806e801b342c006c477001b044c006c183001b3424006cd11001b3084006c169001b0ccc006c0b3001b0e2c006c05f001b342c006c059001b01bc006c151001b13ac006c49d001b0564006c1cd001b0954006c0ef001b3494006c01b001b0474006c0f1001b106c006c037001b0eac006c00d08e1006e684801b8166006e1c5801b80b2006e0f4801b805a006e01a801b8246006e0b7801b8036007600e845e81df3444077cc2101df0624077c31f01df03bc07ac4fd01eb06fc08e405f8272017e685805f88ee017e688805f80b2017e0ef805f80be03d668480f59a2603d661080f5871603d627582f280bf00fc02fc04300bf00f402fc04500bf342c02fc36b00bf344402fc11300bf016402fc47700bf077c02fc06f00bf342402fc49300bf13dc02fc4df00bf0e2c02fc0f500bf308402fc4eb00bf0eb402fc05f08bd04e668782b0824b0af4092c2ef024b0d44092c165026d044e1008113840e044a08bcd0b022f016408bc135022f14b409b41138da6044e685811380b205ea037ccf900df044c037c06f022f342c08bc175022f06cc101406f9a2201be089806f844201be369806f8d9a01be35f806f83be01be692806f9a1201be685806f984201be0e2806f88ee01be0b4806f831a01be638806f80de0202089ccf90401038e06c8cbe8143221c050c22701430bfc050c47b027101ae0a684fc80c712dc15a400b8522002e005817e809709540a5400f801e012e276804b802e012e15a804b8912012e251804b9a3e012e5d1804b9842012e0e6804b830a012e5e8804b89c6012e0c4804b997e012e4b2804b89fa012e241804b98f206fa007cd0b001f0ad4007c00f00972474025cba300970284025c06b0097054c025c1c700973494025c14300973444025cd1500971ad4025c0330097025c2c6400f9a22003e15a800f8096003e692800f8d6a003a025c29b0511003e687800f9842003e007804b84ce012e2d1804b9a3e012e0ea804b836e012e101804b802e012e271804b9a16012e0a1804b8366012e232804b8226012e0d7804b824a012e684804b80c6046a007c2b5001f00cc007cd15001f15e4007c00f0097327c025c191074500ce19180e2801f3084007c2b5001f003c019ccbf0067012c019c32300671a24019c019006700cc112400f802e003e610800f8666003e344800f8646003e08b800f9a2a003e0da800f832a003e63e800f801e05ca092c193024b0234092c12502b5003e0c3800e825f04bc688413987b204e623b8139884e3472097c86d025f064c229412d9a3a04b61c5812d80ca04b620a812d88ee0bf2090ccf9196503f668580fd838204e2056c38f02c101e615a80798d0e01e60e9807982a601e2055cd0b01570a24055c2010157015402ec12f00bb04b402ecd0b00bb344402ec0d700bb073c02ec4fd00bb03c402ec05d1a1101be685806f81ae01be0ef806f81e201ba053c155014f19cc0c5407f98b2048203cc34900f3110c03ccd1300f30d7403cc0ab02d500ce602803280973454025c0ad0af1005e0a480178646005e00b804b9a22) (ReplayFast.packedGroup 6 0xde68a803780c200de0148037984200de68580379a2200de6748037828600de0988037806e00e62e58039890600e60788039823e00e60d58039837e00e60c98039819200e617f80399a1e00e62d580399a1200e6088803980ca00e627e80398256347201bcd11006f308401bc483006f03c401bc1bf006f064c01bc2ff006f30cc01bcd09006f019406e40219a2e00866888021804200de67c8037984200de0168d0a806b11ec68540219a2e008667c80218562008668780219a2e00866888021804200d600f8035811e00d60448035800a00d6144803583a600d611a8035840200d615480359a1600d606280358a1200d6132803589da00d605e80359a3e00d601a8037839e00de05580378b5200de2d5803781ee00de684803782ee00de0128037884200de07c8037936600de66580379a3a00de689803780c200de0988037864a00de2418037822200de09581be806b30846884029984200b2012cd25004b0d6c012c119004b012c02d4021840e345a00fc289003f07bc00fc289003f345c00fcd11003f007c010c49500430084012c03b004b050c012cd0b004b0094014c1d3005326cc014cd1500530c8c014c029006b031401acc21005b015421a40299a2a00a66888029855200a60028029800e00a60608029897200a625e8029863600a61898029826200a603d8029848600a661080299a4e00a62418029855e00a60248029837e00a668780298a0e00a6619814a804b345c012ccef0043345c010c021004b33e41014021811e008604480219a4a00861ad80218512008668b8021803e00860a180218202008667c80219a2e008615480218baa11e200fcd17003f194400fc3f7003f349400fccef096d007668b801d9a160076069801d836600765d3801d9a3a007623b801d86e600760a1801d851200761c7801d9a2200760ef801d90ba0076684801d83860076096801d84220076275801d9a3e00761c8801d839600760c5801d8d9a007624a801d8a12007613b801d84de0076051801d8672007601c81708027345c009c1b304690036078813c800f33e4003cd11000f00fc003c043000f00f4003c045000f342c003c00d000f344c003c36b000f004c003c007003b343c00ec0cf003b015c00ec22b003b049c00ec0e7003b04c40924007807e001e0218007807a001e02280079a16001e00680079a26001e1b58007800e007668e801d974e007600f801d90c60076684801d80a2007600e8288803f001c00fcd1d003f2e9c00fc013003f00fc00fc043003f00f400fc045003f342c00fc00d003f344c00fc36b003f007c010c05700431674010c4590511007e610801f803e00861a88021827e0086078811c803f0af400fc1310909004e00680139a26004e01f80138086004e01e8013808a004e685801386d6004e00380138082004e009801f83f2007e687801f9a3a007e5d3801f85120076685801d8382007604b81368037045400dc6cd0037347c00dc1fd01c500660058d1e802307ec008c1e300233dc4008c0e100233e24008cfa90023036c008c1f305ad003e85f800f81a2003e86a800f834e003e878800f8772003e116800f8352003e106800f8106003e06183bc801b0034007c00f00233444008cc210023342c008c00700233474008c28900230ad4008c2b10023080c008c20700230804008c2a900230a6c008c1d30023343c008c09f00233494008c01900232e9c008c1df0023052c008c6bb002331bc008cd090023016c008c051002305bc0a2400f801a003e688800f802e003e610800f9876003e61a800f9a4a003e35c800f801e004608e801181ae004600580119a3e004620c801185620046687801189fa00462d5801180fa080a007c00d001f30f4007cc3b001f3444007c017001f3084007c007001f3474007c1bf001f06e4007c5ab001f003c008c4fd00231214008c96b00230ac4008c4610511003e68782b0801b001c006cd1d001b0034007cd0f056100365d3800d801a003e688800f9842003e5d3800f85e6003e277800f820a003e0dc800f8a66003e61d800f89fa003e2d5800f98f2003e65f800f978e003e68f800f82f20802006c185001b018c14440079a16001e23b80078042001e80180078562001e7bf8007801a001e15a8007a0f6001e003800fa08a003e2cd800f80b2003e688800f85fe003e0a3800f826e003e078800f9a26003e086800f804a003e0f3800f935a003e0728152801b166c006c059001b0034007ccf9040100367cc800d9f360036123800d9a2a003646d800d86ca0036688800d85fe00360a3800d81e20036689800d819a00364d6800d925e00360948176800f001c006d183001b06cc006cd050405001e2cd800780b2001e6888007801a001e68f80078042001e0a38007826e001e09a8007821a001e003800f816e003e689800f9376003e17f800f81e2003e677800f8762003e61a800f9a2a003e246800f910e003e005800f856a003e191800f833e003e0ec800f83be003e44e800f9a12003e027800f866a003e366814080173084005c1b70017036409040079da2001e00d800783f6001e0f180078376001e0fa8007a026001e00f8007803a001e0108007828e001e80d800787da001e10d80078346001e7d380078b36001e68980078736001e070800783e6001e8078007878e001e1fc80078342)))) (q (q (ReplayFast.packedGroup 6 0x13f400ac1cd002b053411340119a160046032801186720bfa006c001001b345c006c289001b3444006c1ef001b0034008cd13002333e4008cc210023342c008c06300230804008c2a9002300b4008c59700230ac4008c2a700230454008cd0f0023347c008c183002302ac008cd0900230054008c0170023004400dc2550037073400dc15f003714cc00dc38f00370dcc00dc25f0037347400dc5fb0037142400dc009003707b404240179a2e005e00080178562005e68780178306005e68480179a22005e610801799f2005e05580178512005e0f780179a16005e01680178402005e08a80179a3e005e0fe80178552005e00280178666005e3398017814e005e65f80178036005e28380179a3a005e5ec8017978e005e5c780178baa005e29980178102005e0b381d68023345c008c00d0023344c008c2b10023343c008c18300233424008cd1100233084008ccf9002302ac008c289002307bc008cd0b002300b4008c2a900230804008c00300232e9c008c37300232e3c008c25f00233474008c5070023006c008cc71002331ec008c1ed00231a1c008c2c90751000e68b80038002000e15880039a1e000e0c180039a12000e68880039842000e67c80038156000e144800383de000e6858003805a000e15480038402000e0e680038006004600d8011863e00460a680119a4a004602d8011844e00460b782fe80070004001cd17000733e4001cd1100073084001c18900070724001c2b10007343c001c1cd0007060c001cd0900070a24001c23500070664001c1ef0007342c001c02d00070aa4001c2010007018c001c0050007122c001ccc500073494001c241000705bc001c5d500070bfc001c011000702d4001c0650007089c001c003002f347400bc0df002f053400bc27b002f31f40d640158bb200565d18015865e00560ea8015839a005619984248023022c008c49f08dd003e677800f9366018a006c289001b0a6c006cd25001b01c4006cd15001b0034007c5970065003668b800d85120036038800d9a2a0036191800d9a220036685800d99f20036610800d805a0036154800d84020036112800d85360036002800d893e003603c800d801e003600680119a1200460ef80118562343a006cd17001b0a24006c001001b01c4006cd15001b090c006c07b001b3444006cd0b001b33e4006c02d001b0aa4006c201001b018c006c29b001b3494006c005001b0034008c48300232594008c1cd002314cc008c38f00233474008c0650023103c008c339002305bc008c23b0023031c008c1a50151003668b800d99f20036154800d84020036692800d851200360f7800d800e00360068011808e0046178805a801f3494007c289001f07bc007c34f001f0d6c02d40019a2e000667c8001803e000668b8001800a00061448001840200066858001804200066928001833e000668980018002003e0ef800f9a12003e69c814e8003345c000cd0b00030a24000cd1100030804000c2350003007c000c03500030bfc000c0530003088c000c001001f07fc007c863001f316422c40019a2e000668880018402000601a800183fa00066108001a0f6000668b80019a2200061448001804200066928001858600068228001833e000680e8001a006000668580019a26000601a8001846a00060298001803e0006100800185fe00061118001800a0006684800186ae000668e80018156000600b80018b5600062228001837a00067d880018a4600067bf80019da2000622c800190ca0006048800181c200061d08001a01600061e18001840a00062b38001a19e000668a8001848e00060fd800183c600060dd800183ea0006809800187da000610d80018346000627e80018ac600068638001a1ba00060088001834200068618001a1b2000687a8001810e000600a8001911600060e98001997200066648001a37e0006103800181d60006011800187e600061fa8001881a000609d800182060006023800189f200060458001937e00062038001833600060cc8001a30600060138001854e0006000800f83ca003e0078037a38e00de2f7803783d600de1ce8d1e8043345c010cd0b00430a24010cd110043074c010c2a900430804010c01f004300d4010c2070043005c010c0050043001c010c2b900430a9c010c1fd0043077c010cd090043008401bccb9006f16ac01bc155006f333401bc05b006f130401bc2f1006f05bc01bc037007300e401dcd130077186c01dc4f9007715c401dc2410077024c01dc5d50a0d00e615880399a1200e604d8039802e00e60aa80398b5600e605580399a2200e61548039840200e601a8039851200e64d680399a2a00e61218039805e00e6432803984c60052017cd11005f0a24017c485005f04c4017c961005f161c017c061005f116c017c461005f09b4017c02f1a3900566858015866a005600a803987e2089a01bcd0b006f0a2401bc38f006f174c01bc241006f186c01bcd13006f0cd401bc0d5006f055c11340219842344200fc2b11a1d001668b8005800a007e67c801f9a16007e0148d10800b001400fc0bf003f02ec00fcd17003f0a2400fc0c5003f33e411a4005803e001600280219a2e008614480219a2200860108037897600de25f8037818200de6928037807600de6748037833e00de16180379a1600de15480379a26) (ReplayFast.packedGroup 5 0x3e5c7800f80460062006c289001b0034007c19f0b050016002800f856a345a002c2b5000b0a24002c005001f003c008c6bf1a49003615a8004800f0ad4003c007001b343c006cd17001b0004006c3c1001b02ac006c01d001b1afc006c6d3001b3494006cc6d001b30c4006ccc5001b107465d4007855a001e68b8007820e00061588000800b0ac400040039746000e03a800398da000e0998003998a32ea000cd1700030034000c2910003343c000c0010007000c002ccf9000b02ac002c201000b0a24002cd0b000b006c002c1fd000b16ac002c25f000b31b4002cd11000b077c002c017000b3424002c2ff000b0054002c06b044d000e68b800399f2000e00680038cde000e68b80038512000e00280038002000e00d8003800e000e6878003838e000e0ef80039a12000e10080038022000e00680038522000e636800384aa000a008c38f00230dcc008cba700231424008c21100233474008c0a30021001e15880079a1e001e0ef80079a2e001e00f80078512001e00080078036001e00680078522001e6848007800e009667c802581560096688802599f20096270802580c6009668580258016009668f80258042008e5d380ac804333e4010c4e1004331b4010c18500432594010c4fd0043120c010c1ab0b55001e68480079a2e001e00f80079a16001e0a180078512001e00680078522001e00380219a2a0086018802180da00865c780a0800f345c003c289000f001c010ccf9096d001e14480078536001e69280078ca6001e19180079a2e001e4d680078692001e6848007803e001e68580078286001e1448007838e001e14d80079a4a001e00d8007801a001e1488007800a001e1588007800e008602d8021813600861218021898200860b78021869e00861898021805e00860b88021805600860f485c6803f345c00fccf90405001e68b8007854e001e15c80078512001e0e380078536001e69280078036001e003801f85e2007e23c801f80b6007e2da809c8037003400dc2910037345c00dccf9003700b468540159a1600560e182fe801b345c006ccf9001b342c006c00d002b00a4688400d9a2e0036006801599f20056100801583fa005600a801781e2005e68b80178002005e67c80178562005e68780178552005e10080178512005e0e380179a16005e68880178306005e08e801780ce005e61080179a12005e42a80178b56005e0aa801781e6005e07480178102009200ac00d002b345c00ac289002b000400ac2b1002b343c00accf9002b080400ac1fd002b342c00ac2ff002b344400ac183002b308400acd09002b16ac00ac0ab002b070c00ac25f002b)) (q (ReplayFast.packedGroup 4 0xe6888003800a000e0c980039a12000e0018007856a001e68b80079a16001e687800780aa001e00780aa800b000c002c2b5000b345c002cd11000b342c002c0d7000b0ac4002cd0f000b0154002c1ff000b003c68440038006001668782b080070014001cd130007000c003c2b11efd001615a800c80070ad4001c28900070034001c003000b471c002c2b5000b345c002cd11000b07fc002cd09000b31b4002c255000b0624002cd0b000b15dc002d07b000b0604002c005000f3454003c00700133ec4004c01300130704004c4b7001308d4004c25900130174004c32500130664004c0ff0013043c004c0b1001346fc004c0090017347c005c1b7001716a4005c00b00230554008ccc500230534008c11900233494008c227002305bc07e4009a30600266888009a00600268f180099a16002668a8009a3e6002605980098832002605c800989e200266928009880e002618f800981de0026662800999a2002616c800980160026004801181f600468ba8011834e004607680118632004605780a480070ad4001cd1700073444001c1ff00073424001cd0b000715dc001c1eb00071604001c91d00071224001cd1f0007050c001c1b300070084001c05d00070c94001cd130007000c008c0ff0023043c008c41900233494008c4f10ad9) (q (ReplayFast.packedGroup 1 0xe0018d1080030ad400040039842000e15a800380060016369800080070ad4001cd170007342c001cd1100070014001c003000f0804003c1d10059) (ReplayFast.packedGroup 0 0x2000e36680038442))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000000110000000100000000020002000000000112200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000000110000000100000000020002000000000112200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000000110000000100000000020002000000000112200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 49, 52, 56, 97, 113, 152, 184, 188, 249, 253] 0x2200000000000000110000000100000000020002000000000112200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ false
    have hv : Q7.OrbitH7.ext p d 24 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
