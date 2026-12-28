import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x19222424809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021f43a85d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc9d8c240)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746a89d)) (.fork (leaf 0x10c16f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x148689510))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe3dc024e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21b43282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1942a845)) (.fork (leaf 0x1171a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e23bc738af)) (.fork (leaf 0x11718d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd8daa248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb9d6c236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf05d9256)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61b435863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c629451883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd1d9c244)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x116a2b)) (.fork (leaf 0xf61cc29833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1298a2)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023c4768d1)) (.fork (leaf 0x16224446889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39452865)) (.fork (leaf 0x1021e43b869) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x6b056)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xf8dea25a)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f821) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3b47586b)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcdd94242)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe65c5388)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11d88a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x4e01c)) (.fork (leaf 0x1422744d81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf45e1258)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ec3584b) (leaf 0x132834))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19626c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb5d64234)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762744d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22e454889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e638c69873)) (.fork (leaf 0x1a626c49883) (leaf 0x145683504))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe0dba372)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc658523e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c868))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1151dd)) (.fork (leaf 0xf61dc3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c6b8c7)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14968b514))) (.fork (.fork (leaf 0x10aa13) (leaf 0x128820)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1942682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12589a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5)) (.fork (leaf 0x10f19b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf25dd256)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61bc3584b) (leaf 0x106605262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15a29416825)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x123816)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc31853) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722a452889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a22c448889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e42c839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc4581300)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x610a212422843084)) (.fork (leaf 0x13e26c4b88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xfadee25c)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10b13d) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227448821) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d638c6586b)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122814)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61dc39863) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de3ac738e3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe75c738c)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xea1cc32863)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de39c5786f)) (.fork (leaf 0x14224447889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdd5b324a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3a472865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5b036)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d8aa)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2b452825) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1181ed)) (.fork (leaf 0x15a2744688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb7d68236)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xee5d53a8)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10416f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15a2944682d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2744a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe2dbe24e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12f82e)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3d877) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437851) (leaf 0x115623444))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x10815f) (leaf 0xe45c124e)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e2444788b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd9dac248)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbbd702de)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf15db256)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61bc35863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xd259d338)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023846e8d1)) (.fork (leaf 0x1e61ec39833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe9dcc252)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4748d1)) (.fork (leaf 0x16228448889) (leaf 0x143856))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43a869) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10c151) (leaf 0xc357f2fc)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x79072)) (.fork (leaf 0x14227c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xced96242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61d439853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1da3ac728e3)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe6dc638a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc53827) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c678af)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca38c52865)) (.fork (leaf 0xee1cc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbfd782ee)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5602c)) (.fork (leaf 0x13a26c4681d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf55e3258)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2444688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x139842))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb6d66234)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b44682d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12789e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758723e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12620c09803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x102139) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x121892)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xee1d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de3ac678cb)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe5dc4250)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x10d1e3)) (.fork (leaf 0xf21dc39867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbdd742e6)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7)) (.fork (leaf 0x1422744d895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12c8a8)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd45a1246)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb4d62234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722c454889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13625449883) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce31c53867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11f80e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x640a813024043084)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1b43582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e821) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd0d9a244)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14d693524))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe7dc838e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x134838))) (.fork (.fork (leaf 0x109147) (leaf 0xf61cc35863)) (.fork (leaf 0x1101a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12681c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x6604c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf7de825a)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba15426845)) (.fork (leaf 0x10e1a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15a2744680d) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd7da8248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb8d6a236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12b826)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x108a0f) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3945a8a5)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe35bf24e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10317b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x120810)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfedf625e)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239c728a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437869) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ee39c5b8a7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe3dc037e)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xde19c27847)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd95ab248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xba56d236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149862))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf0dda256)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1422741081d)) (.fork (leaf 0x1c629c51883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd1d9c336)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61ec39853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe95cb252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110619268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdf5b724c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43b839) (leaf 0x13c848))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x73066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xf95eb25a)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635469893)) (.fork (leaf 0xf21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744c821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xce595242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc29833) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d239c728e3)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe6dc6250)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21bc3582f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdc5b1360)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbf57723a)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x4f01e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf4de2258)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb6565234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762744d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xed5d3254)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b634c6585b)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x13583a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12781e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc6d8623e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433829) (leaf 0x130830))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021fc3785f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x121812)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1181dd)) (.fork (leaf 0xee1d439853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1be36c678cb)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1288a0)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1da1b43284d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdb5af24a)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x85)) (.fork (leaf 0x11719b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12c828)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x123896)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb4561234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d22a452889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x340580a012223846010) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe05b924c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc4d82302)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2402803004003004)) (.fork (leaf 0x13e26c4781f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a432829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122894)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61dc39853) (leaf 0x1378be))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc738e3)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe7dc8250)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x107147) (leaf 0xee1cc33863)) (.fork (leaf 0x10d1a7) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de33c5786f)) (.fork (leaf 0x16224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdd5b3364)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d239452865)) (.fork (leaf 0xfe1dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5d03a)) (.fork (leaf 0x1ba2744681d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf75e725a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca12422843) (leaf 0x20230440841)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2744888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x124898)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb8569236)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10616f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1da2b45282d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x144858))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x102a03) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc8589310)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfe5f525e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e899) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcb58f240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x1021c434851) (leaf 0x13683c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de39c678c7)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a815) (leaf 0x14968b288))) (.fork (.fork (leaf 0x10915f) (leaf 0xe45c1380)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1b43282d) (leaf 0x133836))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12581a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbc5712e0)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c470881)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf1ddc256)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea35469855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xda19416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1922a444809) (leaf 0x140850))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd2d9e33a)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639c728e3)) (.fork (leaf 0xe618c29833) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xea5cd252)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a452889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a228448889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdfdb824c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a839) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc3d802fe)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2844f88f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 9 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21e434865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x10213d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcf597242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61d439833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc728e3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c7250)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c6786f)) (.fork (leaf 0x12223c46889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5a034)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf5de4258)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15a2444688b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xd65a5348)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11b806)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1762744d81b) (leaf 0x148860))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x10116f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe25bd24e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3585b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc758730c)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4781f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf23e2)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x420740c815)) (.fork (leaf 0x14227c48821) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c54869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcd593242)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61d439833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1b235c6a8d3)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe65c5250)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce12423843) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x10f1e3)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d80a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x87)) (.fork (leaf 0x1422744d88d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf3de0258)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235462895)) (.fork (leaf 0xf61ac2582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13623c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd4da2246)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb5563234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13625c49883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11f88e)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14e29451883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd159b244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb155b2b4)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x129822)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1de1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c440871)) (.fork (leaf 0x15229c52889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2023c4768e9)) (.fork (leaf 0x14224446889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12689c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da39462865)) (.fork (leaf 0x106a0b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x6a054)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf85e925a)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac2682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca13422843) (leaf 0xda19426845)) (.fork (leaf 0x1161a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23bc758af)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd85a9248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d439865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb956b236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12b8a6)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10a16f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf37c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x104a07) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea15429815) (leaf 0x120890)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfedf63ea)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x230c192453b8f92251c3f14539875214de26a84ac8a6b13644d889d88a572164295453190fa21ec4f8452f86c60d2c296c2f305ea0c5214bc297107614ae42e832a84fb09f418a408381061b62294c9d909aa024c0f744d789aa135c3814527821a043c1934525932e262425a4523933e2782290c803100e0c9228fc9d903f228bc0fa429793be20dc14b883a8a331464173c2eb05ce0c5228ec9d106da146e04080e28a3309fc22a451785e20bbc18a451585960b4419345139cd639ea1f3c3e7198114461f38cbe8a1b0f9c65e450b87ce32ea284c3e7197103e607c8bd68a0f03e45ea450581f22f4a280c0f917a113fe07c8bce871f0e3c5e444fd871e2f1a27cc38f178913a61c78bc289cf0e3c5e0439187222eaa272c3911751138e1c88ba689c30e445d244df87222e8a25ec42f1685123e2178b40890f10bc59f4485885e2cf2241c3e31641107620e8b1088f71074587441f883e2c0a222c41f16010eae579844507562b9223cc44515c111de4e5878e88e3273c32c446f939618ea233c9cb0a7d09664e68258812f273404b40899392022202cc9cd00b1015e4e6805688c7278c4cf845f8f4a23ba22ac35d0695114e3548a6b0d4d10c632486a688430cfc2be880f0ae50fa608289d287cf32d40008cb6804b274c0808025020d0f8646288c7064900a64ee829f00520a9a1c9c59b13c10e465cf835717410e3e5de8bbf02bb195432b89d902ba278a1c6cbad14522eba07ccbcb06d22f32077cb7301de2dd2005c00b170a2dcc5ba838d001610942178b8501f22ccc5a18b5500162e1c5b58b5e871b2d1c5108b4881f32dd45b98b29142e2caa005c45301f210bc5a28425166e1084593841d162e0e441c7839307c20f9c1c6800b1cf239dc553400b80162ad21c6c38d15850f9e1f38acc87c30f8456d439387262baa1c7c38f15f50e461f48b0881f310bc21283e3083a107c5ac8b5b168e2d245a18b33166a2ca45958b2316222c0c07c83ab07222b8c5728adf15a606dc56840f995e62bb457780f90861114e5b78b5e888b1114567833315a111161c88ad2886317a44e9442f96720d8459d442587c6108459243e3884a10bc1f183ab07222bd457b8aef15c62b9456f8ad3035e2b42217c41f1609109620e8b128843108420f83e9160d108620e8b14883f2bf40018afe883b2c2c19f8b0c87d30e3c1f18af8871f0e4c1c78ae887270f841c98ad887c30f9c1f08aca87cf0f9c1f48e771cea2a921f4c00b15650f9e1c68ac087c70e3c1d58ae6871f0e4c1c78ad687270f841c98ac887c30f841f18e751ce62a8a1f1c00b15610f861c68abe87570e3c1c88ad4871f0e4c1c78ac687270e4c1d58e731ce22a821d5c00b155d0e4e1c68abc87230e3c5628391072639bc7368a9c8727002c5554391871a2ae21c7c38f072239c47378a9e8723002c556438f95760e364e68ab68017272455440098012299400543878012298c005437380122984005436f8012297c005436b801229540054007801228ec0054005800a28040034369800a27fc0034361800a27f40034003800a27ec0034001800227e40014357800227dc001433f800227d40014333800227cc001432b939e272c4f64327939a27244f543259396273c4f44315939227344f343138016271c00443099386002a183c9bf00150c164da800a86072594005430192c6002a17dc96100150b964af800a85c7257400542c1914a002a15dc8a300150a6e3dd800685331edc00342978f66001a138c7b1000d09be3d7800684db1eac003426b8f0a000a134c7810005099e3bf800284cb1dec00142638ee6002a130c671000d097e336800684bb19a400342578cce001a12ac665000d093633180068477198400342398cbe001a11ac623000508ce31080028463187c001422f8b46001a116c5a1000d08ae2cf8006843315c400142178ade000a10ac569000d07de2b2800683cb158400341df8aba001a0e9c55b000d072e2ac8006837714c400141b98a5e000a0dbc52b000506be29480028333001c29380048327001c29280048317001c291800482e7001c290800482e3001c28f800482df001c28e800482db000c28d800082d7000c28c800082d3000c28b800082cf000c28a800082cb000c289800082c7000c288800082c31434004415f8a1600220a4c5090011051e2838008828313a4004413789ce002209ac4e5001104ce27180088263121c004412f890a0022090c4830011047e1c98008823b0e440044119871a002206fc26f00090376136800481b709ac00240d984d2001206ac267000903461328004815f098c00240ad84be0012055c235000102a61178008814f08ac00440a582e60012051c16f000902860b68004813f05a4002409d82ce001204cc165000901fe0b1800480f304d400040778266000203ac0af000901ce055800480e302a4002406d814e0012035c0a5000901a6051800480cf027c0024065813a0012031c077000101860398000808b01c4000403180da0012016c06b000900ae03480048053019c002402780c60012012c0610009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x271239ac97313c91c9e39a89da8db31b644eb460392f22792300c97513c9040e08189d2820304044e944af895e27922ffc5ff13a5155e2ab89e08bfb0cfc2b945fb8c06274a2fcc5f913a5143e30089d289c717ec4e944878e6e276a20fc5fd13a5102639689da847300242874231828a08e4118846e8807100c20489ee808301044ee40b989c602e45c98b9517162e245af89d1022a2dcc5bc8b63083e2d1c05f8b488173121c5b9872713a22d7c5b1841f168e02e45a447419af617846be473d8e5e276a144c289051e0c52060c0c301820c52359cc0b0d6630321d1c3a3062915b601880270ad9041e08389d28d57274405b811301c910c635584308e6300b419346918d222bc2243c48716f913162628e3e8e53131471e4727890e2dfa344c68916391a063408b2c8e33277401e803105411c1e13f8283129e246a37fc9d70b061bf64eb870f0db91bee69382d31a511bc662e871318bd1bb66bd885f1af91ba64ee829f01aa0a82373c6bd03aa0cac372c005064d1b8e64d83e319311b5e6358c6d18ba317c6288a3918911b5637f89d886930d2450d83528d9f279448b897485470a8c4ee40e193a2038c50c80e08d9b1d8c39646b18b7e1cb2356c15b07e51aa64ee82a7140a0a8a34bc52d09711a5612489de8d2724bc33645e5930626044f84565869e291c1a44537929e186448d453390b6215c4f8448f8a6e2792241c24507fa0f5a217c24909860f4a212c9d90b3215921f7c46502f610d21f1c76713b50df61bd837d13a60e462cc85f8871f194c34f43218642217c4ef438d87de278a07cc3330a6503be4eb86e114fa1b72076c9d90c961c3438040c5901e202c192400b871a1a4c07c838f083a2eec1c8848f0906002c1f18425085e2e6c5c48b9d168e2d7c0768b4717122c6406289d081db2c8459a80ef16922d1c5c58b8916522cac07685e513a503be5a18b3116822d5c5b580ef1701120e2418b5116be2d9a247cb5f091e2dac5c1800b17391a4e5ec8be2871b2fdc5fa8693071a2f9a349c41d176e13f428384e597b22f8220ec4e50d26121c5c1841d091e2db2349cb99090e2df45b98b75172e2e2c5128b88890f10745b38b5e883f0eac5a6441d8756120c5a943ab890e1a4c34a841d083e1a441d546958d122c7a349c681165d1a46576855515dd1a3e653800719511a36671800519c916964ee8cf1050633ca1c0c5a513a636ac1c08dac8b4b36ac2d28dac8b1338442258e12898b162471d84c51c7116262c489e48d17396c1c38e5c897b398c0048e64891f120c5ab84bd0d0210945994483891e1a2c34484828d171a0459846899632275c58d808713a11a1e4f08cd50f4e335a0f7c1ef13b11a1631b86d88d072764329875d0e091a065948095165519fe6908d351a6e349c6948d1b149a344a33cc32b0ce70d8419346718ff627c2337c7e30fda1524334832b0fe627c2334c7f10cd119b64918a8d123919ae36f89d6882337c42088df28cd31fdc19546678c5a198a332c15d012a1bec0f742df85be2772331c7c30f920d2a203cdf1080e37ca12bc9d7042a0cac12b825f0db51986351823b042a0caa32fc6d713ad19660eb89ee84771a7c11d86a28caf0b8416c83268cab1dac326869e8c77317462f872513ad11c634f86a302ba08ec23841f983f22762259c4b313c918e64f2899f117225ca319c8b111660c92316c36313b9189e11c82570d4118864ee82a700520f6c1e980dd0c41188e293803b01c9188605083268c3f1d144e8803f01c918763d288528c3705640f746198f821f1c1924617816e274a30ac3fd07fe0c9a1dac3b7076a0c52115c9d30bfa08ac2fc409993c6026405283f08c271454150460b906e277a14dc9e110a60a6c42445ed93b61cd42f6872e8c1337c44828df28c0f21a4436832a8897112c4ee45f7828615ba2f9c3ff02860f5a2f8c3ff02860f622f4c3f5145a0fba2f3c9d902a6080c0f8449b93b212ac24d81ee841331741048c5e8bc701fc1934569904a15a22c4ce391c7616244c589de8bc3219c431832a8bbf15d44b945dd909a27822edc8bd11760c922eccc111849175e44a88788bab1e8c2e9c85314e62132084c10913a5174641f89de8b470e642d145cf90a629d44284417882e27ba2e6c8f3150e23da2dbce2306de389214dc22f053516d66f88df3121a243c19545b393a6042e110810a8727042c4e9410593a628540824095812a0e4c4e945b19a9635822d7cdb706d636e22d3ce450b4d16b652884b48b531c1c4ec447d873e12ba12dc47d04b516162c28e4e8b4f161472645a5913e27822d1c4c3096d168647a89e28b3f1e644284581935a16022cec94f123d166e6f884011be5162671c84cb1c75161e3f68a6b0fd5161672483731c95160632986fe8aeb207c2ba457f8f3e0c922bdc219064915e64f0888f10a115d640e83248ae31e7c3f1456f87ae29041ec429b85360caa100cc5d0402317a2b6c15b08ba06f22b5c73513b50a5e14b89de8ad3208c1924095812a27642ce89e084f312c44f2409793b227842ce809684e709e41398314810f021c2c489de8acf0f4c1ed80a107fa0c9a13ec28504f915964ec89a30dfd158e0ad83ec8ac327942afc98912e915764ec814f03f1156e327869e8ab30d5c31586248aaf2144544884e8a9b076c4ec453f93122634188453d9182) (ReplayFast.packedGroup 6 0x372c2c28dd709fa37a425e8dfb0b4e1fec40d47eb810a039a338cdf50ce11f6e6e88de28a1b371c6d1850c8fb335fc6c847d59aaa35c23e8cd551ad51f266968d428f7b340c68b468f9a063472280c68f0a011a1e34786868f77318c63b47b998c631f23c8c68918991e1e61b8c4c8ee330dc62946798cf2309226fc4df18051cb65f58c028dcf137c5fe46c797d62ff22d2c5090fee3602284c5090fd635b2284c5090fb6355a284c4f90fb2351227cc4850faa34ba242c4850fa23462242c5a5090a13e42848cca8b4b169468244858d8e12143e48c8e8d8f1a443de8c788d231a2c3dd8c648d171a243dc8c4e8d131a243c38c388d1319e43488c268cf313fc3458c1289ff137c27f8bfe89bf139c26f8bec8c47007400d89d1016e188a017c00f001a0ccc0288273005d0e0e14e83828cbb0b843fa87ff05b219e2320c6b7039e1b9a31ec9db0ec616f43964625915a0d5c327862f0c49172e3b886408b6f1dc42e545418ee215022c4c8a1111113ee4de86c688f326f432e438993761e42114c9bb0c79061e114818680bf08a402f409b8712026a045c389011501761c4805c841b13ec10643ab87562de423c86891721139e1d584e70b6e2dea262c5890989204e40984c49047162441148699026208a432cdef1c0121866f68e0090a737bc6ff48519bda37fa427cdcd1bb921366e68dda9097366c2d748499af23632423cd771b1921166bc8d8a908735dc6c548419a96358a41fcd4d1ac120f66918d389077349469c48399a4634ea41bcd251a7520d62858d0e87cf320c1f34833990a0f9a418cc5b18dd20be62c8c6e905b316c638482b985a310a414cc2f1889002e0058c1e904f002c60e43ab904e0eac5a7482796962d9225ece530979141e72884bc89fb394c72b44e59ca2395a05cc0b9180d11ee05c8c04801702e40058c08883b11ec5f740b9904e139428384fd017210745dc482788f62fca412c47b17e112f672a84bc8b0b391c2c244c59c6e1312411ce3509891ca67198728903738c439445899c1e1622409ce0d0b111a0670586808ff7382434046719c0e19c2337ce050ce116be6d4866e8a23369c28843819b4a16bc1c08db08b5f16bc6de47f79ad21fae6a987db9a821f6669587d59a2a1f462d28d008a17334c285450599a21412280cccf0a011a3666685008d0f332427c45a58a1216943468cc70d0e3362346c68d19cd16962d28cf487cf325c1f344e9992a13a2270cc9309c11b8e64884e08d1f323424245098f9214243478c8b0dc63272347c68f19551f2663a87bd98c21eee62587b9986a1e1e6118691981e1a2e5fd84ff89be2fa2273cb8f08f1137e344868b09fe139c5d88b8d09bd1a2e5ec8bda8d132ddc2dbcb4b16c1111656f84448a272b7422244bd8a2612f43458e60897b12f473445138a2616dc3458e5e8b6f12f473345898b6e38842c48e188b6f16dc71546818d02387c2c48e168d0316dc71446718ce238742c48e148ce316dc713466f8cde0e046da466f8b5e3702288c511070236ca288c5af1b7d143628683811b5d14362d78dba8a17142c286868719c114363468cee8a17169467e45058a0a142c3438cde8a171a3467645058b4a33ea280c5010a0a1a1c66e45058d1a33aa280c5a519f113e627c85010d0e336a280c68d19d113e62d28cf687cf0f9c27c86e3194913e63478cb289d3144427486e3194513a63478cb089c3143427086e3194113863478cae890b142c24286e3193d12163478cac88f711ec28280b9176a13e223dcbd917bd11e623c850109d213845d9447997b22f72222c4850d021a2423d844508f21a42334cda106ca367a14ec89b13c10396385870f0e221c34337879b065615243f386690ce1038e4ee89d1007e0394071829d141e195a26cc4d509b218744f1413986ae06040aa81388aef00043df87a10f0d15ce19f85770ae51ede4ed87630d611a564c3898d13121a541ed47b586ae0e7409f813880f70cfc059809300f51c8635889da8bef0ffc2fb4237800208fc1cd82368dc3223c44d88990c2e0d42004c009138915364cf89e3134626942b189d8895b267c4f289af135a153425645398a72279236fc6b7039e2e2c5c4860d0dce049c4e844218b8210822d5c9d70dc229c436f417586d20ffc0a881bf028605d225ac58306c21c8443585aa8963279425a8a5309610416082810881630d8405847b3896a27923d8c4ad13c912de25b89e487db0fb44f147058e0a2762380c70113b11b7636e89d68db71b6c4eb47778dc2275a381c70313b1001e003877686230c444ef47af80021e1a3d6c36f12d11eae47889e28f5323e44f1479586e626e23c9c0050f791e3e47789e28a0723dc4f14387870e140a073c0e713a11cce39989da8e5f1cbc4ed478586c216aa3c1c83d13bd1e0642589e08eff214c4f0477d9072277a3bdc001046d1de641d89de872b0d5c09c430f861e277a18cc31913bd0dae1b58394862f0c5c4ef4775867e01ea075c0eb13a11dce07189d08ecf03944e840e981d2274214fc29f13b91d6e199802e8ea70a744ee43f587ea278a1f9c3f313c50fc61f889e280df000c037475186ae18920f9c1f313b107d60fa89d883e307c44ec42a7854e2772152c2a513b90a8615089dc8e9f0e1c4e0474d909e27823a5c84913c11d264bb89e48e8f25ec4f247378012))) (q (ReplayFast.packedGroup 6 0x1a1a346c9ed0d191a4652d84450d2231f2282c9ed0a0920d64f6883488f7296c23d441d94b6107226fc44514b6137a05cca5b0171121652d89ed088a12123c8ca5b088a1e42345ca5b088a1a2a284c44513da296c28444f9888a296c4f684f91a852a962228a5b0dcd2a8e2228a5b0d2231da550ca5b088a19e227fca5b088a13fa273ca5b088a139a1d5ca5b088a0eaa270ca5d13da144c33484e08d13296c222868918a520ae005882a9053002c41448698a2621a2262c5130989208e28988228d03144c34047fb8a261fea427ca5d109d213652e884c8a2319a428845af8cd236742d74a9f94ba372226dca5d1b95089626d845906fe089427a8238953b2744087803901d52a1e0ac83948d9b1b344ed49f393e62782540c6d7186230ea53ec929125a27c238fc7230e3e0caa53dc9e3065623943cd85a094ef1d8c39c40e781d2280c0734749930a1d22539c9d3016e041a537cd270cba34a2536c9dd006a23ca535c55312aa1f8a043c08713ad299e13d8281062929964f289a30e69298e2c885dc94c3144c6f58a2110ca208c3fd8a5f8b0a206c2d38a56904f1cfc4eb400b94b6209c0058bf9038d002e23d800a94bb370c1d98dc494b72eb45d781448a27253c70d444593ba144c02184448cd319a44ee4a579cb212f22ddc5bb0b2617f222dc45b086929563598be688db11b422e891e94a3268445c897c949f2e2c08a8b8884df09bc2814a49864a176c328855892c7014401941b7929e1f8a019c0330eb506be0db81af0bf117fe2ff81cb0bf116364f289a30c050a664ec858d12c509c614c82710ef9291e4a7855304d9290e22e843491e3275c38688f08c6b275c38686350cd529063d288fa9477278c49d83030f5127264a785530fc5190e19286431391097636c825d0db928c601b875a8f43037c19183268d431e84192424d849a1a82137c26f0f1d28ae3898a1a897312ec25c49fb8afa1b623a4c8a90e911dd626a84b8811f023c3ba49b9933a27ea117c74b13721dfc117832a945316643a54a258c2a0f5a511cdeb10ca262c510cdfb1bfa166c6ef8de48f131e243d74a1d9bca37da38acc5d0e2a317a50dc9d70db629ec36e43ab96be0eaa1e3c3c707e5285e2898041088928566838d1a8d83302c3608c0c838f302c0e38c0c8ba70c9c44d80390349163e4f0852b0ba6155c3ce858f065527261f089c88ba7174c4f04a1393e613543014a1193c60e3452183f2941f374c6f249cf871e194c4e74a0798161af46064a05986630ea500c9d90c8e1a9c12f85a892df25bc48d49ff93b2191c382825f0d4d27f608789d28e2f317438b8c5e8c0f35ec3038d7c93f7252c0044287851a0a1c18a40b1812202c24fcc7e7150a1fa24fbcc0b0d6e30324fac9e31bc2166c4288de91bf6262a4f9c99f09ba278a4dbc9b713c127b6661824b198925ee1fd897a93d71dfc117874a93d3149c3b349e793461664212824d0e0527563298949071e273e0e986a693871c2c4e1490793b21c3448349cd8afa0c92096c0870ee5049e5c58b89024e04b419349cb8ea20c924e4c3250c521d424e3c45713dd2716195852b0f3221524e1c71113e127066b98d868eeb01f43ba49bf9b0e365a4dec17302de077c33049bb80a623624dcc9e10f321dfc14c87ec936f257c295874c824304844f749b58f321fb24afc9e114ea16444af49b386be0d2a4d4c92b126227c24d2c949071d265e6eb8de91bf526363d289470fd90c861908326931721a43fd8585103613942d3850692f70fe44f749798e1e0caa4bbc15d07d925d6387878492c325844f14973869e29241a5496b987631424b4c965150a259e2a5894f0fd125962a5894f0fcd258e387870292c30fe422b83f292bb274c44c895c92bf2784295832b0f321dfa4aec9d30b32154c2fc45fb93b2191c386870484c3098412a8704883f17ec539841e92af10ec1f7445188a210d2265c9970996277a4a1c7fd0ff227c2477c8ef13b124d605d80bd062924ce039806d01d124561dc83cd096d244e4ee843f007e0a7a488c1f3145607d2486c0bb017a2282484c1db03b221fa483c64b0e0924164a58736920303e41f048f9858227c4171c2e305f6247a46fc73f0e71232626188de834b067c51381a4917f05f418a45cd8b9a278a136c7e30fce09b4330439b873a0e6c18a43b3919227941d988bf13c523de0ab839491eb253c48d48f3854228fc15248f18c6a1b6a477c58d0e1e23ae2d48a830e050e8645583a091d3132c261860291cb2404481832a91c3261c300473387c61cca46fc4cb0c010e8e13f80bd11050e863c5857684470e841d1421b8436088c4f748d9806602f40bc875a8b47168c4f248d78f6223060ed81d9062922de4ee8037111122d61f18408914b1d6439d87329147084c399415582aa0e52450c3b1075e0c5244fc19b1462067244dc1bf03860c9a444c9dd0492112414f4885898612e22f4c5e913c500f601e81c30341220e01a81830eb522062dc85fc90ff0a44149831490eb22d445b832490e71e7c3d7424b84962772438c9db0e7e1c9a435c9db0b8610223fbc9d101d628443b3450182b20fb2270c787105e31a43dd83e718f61384343883518aa140468487bd107a31ac3478d330f9216c463f8d471ab613a42828d0b1a3e34d46a48d5d108a35d44258d87109a365c428851110d2) (q (ReplayFast.packedGroup 6 0x302c3618c0c96b327843cc88590b9d08ee2a9876304752d5e69387ff1a512d566348c310f0d25764ae876b13a52d4e3e285510fc52a4e4f1878f15261eaa5a8c54b0ffe1f921f2cddf07ca37825a7c985156d2d361e981448d5f152c35786a2964f27842958b270b22155a050c0a107b52d2e2ca85f895b7084c36c4a0d93c6056c56d458b812228322b9c58b0ae526f639d87570e4d25a64de8968968b19443a84b4393c611ac2b14b4193ca208439a4a358996130c3a3484f9912084c64340b9909e02e43078c00817302e460c460f9816303451a8bf88c1b0ba44d945ff8c1a183c19543178b3217fa057c0ad015e0c5a06fc0df01b20c5a28dc9d1062a24d428d4b3f849e1dea59ec9dd087208fc14f4b3b8f4e094c3f1456393c613542b14b3982fe258a59bc9d106da00fc0704b358b7216f419241c5838a07044f74a8f93c21d2c54787808cfb27741ae8249005119ee33d867d0db12cce6ae8dfb1ae637a46c38b1915b92cc65f3872d182a305c0e38bf90d8d2cbe3bc836586ca277251cc27514712cb612e832a909b154c4264b2b9b0636143768d670fa11e9e3d389e09653278c32989490f1d208641089e0964f2784295832b0f3a1dfa51cc35d06a521363b5838e90631d7c204482d906220b462e8c5f18aa312451c8c468b5f16e42de83e089b716bc26d46e38b5e2132346c6e30d1911ee23d8c18909f02e460d44db89b6213a592c4db1bb1142e1c08d7f1b29141628289ed0a16344254fc5051a1926c62828d0a87030e0454f45119b32144226ec9e1136213744ec421384262742591c73f0e5d2c463198b10960705b4462861904961eba058c02101612b8e4e8810f15c603a2566c80516050a0e14189e28013253400449f389962b324f3c4d513e5258e05a89629373279c4ec49758872112c33648a5914a276a440c57d1101220e142888291ef278c26a86ac8067013c019440d8fea195c3ff8974880f37c46f9840708190eb61d688f691e7225c4dc480b91e627721d0c80b074111de12584768113021c044472d904a1cb23f5c7eb13a12c864e98091020d2c7e3e687cb06492c764c486029637268c301438b875a0c5202fc05f0715173e2e789e08e932794402899f0e912c666cb85108ac327944638560962f154c34f4b15876622e42574b1380a61d6a588c3250c9a2c2a1fcc44107f20f6a587c9e5100a26242c64b0d93c220144d1874c960b20145824b0b8c5e1d42584c6af0d492c1e0288108960b0f84581c989159d2926524832496030e941d383148bfb15f42fe4aff86f60d52524c16902ca292205fc0bf13a1282e4e9810714160422334c669109900ce05a817900652bf630489e295f7293416f89ee95f313fc55085d9038e2fe2191c32313c21bb44ef4a0d93a6041c506839295ef360c57aca9f1b260e02488c91113b10c8e6bd83231af92bce010801f024e27424c8c75f13a51d3e4c8874e937f35cc4df851085bf349c16f8d28949b34a469382dd13b91f666938a4d1a5114363ec850c95e30f8c1c94aef93b62bb63ae872695d7170c2e085da936b223c4da4ae993a622542fc4ae7917a246a53fc7a50a75265e08a89d08e031c0c53f87008997132c4eb445f93c60ffc0a98a108507251c22f40e781ce2742095c28313b904964bd81250256185206dc0db064d24fe4ec8c470de220666288c6689cf27445af84e68edf136c4cb42098af6226a004c76f00110806104820113dd02c629380b081a30fb406883f28e2f24fc4a685328b0316044ec4715902a206419245fd9032165c2fe4403806a0a7a06bc1110226100c29340d381a6035c37485268daf31b436b8c4718a1105e38a87170655103620689ee882337c46f98411082d2b9662e871f18bd28f64ee82a3147a0a8255ac53d15692b8e05980b506292b364c48acc95c31ba438c832695bf361c6fd8d971bd2144456ec4db1bad2b6e4f1845d07d92b664f1845d07e528662e185c10649040e0808a1902052b5e04a874a91ef060447b4ac993b6170c5644ad58a562782569c08701d12b46447874a959f268c4be4acd93be09244ef836d06312b2656489da95971d7c36a404b80960412043c08713a12b0e21f8ac290d721ac4ed4ac98e7e1cba563c98912f92b164d0897c958700fc0ce461393ba09dc3094ac193ba09243104abf8f461eba55ec98712f92aee4ee836d12252ace4ed873f0e791876447861c93fb2acc4ed45c58b8a27f43a24ab98b7e274a435c75d10d52ade4548ab5933e25f2555c8a9155527f62df89fd13a12ace3ae88708e8b27443a280390ecd2ac60a281a0955f1cfc3a2819e955b050c1ff83dc8af70fa4033810084d306ec134857a9557267c2ba897c9553344c6998cff0f7927ce4f289f313c2205c3014aa793421cd2228c77300d61d9a21bc43708a107566058c0d039e0754193453f849214fa52ec9dd049210e414f409f833a027c0cf4a578222044c4f74a2381be0c9a46fc76311bd11f64f284c308f9285e6f0885110d216146f48dfb0ff6206c2d38a5689cf0eac2738a4f16e527d617389b292eb0da419546e792ea0caa289c513144519e652d8bf913a2285c5af86e70bb2295433c498b8a2627d2425c5131315204e28988128cd319a4425450d94ba19a428646718a2619c2337c5130cdd0e063348380904b296c412468793da) (ReplayFast.packedGroup 6 0x106420d83268853274421484f892cb1ffc4b24c218fea26d260fc4bb178207140cfc20f033d2c2e3288b0a983b274421484f89107013c05a888292872cd4192890f8a9e03e23a8c21f07d11916019852c8a6b278c3d28b690a6a250a314c6290c8a1d420aac1d902a9192e4f1864b121e1eaa528c98914a100be01a802e9327264c4c789f098372cd43664881864a16562ca888096970d5c115c9d30456154c44c8b4a983322e44cf8ac698271ef43e44c118372176a607c7f517d90a6e14d87a8981327741b1829e980f040c4e94c0593ca26243004c038c322f6a23ec9e505d211f2342c9d7132a1a125ddcc5d1776317a2acc64f0ab12ffe3b2873697fb12541e9494384aa1ea23cbcd27128634a23c4c7970f1108761ed83d7099608725fdc7f50fc9298e4f0885d14c5266e4cd89f082972a0c0a54bf197f22fc21acc37706b20d32373cb5912be14ac3734b638c9a2d8a594c7a516512fc65528bf097ef154458848738f1621ca5fac68114bd2fce5dd8326969f20145a74bf18bb2295457c46bd913a1cda0a5c1730326173209dc14b02751ade35b86bd0655291e44988788b9b278c47287a90b9a1e6c325832a84571864115465f98ba319a0fbc1cb03ee1a8a313c3610655133e48c8600849b189c32f825f049908ae2a988990456291a25cc4cf09712f764f18bdd06492fbe2a9865497db1fa453487ec9387270c4f04beb8fea0caa4e1c7a517d512de4f284bb099a12da3f9c70f0e1a270c3f9832a97d7278444c8be98b3226b4547481b9036169a3d9c9e50976133c3d94bc1897612fc4f74bbf899626541e94b478aaa0162273cb4709cd1dbe5df8bc10edd262e5e08b2513152be66108b4715f10e065df8c21168e0e021f3cbbf17820f9a50bcbc1142d144e5e0851294c32f045304679968e308433c484f9782262a425cbc110951f265df87c88d232d1c610869090832efc42045b1977e16c226fcb4709bd1e465a38c210f211a2e5a38c210d1514265df8c21168e213c2844aa5968e2a92551cb4718422a8a550cb4718422a8227fcb4709fd0eae5a383aa89c32f045df84e08bb330842ec468998422d1c344482b984220aa005cc21001630b46224585978216122d3cbc10b4d2f965df8d4697c730846154be1984230a25efcbbf1a912f762ed86510f1d2f6e44c854f0fc52d360778b4c97b3130c17483df87b60f7c25b4bd793c626b44538bd58f4a1ea2257c9e5096e28dc257429784ba0a5a15ac2b50209287e1a58a1f06a52f4e4f1864912062a2201bc037053d25e638689788927124c1e94bd1827e0e52594c9ad16512d3636e85ab09962d325b5c03716d508760a286d8822f087408b8b20979f22644e4496782960e5209ac2b70ffe259a090c3d702420f4c09a83d689f327741b18912890b30845df8b47090a1f245e184f894bf2f044118a5e979b154c4a786a28f731ee42744bcb82ba1a7a0cec03f03392f264f289870c01067609f844903392f1e28a880a8f8b164c3e2426d845609b20a6c14d027704ec1ca4bc593ba11243a94bc38fb2344a5e0c9e11782278c72089af1c852f0672084dd1c852efe69e8bbf1a7a27844048d3e977f277c1768d3e9053308461588288daf315c36b4bbd93ca22e43a348c98986279426588c91536180a5ddc713040e27620aac13f02a92a064ec8c4918aa2a025dcc9e509860ba42574bb782ca15445cb44b393ca12cc3d8402b80560c9a5dac36317352ece2b2834b12e60a740958586976303044e94baf95ba37a23e2c7bf0f8a0c925d6c5310ba1100e1b68402974f0db45d348bf82fe22fa5d5c7bb0d0d2ea612484c307b52e9e01d82a8974b31741018c5e9747081c6188c5f187620625d0c9d1010a0db40734b9f86a2292c1a74b9d86f602dc1a64b9b86f602dc1a84b99968e274c5ba8a4f09fd2e5e30c89f89693139c5a3cb47017e2d225cacc3d18a22d525c9c55311321fba5c8c80113c12e3e4d88d1e88fb130c1cf847d146e12da5c6c35f016e0d3a259ca5909652e1e32e8586951316845448502970b06040c1852c82fb05fc0be852c97072744087883e970300b441f4b7f828a1b625becd270cae34a2599cd350cfe349c6948b571a0e1fd45728b2d89d2319c63d4a5b9a4e103469449ed95ea374a37ec65311f51a362aa82b90fc5169637e8b2c888b04fc1e94071862201c418c415982b21ed21c0c84f0702296c4f684450b4a3652274c84f0d190f9e427882d18ae0f9c635883518fe20f427485b11362210c68f86691a6a21446a48b3310951a1e427868696f7213c2744833909e20ca5bcc84f07cd1216427848489f3213c27c44e1909e13825bbc4c307320f6a4f4c9d1013e27a25b8c9df1312182a2b7c315027e15ba5b7c2d3054115be1cd86150add249645c894712492db611184390869198e4ee82e906ba198a5b5c0c3009e1d6a5b4c9e10a6a0a0a136c89504d913062608386907f274401c87f687ef056c1fb476f9a0e348433f88371a9220fc6ae88431ae619a46c3885116321dbc425455f93ca20342af4b6793ca205c39a4b658aa61a7a5b1c8b316152d863768d66940b31ac36b86f114092d76459869296b7000c30a48d1889623441d983d29613152c5844a018a6a13543d5471f8e3e275a35ac9e1135a165c54746a78c921ad435349ff93b2280453a89fe8d87)))) (q (q (ReplayFast.packedGroup 6 0x22ec4ed88bd05ca01640e389d116be2cd45cc85d9114e00fc5758363178a274c6c780bf08920adc6898c4f13ae38bc1d98ddf13c21bb44ad8e0313b2311c37887ab09ce2cc45f08c3d0ee227741b180bf007e2f9c20e80b917c630fc6e78cff1052084c2288c830c461e6c6398d4f052e34a427047ab8f56176c0dc89f90ffe1fd44bc8b4d010e160c074810d08191eae4f1821702691bd629383e885cb27844ed8059045627444ee89e3114e112401f8c0904f60a041b18bc5189e0adc3d288b913ca30c44eb8e2f117a0ecc4ad8a9d02aa172c0458a67126a0cfc2ed8345123e274c110807b012601f455189e3135a1cbc204873b0e861d8437b86f50bba1eac172853295472a2432b81430aba02941eb4a9d99fe2f9c20e80b910522f8c61f84e716622f8461d8b5f13ba00fc1b18bc51a26112462789e30f4a373c0e38ddf0dda380c4ec8c47135a1bc4628857b13a62e6463b85d91406114464186230f36353c14b8d29131a223c6c78c7309c12a264fc898d0aaa0a740804a0384261cba3cdcbc513ba0b64224845101c6226c0a1819a8ccb024c080463f81160c4e14083128b9707640ed8a668b130a744c6457b97da1d7c3cd87ff0ce512d64f18a890f5226bc332448182f205dc18a447395461a1a0fcc1f503f205745b4446f84ea0d8c5da8a5317390c4e0bc8b6a852f310c6f8422b93ba274401f83631965061e3e1891a830b31cc613413593b226b43ae8a0281170bd40454103934e2ffa045c52d1602055202cc9e313a201644f288b9196102265f5853480bb2ca44f1405993ba274401f89db13c627844ad8449045612d41b18c09188a1d4c095812f0f4a11cc09a847f0902022c02e8187117a22ec4ee89d7030a1e9401f8aeb181204ac48f8b3513a6229c1b1875305020ecc05f808907c61d943ab872b00b2275c4ee833f0afa299c09f842f177e1b6414b825d08de0c1c31f85cb0b1224e44438313126d01662ed8bb703720b8c17082d90ff21f8c02c81028113277401f875313ae229c1d98727194e084c086808901c112d64ee803f06c632ca115c9e313b6277422489d1007e27844ad822b13ba11244e8803f06c63112115c22b189e02dc1b18c0911ea1d4c140812f08e611fc240808b030e277401f8c4f18b20ecc3a9872f042603842288088830b27644d6875d0ca62a7436a4103853a04142bd8103022a149c2068095028621742c184b5085e2efc3bc830713e10226641808900260cfc0c285db176e0b644f44c298eba10225cacc670f71045e08b89d28d2330a45ca422b93a608ac3b186908f1b35946b745358a5623943c6832a8457274c3b1822a853714d414d4b6586d214aa22ac2e908a91a463278b6489d31a442744cb78986145c2574cb591ca1ea2601c88f13190d163d28c02854f0d141534cb393ba256c48d844902560a7a658c9dd0e0e11246304caf8bb21dc2656c78706c217625a9c88f16a531966188aa294730ba451c4a9d8b2e31923c9c61915391e363ce878d0f252a763d28bce944b27644d685990ed6280e32986d48313021c073810d025a2a740c481911449068e1de83c30343068c50181a099572cc45f04ca98e4e29e43974be59a662f92653c61f0e4d32961f187269947226c0d04ca193ca0f84602484f95ba213a64ac97b1929327e1d98399180932760898c98993705143354c9987322f042b34c799a0e31e2614c5b518cd0aa61b182a891db154c61488ed14d5285e4218d73142d0b5e16b82db064d31be3b58c6e992f04bc3a94c959782182a5d1c5d9000a2e8c0ea441b8bb2106c6064c4b97162e24625812699271f343e58b108c170f6c51383d4870f132c261860a86cf111c25f836704220e1a090c111022604842934831966a20c2632c32503721a7a339c8ef120e0caa2dac6f11891106e5f38c64883337c46f985b5083610643394c0f800a17fa3cdc79b181d324662e8c5f17e7080c5f9415582ee0552647c221020132365ba8af894f706640b9819314f52aa66248c6716aa2aa4572420798ba317c572820704061b92504cde914c221946e98dcf0c122822645c0610ee50af649182bd18b11ac63e18c5883831d7c358419f8382067a644cb251bd1321e09f8314990b2c045dc47bb8d0e0d8461787ba9907277401f844917060db42178ba9178a11440a180dd064d31fe1b0868a94b30f5c52c83d098fb27dc5374c7b9a4e34a45ab8bea9553281c2ec4121828604823eccbe50fb22aa263ccd1b189931de63a80b7132131d605f840898e302fc2044c6f8c9a2d92636c07f142104a6094812498cb176457c86df1815285e6c3866916322b7450b4c6398fe2dea630c9dd007e302262dc6331245305660a8be0988b311414f4c59923e2a5448d4c538c8230322ddc57d0b75313e0958c08989b34c45f24c4b86d217fa622c2ab0ea50af6095844b18110ade15b82bd0d51310e6118df2909734d44218bdf0cd235744288d73109530d66398c349873176461e4c3791a2247a61acc270edd30ce3b18b16985f17643c347298cde169e39485a68f931ef452d87c8985b29f44914c2b9a12346a614c6190c9e1a7a5e5cbcb03e51ade6988be51ab10d866058c0d03aa0d8435b484b95be212a613cc7b09d130962ec8c3d18a128266fd832f8ff6297a152c2a513b90a9e197829e854b0a9c50482a49847) (q (ReplayFast.packedGroup 6 0x6945588ada84c330dc48d415f8852057c4f1895913b2276c3ae89e11006201c4d6822d117a0e3a116c9d913c6194c4e786d50e0a08b413045ed80ee234210ccc9318b1057e4ec842912b624e40af84f713b61d7420482190d56274c2f689dc8d5722b4637826b0a6d17b64eb875d09ee31c44e883630bda00fc393821308120864276814712b61aac08882bd08860e6464a415f8852278440089d912b6276c4d5880513ba24e417b8bbf17b20e6422483df097e274401f889506c60d6c2b2844302be048464a8c17841e1d9a5ecc9d91006201c4eb8b110f8e31623f9c7f10fe52efe27c89d08f8b1d744e985bf0aa619543e2826c950b1d741098726855309d401f82ab055126de1b18a1e9357200c642435b86b60ddc1a749398852279440289e08a83150449c48ad8aa6195445647bb82de181a3b6cc270d4730ec49f44298d4610a44e846a393b2278458789d68cff1e7c5e745dd85ce1eea196c54b0d4614ca01bc39913ba275c2248bbf14d604fc19e832d006e14b2281c39917b109be44889ab0eda1cda130c50304de098419544fd8e861c9a20dc9d316e6106a25ec4fd097910a6214844913b910a64ed8bb7085201641cc8c3113ae17cc5f3841d17f230044ec895b13c21d7464b89dd18c200fc1b1827502561d4c4b4865d112a14ac4fc855313a62dd41d586c7151230ec49f85dd1842329c1958979022a305a2eec9d9176e10a402c839913ae31844ee827513c2325c2f9812b12b60d8c01f87530cba1eac3768e031b9e038c6b2867f0a5623d44d183e1136e165c2ee467f9c5e32cc6c789d913ae1bc46238be7083a02e46188c3f18aa31ac005882f19fe20d4639867e8e9b1d342eeca850bb932ce5ec8d4e9963149c1c94c9d83b2056264cc4cb131212ba64bc9d90eba17ea642c9d30aa6257432a8b3494d7132c4c483de921f220c29745b58f4a2264535405f8f7216d4274405780ae017c1c146bb8f4a2782351c6bb0d45225605f80b712b906be0d7890e8baf16fc2eb45119b061442136c9d30ec622541364aff816e2bfa641ca9f1a3d32066c285108c8f076c03d44c1842213022fdc9d90c8e1c342fd4c658c4a0c9253aca2513c116a653a85a898a7030457f4bb788522eda622c9790b5523c63b886908c6b18d44788213010e03821c7c38f06492f562a587ff13f114e60ed8538871f15443ae838e95d3027c1934aa98f162afa27cc9dd04fe13e2283c9e3133e2f52272c4e50a0d29ee4f1865316f5052e4f1814b14f52a4e3ce8a928f8b274c3e28ae88cbf2aa432f45fb8b5229d42fd4c43927e309a2ffcb8b0bfe2e2260fc9d30b3222640d7894298372a145314c178b0616443c24c0f91b214ba407c8b1101d2ffe08a861e888727742218c9697db0eac3634beb9a6a2a8a5f1cd650fa12f8617487bb86ba287a33fcd1319fe277463189b11a3e20dc2d888430cd2309c683867f1a362a8c6b98d8716322b742898dd315ea360c6b78d59189a2f946938d2916ae1ef43fa82d9082e1eea322c0b70c8a0d2a5efc03f06c61dca5dbc9d113ba00fc4ad8c590892313a5d1c9d30bfe25e42a484e2971b31345f28b570f7a2b945d542b585620ad2071c42701c52dae3128b6a96f7278c4d687a515252de652b80e69587083c5614b6b874228625b4cd751b0d2d563b18bcf0aa61e7c34f823510bd074660581d118192cc645685eb0ca92ca64ec8313062a29ce0ed8b28920b26ac48245ed8eba329a08fc10d0222043c64e40e393ae27744e8803f13b6256c02c89e106c62cc4071805913b627444eb89dd06c613b401f8147023e27444ee803f12b631642248c4e823f0e642248bc518c204bc19b811f13a20d8c01f80b701d2021c3b3820f0c3e112465385ed043a0f8c539897b00ca0b6c30a40e393a6165415e8399089217cc6308c4f068232a410980e30aa627e25a6c20f12f50af662c82bd0f8e18ca598c9dd06c600fc2248c44823f0434016811f02223262594c9d9044214a2554cc4913b22aa45d18b549617314c605432f964a37a42cd8dfb10ca0cba419c52d0ac918a645e86288a0b20cc2824b0396f2141241ac833106916165bc883489fb161427e44e58b0a1392420cbdf10812b2e5ef8d5e95472f7c6ae447b88f62f8a05cc0b917c52a766408b7a9513305c5f04991897e307a373c6e713c1242e64289e4919732dc4f248ad9062276a439c83113b5217e60d89da905330a44ed41c18382276a407c80310e5100e20189dc8f57058c5db479b82d62c0a058c01f01611e561cb817b0876290a3a8c3b3119516ee40785ba82ab0e9c0aa436789da0d9a38ec8ad161500be05a802e80af155402b42598f4e0962353c039021e070c024806e8d0f319434346518aa21d744d244e785d22e32209c9d314ae1d444f7436b90be0daa090c1110226295c0908bc10826182a270c9d90b2e1d742c0404b93a6043c02543498eae1a9a172c5330e3a242c3ca422b8ca208aa155c2ab05620d22093cb8b1712303c09342b785d20d7c4b94297816e2644243422b93b21664565405993b6278c4f0895b13ba016411588bd117611243d289d1007e0adc62782e5017e2cd414b89dd13a60c4c224803f18120d8c45c89e5076605542e5808b0442299c19f807b0126176c54481b90f361f8c067829d14e50a5e5f3822b13ba278c45c89e51862) (ReplayFast.packedGroup 6 0x2bc61af8afe937327643af89b895b703cc07349cd8c5e273202fc68b00bd11ce624847295b3274c0498c8e9563091c44d4aa993a62dd45278aa48beb02542fa8100954f2a9c4f24a5d93ba0d7452e402b834a027c0154a9b93ca205c31c40a393ca267c5b3407f80fe028c0f84a838892277208dc9d30c2a25ec024821f02360fa2531c80513c11efe3df8a18865f378419789e28e9f21f43a743e5917e10fc21a40538516014a13cc4d504f1014e53189e513ae014c1d98c05100a2782029ca6313ca275c02983e50715014e4eb873f00a61cba53cc61504a20fd2029c9d1017e275c02989dd08721aa4165841713a6278c53189d70e7e0dec53c8a1d0306149c26e844294d727944c28a6a94f3298c1f289e494d721d43004a479002291a050c0a107a5298e1cf846509ee05ec21a843913b928764e98055194a0fa205ac0b50eb527b64e8837b180d26ae0ad89d88e731d7c39c49918b62210a4b8c3630a5a2bfa11cc227047125664d386bc91e305ec44d81bc91d72ce418a48ab926a0d2a318c57d0d09143e4558aa889c72fa44f044d193c226b453144138c6231121d1cd8313da22b2029c28b00a50e2e4f281c99312057a0c0c50f14f2138a06acb1b13c902ae4f1815b15b1014e4e8818113ca27844028053133e060c4eb405393ba23c40e489e300a6274c110805506f6301c04980ab08ca03541d140ab81560e2a0e4c41713ad060e58e89e481ab278c0ad89d30442015423284ef09ea02dc1bd810501aa23ac089844309a2060c20981c9037923c64eb818113c22c3c4ec418185160602475c23f13b91b56495892683030e7c27b81808bfb17042fe418193a211944ee8a3f086a2e1423289dd147e10d411f89d703021cfc36a812113a522b64f18de10b362872440c521110120e639f8726906b27641108664905f071c60a476f8eaa1c9a0a8c15115b11bd60a881bc8dab0d8c629466593b213540ad81ee87ef13541fb458b8e7e1cba2bdcc3b1032309a1f7c43f07dd140e39686b3182911fe1b7853287231d7c1c840d593a61bd405680d5059111d64e9810d0b15110e4f1815107fe28420c1c9d30306060418a80c10cc90e8e11f8b6d03020c52029c0530745105e39f812087cb20144f04189986230ec47889d682bf180c54d8600828f274c0868b2082431cbc53c87268137344c41e88391a4e34a45ab8d1f0fea26c420b805998ce2a7201bc03713a227742248058812f05d41934037806e277413a844918c2274201bc03712b6109c62c89d113ba11246e78cff12b6276c2bd8503006e109c4568e2f1c06344c0af81c7188e27645f3841d0172002c01f89d718621bc461f882f18aa31ac41a89e11aca1bb44008d8f18c20d8c48d8c7316920cdc22183b318c61cb44d88c151a3e30ec41b8c51127e2ccc61388411a0e210c68d8669012e17cc1f28c4d192e29ba04bc95b12360ecc4ec89e118ee13b40a389e308ea2b9c4e1847f0312026c0908a0b01ce019402280968b430ecc48d43e58b36373c5658d731b0e2c6456e8a6110a6374c4348af5097a360c40d8d6f0ff635646fd8d4f1bd20f945bb45898f522a0c2d0457b8a06279440289e08a0700dc4ec86d513ad00de2818036845727644d6822a8a0711244ee44bf8e3a0c921efc9e3114e052a01bc03713a10aa62c489e08313201c40181890a4100de4ad8bbf006e016462c418993a61d7c60f40598256318201bc959006e0bdc4ee8059055220044f0405993ba00fc0af805912b2275c01b82f7177e256c4ed8c4f115a140c22b8469073212dc1ef8a6b023e12fc4f08801016e0d8c1ad861f0311140e4ee803f189e01644ad89d912b2275c01b82f713c627844e18801135a1e9463080b706c615943a9829d0d1a263453f8a8f03be1fd404a8591081a0cac0868af1120d124e01f83630ecd0a9e47589d880b3057c4ac89d71b9e00dc5df8e0312b6071c62389d917ce107405c800b13a62dcc1d5872d182a310462a882d140a0a9c2cd8c31187624fc54e850513ba33fc01f89b1189e124c02c89d28927363c4568e2f0a06353c4f08d6513861bb46f0876f18e6309a153c9d913a6270c4f1405993b627643af85bf081100de4e889dd00b225645db839902be28b46308281006e14b40bb813f09260e5201bc9db12b201645db815f08d200dc4ee857b08ae047c4b889d713120a9a4b8c0b713ae0d8c30f803f06ce0e6425b8a6b06b606241ef457b93ba00fc01b83630ea6318409589d9177e01644ac8bb713ae1bc46238be7083a02e46188c3f18aa31ac005882f19fe20d46c7859b02be11ac6e789e10dda380c4ad89db038e274c5b9859507561cb460a8c3b127e2a744d889711c5e140c6a7857b1bc2359461a4189992a07144c8820f03122dfc0cd457b93b226b43d2857a92e3274c3af8acd160a23144638c1e854f02dc1b389d7073200fc1b1861f01ce1d9c043820f043a1b644bd814517fa0d6a01bc9d118c2256c4ec815f13b6256402c89e1176e11ac22b846913ae27444ee803f0f860e6401b875f0b7e102201bc9d3023e00dc1b182a706721d4c30f80e71416308404380650b4a2d6c10e495993b2275c58789e0927327445af8b9891a31c7458f8c58915b25c448d48959a6a21023c8cbab0de2275a02ccc1d00b11aae4eb87910d551b560718b0f13c11aae3788baa8853))) (q (q (ReplayFast.packedGroup 6 0xcac4bc85910e112b9657289e28c0b112c302829e994b1f0c47a405f9862017a20fc41f13a51af64d38769128a1af25e9cca513c92b964a48bd293ff18645f44967928e061a372cba50dca2b9246bc949123509b62a9826c8f73132c26187468c6327741b6803f1111119621c8465086915663c98503917a1562274caf918621e1c5a485030312275c3dc84e917762b9400281d4827b04f44b3440b875227fa202c9d70e7e18c2197c9e11aca1bb46b78d871b062c6457a84db065d035e06b84050816295a391c4dd133e235c4f24641981a302c62e8c5f17761c8c3204c67986230ec4aa818918ce106c6288a4f18922fc44268b748ee72744109803f0ee533360a983f29997331c5d540a38146278a664cd1b0feb31343fa8d28998f2eec65c4b1d9bd2214c58e4cc58bee324c661c02111d533064e98899072128c63ae8408850b05fc1428a30997f13744cf84b2997b0e644bd83d8910b0ba44424cbb900a278265cc6f115ca27640018ba5064d21562c8885d10a91b064ed875f1071189e360862703a9138e1a6829d09c516262c489e2996f251c30c89208e631144398880a8d47275c61886a287af04fc1ce83d6994b22bc6524ba193a204345d04cb393c21e64547474d8e9a2782535c9e10a561e644008b6c90eb21d44f249ff887e29aa2c0c9d90b0216444d6865313fe273c19588e50f3a23ea535c27708b508b64ec89ad045920464f2881114d521d643a8ca5930e1d1a64ac35f11d5324e2fb80ca81ab132c26180d4991f13744744c6f84fe0f9262bc43f04fa2d325e8c357166915b60e18049021e00e42b6806e84470edc29641bf862a088c5e841a7837e050c0d34c4593ba10fc01f86e898532794261839904f1306e3be80870ee530664f184d50732117a5fac44b08722472283c9e3128e141a033c06712212fa645c8947123503e613a8a7e808727743f187ef01f20b4c0214be39172251c48d4b8d933e1cd23facc4d171a1fd46934bdf97c636125e4c3e308112c364f0859110ba268c4028c1b1619203e3e0880e848f0e64065c3270c2a091a063c0c701960c425d8c011001e15542a98bb114612bc61748af08ab7154c4aa855a9747088402a81bc96ef10ec2fb48eb93a2149c475832696af277413f867c94bb277413f8a5c916f277414288b696ab050c0df81a0969b05ec52149af88b225ea26ec4dd13c626bc4f04b2f965e092c14f4a3393be05bc0c5852b100a1df249bc1930316293c2ff89d288f711ec60580b9083a2f9c5198c0c910f27444ee8363110d171e225893688cf02fc2e3404193a201042334b3996aa276a30bc3ff0c2d2a865ab89de950b1d7c204405f80be275a4e5c165139525c613a89708a3f2a144ed44e98d1213a20fcc51f03f11a26550868895232a845bb461d988a275a14bc0bf052d0c864478320868b058c1a244c18c3a274a20bc41713b5124e24989d087230e444e943ef84ee0fba1b8c3710981254e5ef89d08a7314e44f244fd89fa276a081c95302052a1e61489da9377201460c47b18762076454345ad93ca16b43d8474793ca1d1c54886008e031c044ec470585e22fa22d4c9d90b521c122fac3e30be906060c089d2851b0a344dd41218242276a147c28f16711656403859482c305846bd45038a0632aa55cc4f704fe2f822efc16702da27944cf85de945f007400c81d49457008c00f81d49453021c4c48a2a937b00fc44f484f9b9e213a399c22115721cca03ec9d1021a01f40734957937a276a4a0c8af179100a621c8028907f2504299458b8b16276a3f5c58b13b51d064f089ad14511c361b48740847b08f449a415f82be2792291c5230efd0fd66fb8e2d17e90fc64f183f5145e0fc230bc9d107fa149c3f58211169907c63b288f280eb0e7c4ab406d80da01940f8406980ea01a40f84321853a226430b8b9e848f091c30541619afa0c8c1904129930e1d1a021c043054104963868ba28247049409481230c29029e0b080a702491fae41f87eb0c29037e08687ea815f037c05783f098a7277c1af808106210d164a38344947b10fc51e4c3784820f525eccbd913c52efe45c8bbe986b251c5758186923b247448f4c1f93c226b42c88a8e983b0d7c5cd4a97952e2792302c03f13b917e62fc81150c092ff64f28817152f035454b8a6497d302043234bd984a22d0a424cd75109219a44288869097a206c3fd8dfb1bd22b7458c878d1b1118c631889d6977f251c3e1891a976f30543598caa975b113c22c8a5697270e4c1f489e1012a0a744d188170e952e164aa8b9294f3278c53c83268fb70c9c12285668ce31f6c3384b7f93a200ec087876696ef1a246134b6d93c2223c2e7415193c60c9c30a815095af2b5c1c948279b0a2bd236cc087104e1b6230ec22108e9178e30e89e0806300c42f141fb82b608840fd45778aaa1f8a2b4c5c30b8214f419285690aed23ae04280e685130a244754ab78102039a310c0710c4108164c38ab683ff02c40ff820513dd2ade40b8ab696b71d5c3b2853296af14cc5d649cb8c9e272a13cc27913c92a661098b36923b2a6448e4b3393a20db42284a0598762a0462b8a0494f7278c4aa8a7a9643223c3e187a50fc5250e14e8893069d0c6e124831a8d2318644a1406b97be01ac2494689969220946008c15187a1a2434889d6963b37ec58dc7fb14bd) (ReplayFast.packedGroup 6 0x16ca3d6c99f13c119c633885a68f0b1cc40a1889e8cef084c0a2867713791dee27b838a8ed724642af45d593c2200c2ea4769849613e2121c243087e2ba23adcd510faa2f7a1d6c9d1126a2ada1cac3ad072a05745bd4741999e1f8a386c5830e1e21743c2470993ca0f842af46c793b21d7c47746bb8fb23132016c027005a0412351c4050c651a466268be517861ef233cc36315fd10964ec876b0c9a1092129c9e304a62d0a32ac9e5103e2a5a18fc16b02d2276c50c8a30863b23f43d641c5863e0c740e2461b84fe13dc21a45eb82560a2c2da45ad89ba267c2d645d997162e244cb4567849210e41cb80a10ace14545d34589817e10222bdc01b003a149c4eb83630e8915e60cc871e8ae3256c22e8c58894327944028182893b25443b4895888b72b7458e444f93b2135430d442b8d22186433f441b8cba2f121fbc36304ea2e721f6c8af0cd90f364ee803f087e0d8c13f86e887932fe435988188667281463142c987920f3460442518b12278a11bc0950af10826460848e83cf113c22c89ee83c32fc43c341618e1a05820eec9e10f4a2b420e0c8a9157906264f1825107fa0fc2008c83710762f0c68f400f80222dcc1d58be7195606244ed800f13a22d7c20d86c717f2274c3b1872718e2084c4ee803f12a60d8c2248061113e299c0a18730830b30c450240d993c626b45498708802300445ba83ab195603645f3801116ea0eac6558189038e176449c40d993a22dd40c48a4f0cf100464e880110f6e11bc4ee40338f4a2e12008c7b713a2275c5a48cab186230ec49f8189001e276c00889e313ba299c1b189e101b21e9444c84a105ee19143a08bf90065036635d884a80f32554426403393ae2f9c65586c70af619042ec4011802227646398c271862275c019849d17ce2d2465581890af630ec32081dd0bb21b1c5fc8939129e276c26a80d907da2742008c9d1002206140bf8078830b293c019801117ce2d7c5a48cab0312276c57c894f0eba2dd403c8179030906565a486c680f32d7c5a48cab13b606243ae8011149e2f9c57c8b750f6e02dc6398c27032a00cc03c849d041214b46548409042617bc35181c1025618b44ee823706a107062a9894f13922cec35d81e6832b06545ba83ab1956062400881b513a2293c33c419592b600cc0088be70856065400881b513b6256c5f38bf913ae2d2465586c70312176432081e10af50656104817917f2276c3b189d7169232ac36381890bb219042bd8185832a1f04199403380662d24655403383122744527803317ce1edc60d403393a211bc4ee4011969232ac0c4803300222dd44e88a4f0cf10046655818917ce00cc5fc86c70bb2253c24e8011195606245f3803317f21b1c2ec89d70c8207042bd40118022061414089dc830b061413d89dc8023276c00889d70c8215ec3ae81e1030a10240ca85eb0b7217bc0b689d112c614dc3e082c8866710240ca891b0bde099e13389c88593099c3f141e18eba00040cacb310811014627684f313dd004600781e100a213dc0088195016e27420cac9dd0a5e2742028c1e109ee275c320857b1816003c4ed818501820ccc4f082c908b601440ca875a8593154c4ee8be113be1954127c5950c3215c2007c00f002e0612019ccab006631cc3518c26846f03dc24941e185220a4c0c241bd862620ca06ec05506f6301a019ccab13ae08840ad81d903b613540c481c70bb2276c4a7849d17ce27445af8b9901ba274405b876313ae07640f0803303b2076c53389dc806700cc460852d02ea06f412785270c5a329c4ee41bd846e277206ec57b17760fb406c846b00aa0a1c1bd81bd07ee0b2406e889a81b3036418989dc81b3275c5dd87b703b2076c460852d13c2212c35d8799071a32e406c877b14ce2772425c9d1016e1d8c5e7812b0c5a27741a880f7194d0fb64eb8bbb174a1e9c1f688c104a6093c4f08cb90a4e226c19388990aa600e40248bfb00dd0fb618989dc877f0efc1e281a083cf13540f383ec8b470ba42d14667936220f468f85b11095129e1158714893b12741cc89e2893b12740c48cab169112766338ce9094e12744e880bd0ccd319e6338cab1691319e6398c2719d633a45f389d7169227445af8c67051a16d44f04c6797f21b1c2ec864118cd33ae4eb8b75075632ac0c489d319d22f9c6758399076601744f04ceb8af619042ec86c717f20c4c4ee457b989230c4639857a8cbf197c6134ce9874a08260c28b49195506166748184835306a41044ce991821a8a40ccc01182907764ec8c4903ba2062673ca6719cb0d8c4554c8d98e6318a40ccc5d1031306e5af8c8c927f076c49f8184831306246398c268ba317441b28c1a983b0a1c60e42478042008c00e84c3048d1cc63b386e90e61073e44f819b039e2f32671c2b30541035e4e980d714152f2e4888bca99c313a46834cdf933e20144be4b3d93ba0d8c59e4b1781560fc41c6815d162d00ae3b38451005500a601489dc962f256c58b4571913215c44404cdd8986279445c87b899b3253c3e1891e90cf35644338cd898d7223c3cf874a98ab253c35846bf98aa31aa35ccc0b181a1ae435f89f099b70ed41f746278d86189a66cca5b18991bf64a486fc8b1323942c44cd78b761c7458f4cd5828a227a669c04d038606f25c6cb8d13c93346225843f1245333e0ef87ec8e13)) (q (ReplayFast.packedGroup 6 0x14a40ae81530d4a195c12b8753049628ca0f9c66108e228cc32d838908ed07561098cd48263276c04e89e3050214b42e5813107321dd44eb84cb0e7e15ac4eb89db0e7e09fc04e89e309aa299c2e582810a5a0cfc13a812b07c60754043804514361bac131866503de07d40ae8725129e23d43b28b09123e0f844f0871f13521fc43d541d58c8e04844e941318b9602744f184d5050214b425940cf93ae203c192862f0b5502764ed809c807700ec0168752813b2784533827f067e04ac0ea8449007e0d8c067875304ea251c04e829d0aa229fa04ec09d05b21eaa04ec27f04ea0d14224803f06c6033c3a98a4106ce299c140852d147e251c2e5827b126a023c095802d064e0da40a18a590262029404e84151236299c13a834513a6024c0b381650f4a251c19f827b126a0a0429685cb02560ecc1e984ad13a613cc2448a5703e6282c1c744ad895a15945c881b283ab176c47a41b3911e08ba067ca411b9e33fc53382810a5a28fc13a827f128e172c13d8935067e380c0958363048a092414a8d27036622e445d88bd0bb61e6c19b8343123e31cc6c789e10f4a38bc6a78d130b0a20f42d8808f03aa0cfc376834513a62dd403d884b13ae30c405c85510a76225c4468d65108619a40678bf9071e26c46248a05187631446318b8f17d635cc6c38b1915ba29846e98af51b0635bc6ac8c4d1a36341c59688fd18ba317c31d8c2f0e362fb44d48be68f370cfc2ed89470a5a27843d28b53069e0a742a88a7e836704ac52540cf93a6024c01f8a0b15b2033c29381b30f35292e4a3891a948309fc4a3812b114e246a51fc9df0492130c629490392062394295858314450036006873c946b00ec4054a31982a071a504cb25141128be61781c69447277c4ca877c93eb27644608834889f076422749cb91da2a023f9c7f312f10f561ec8a3f07a927265d480a1144526fe6288058937b04ac31687c3143d06de3e181b684db274c2df826c80c7018c64543ab87563054544860f17d926c64258c0115120f245f38bec9057209461c86b317cd0cce4158332909f002c476882d0dca213a4cbc1b915720a7454789de92c7002c476882d1502213a26fc84b09bd256669b8aa292a334dc56548419a6e21024a0cd351595004654f8010927f2a7c690491993620042487c9b11a4124266348a9c91fb31a4613447b88f630fa47dc47b188102e605c8c3e91db02e4620400b8172002a3b8caf90ee11e1e57c8786904b2be461e472d96921cb2344cb4910490eae1d5872c8acf252447644639496118a1d6c2770acd017e344805e845b08b44f14209802a0eb20d6c20913c906a60d681a888cb09dc23248ef85022ec241cc83913b505b60b689ca8a0f22ec283467984ea19e2471c2911679205640a8c6a81bb03744e941298252279206fc0df13a120460cc8a6a82d705ac408483b928227923c8c79113c9193e0bb864e8a7b14f44ed4573900e15ca386c5910e190d160b283448a1f200c287457982e215e23dfc9e501160822136c26d13a51eb66398b49104a02e44e98b750f1e293c5db87ad0f7e2c0c631883b15f227f45f348db99fe1612461c27f09ee243a3dfc7ad0f7d02c660086c3182901a603480b0866720b419947bf96061efc631484f98c62c0a199c333160521361d988af09051efe6208a808b0b1efc2c2484b8756209241dcc41187a1b5a3dac8af0d25161663987b50b0920761d48b4c8f7f02e44128b488dcb276462386f10d7d1b0e5dd8a2f0d861b92354c2450d511ed6005882d186230fa3d6c00b188220b23cdc449034d1e4645c8aa68f1f274c5ba8a4f09bd1d2e1a6837d13c1148e4f087a50a451abe40289e08d17084c090455b8ec6156a327c1570f6911ce34584728c43344c68d86ba8a370d7c13d803f0a35167e6e788450cd226fc42745698b3e278229ec73f0e5d14661458b9c8027274c1bd8012801b00344e845078f822afa231c9090ee9100630a8c230a0d0a1e0aa82868513170450c8b1f157d06e61b1827f06990036200862113c20a2431084f713c200340dc829d1132274c27389df1376275a144c817103a201459a89df13a62ae44ee41b9880227843d287ad0e96085c30c89e10f4a1eb43a582170c4200344a38401117206e427b80bf056e277c56389d683731f8c0dc83250f3613e2006c62108020e7c4f0800d0f5a16fc2e085c3111e28643df856913a614f40008ab50876251c12589e10f4a132c47184450f1e0a24324822f8e8208ba200c7ad13c2230c28c862102da05a41cf89551396193c0a284631482100446d83d908722772218c9550d5e10c41954621928e22e44f0891b025618c44ef89bb13ad17ae4ee89df04920ba4310453f87d20a7456b4519899628d466f89de88e71e4423944a393ba0924201449f893e12a41a5400d801a277c4f089bb13ad004e4e9805515b1003600680130946278405f883b17c614644e985bf0bd627d228cc705001a004c040851713ae14644ec88b913c2205c562835f0a7e277228cc83b17c6003400984a3017e14644ee483b9172020400680130a2e128c4f087ad017e04ac306881713ba0db44be853f13ad128e4f089d71376124425189df18a609244ee4837827e05dc2228ab1034120ce09f81a08f1f251c47d878f08020f6a3ecc7d516550e3e4aa838e837f22fc0df47bd8092) (ReplayFast.packedGroup 6 0xa3404542bb82f60aea2eec9cb12c6318c33345d382aa2b6418a45518aa23192233c4671755161661c858480eb0a2c27b807486130c244cd45c993a603040098314802f277c1ae80a6802b005c00a8a670bb9171e6268950850f004c143441596ae105433e45b793ca18e445c8821143e16ae13f84148887110c53c445b88b63562152cc311409036e4ee835d049215ec18c867d01b60a922c2cc4918a2119c484423989a60dfc11c457b8492130c038454193be0db404084288a772cb436181e48a53132c0a283d48a372fac4a08d4f189a2f8468d82751a25041e68381068a2b153c4404507808214ba1d1cd6f074512b61cf89dd087212b227dc8030a0d12b613f826a814f277c12484c3063201c4053431798720c5a24fcc39195d11f64f189eb196911e6407888088ef05ec5f444718d5e2942083c93f020d119e6188c2e88cb24f4495891e88b7310c63c4457928e2b9a14fc9dd08921ba414f823f062a04fc651436f90a22fac1b743a7874e1112094c9e5115204a221ac27d08690c664ef824909860c62229ca03113d10a64ef824909860c4220ac12b128e246a201cb7513a633fc08385d919c1054e4f183ff0732054c26a838c83ab274c048810d072503be4eb899501de286c0ea86da803b007400d89d30a4e02dc3de43d3947a27721e4c76310e22f9c02d438f98262e945dd820a846f2b5411b438989ee11f2006c00d13b50dbe6b98adf16350c5e62881e4860f35cc4228d870cd22c6422d4301982621b452d42d989a613344f740a387660e5c05142d78dda359c6b742cb93b616fc36641f587c61d740fa4073928e2c82033c07300cd07b6683890e83d7130c257410183d607b408042bb873e1192151c945134e1cda135c9dd13be130c1ae85ea84c7342434741b38366278212fc7d90eb5095e3af831684671e1c6178af3161508c647089e484530c541738b3e842b09fc4db420d887e186a105cb7d13b9080e4ee827f0c6106d644a80cd108106c6486849e83572774193851502b9067e02d83c917cd05761b18a34828309241408402826f2fe44d8410b8c4e30ba083cbeb12b203365e18d1a8097274c1bd804a8167274c04980550a4e02cc08540c393ba0b2c35440a993ba0b2c12282a28107274c0618b0680f70f8447a405b8e5a3054544860f0329009614e86e114a60d32002c5cb14ce0a04296827b126a02744ed8041000a13cc2768337004a275c02d873f1951016e03d805b076602744f180050b96299c140852d04f624d44ed804109e613b419b802513ae020c27684f306c6048c30f8ca8810706d447b407b889200fc02d83b3013a278c26a800502b625844f0812b0b9609d453382810a5a09ec49a804109e613b419b8025067e067c0418449000a2d5453385cb04f624d4140852d011e0b5c224800516aa00fc2e58a67050214b413d8935011e027402084f309da0cdc012836300f61a2c2e9408392f62f042f488f704f21e9c4ad8bdb07c101ee122875280b7276c13f804100b602744f180050256172c53382810a5a09ec49a84f309da0cdc01289d706c6246c4ad88f70246187c654405b813a0e644f1402593ae278c4e98ad90e0a01ec04989df1416035c1cc80cd010e278c41a84d503f623dc22b81b10356295c09b814104f227cc5148130800b010419b827f13b602744f184d514ce172c13d8935050214b404782750256253c47a8c59123e0ecc225825713a601ec0498087000a009400285cb050214b4533812b04ea09fc02088f5129e247c12b89d300f6021c3828343067e132c248808302ce09ac13283870efa0aec1314025840609e2002ca670256172c13a827f050214b413d8935013a278c020833711ea253c48f8c5904ae274c049844b07661354047882908120f8c0fa8025020e301c29480a90aaa2d1c0ae815300b61a9429389e10fb6083400289f90976082c10a871e840725b411483e30eba1cac0fa80250dba080c3ed42298e4e15ec0ebc5f10fb5020e13a85cb04fe299c13d8935013a278c26a89db008213cc2768343025623d44a78c59050214b419b89d7123e095c4e9807b03ae15440b280870126112c1d984b10ea2132c46788cd08f208a411883e30eba1cac0fa81070dba020c10181450906149a118c9d70d3e11c441c86ef04621b6a0ebc08713a60ecc4a789d7067e0d8c1f08325096208d41198957099612ec04186db0e7e187c395846714ae1a7c22985c906de075c2a5825f09f61b12131c307110e119c2db888a84af253c59c89e083cb30c40f289d683e7275c37f8bff0e19079659688fd0de2312461741c588d2271a098c4490851029e0e2889a808302744f184d50b960a0429684b313ae04c401f89db013a278c53385cb04f624d4140852d011e0cfc13f827502560d8c0f989db0ec6275c4ed813114ce0cfc13f812b0082275c4ed868b0502146c4ef89890d5e299c13d893512a60114043803f06c61d9c04e89e30b9614b413f812b02421c84204834f0b5e246c336897d12b6112c33b86db0de619944f1839906ce029c47b4041979a253c47a8553123e31642d78901060229dc0f287430b8e150402041f393a61c1403d809313be021c4f086af131207cc4eb84d503f627d438986dd0db611240ea41f3929e23d462c8449118e23141f085510f5609c40f98b0d0eba19820f9c1f307c6))))) (q (q (q (ReplayFast.packedGroup 6 0x278200ac9d9000e01dc4e889d308de00bc33c86db05ea277c66d83a0800f277406c800713a2076403b809d014e0364003807713a200540ec8555097e24d4210809d13c22d3c4e8803f074a0b2425740a78c62277a00ac9dd00ee036400381d913a2155404e88d91182005401f88e2802b251c358400793ba274400389df01de0d7c174807713b200542a48a690ebe27843d289ad0b32183c0a58318802b27444ef82e9089a251c45389d306262ae427389bd002a24841bf892f007e277c1af82e9085228fc05388dd010e1204098414b8bc21e02077c9dd00ee276407788a70d4a259a077ca7b13c1001e4ee89d900ee270c4e889d906c600fc46d80ef1b1e01dc2388e2f132a1c7437889471a26229c0e38b5f0d12274c3c780b7182a31cc4f08d65186218d40c287a5135a203c37681f318760f7c63d8c43175620f46418d090c42225428d88431ae6361c58c84db000e0d8c6b289e1016e00fc6c78d130d4a380c67f8c131ab635bc6c18af5164a144c6ea8399089214343e88d4f09ce198c2618249053a2634556841a800f2f5c2e688ff0396074c2a28007064a165c35a8997111a1f5c44b839481df01dc4e889dd13b21c744a388a7063a03bc4ec82570a9e052a077c9d9063a251c3e18449007e0d8c4e980ef03be300c4f0431d928e1a94358418591da061464640778aa627744e8846713be0c744e980b709ce0dfc1af82e906b6287c4f180d913a202dc4ef835f05d20e642248a3f0c2e130c1248a6700ee0f72226c44d06e1119e4ee80d913c2138c28a88b308ce076418e89d10aaa172c2108ce50b96278c35289d106c619b44e8823f0c09138e06c8467063a27442aa89d3016e277425fc1d90b96303a233c9dd0aa60c744f186a51c0627441b1803f11b627844ec86671c5e1bc440786ed132a363c5af868913a61e3c05b863508de28c46b28c3103e6344c63988ed030a30ec63d883d191a310c641889510860f7c5d58d090c42146c6b98d871632136c4c58af51b0635bc6ad8cff1825108617a852d14ce23621efcc3113a2274c5278b75188e27645af878717ce10145fb431d93ba278c06c831d07660f7c18e88b31162286454343df93b2076c0ec8c570d3a1ac218ec9e30d3a1b0a017c179005d0a6e3a1892d0e9d0a5e4f089ad0b321d7c38e86bd13ba09d401f83630d8e0a9c385825103be074c2a1831d11021e8c2ea84e30a661d0c14b42518c1e277429a844916dd052e0a589790ebe1b1c15382510b261a82020c3630a5a010206cc55313a2277414d89d307be03644ec815504470d8c04e864481b327444ee80d90536274c1ef894704462784407855113c21e9435a87d718b10e5653e892084470c4c4f080b7042a230c0bd8223027e0e521efc9d113ba274c1ef89e30d4a276434e831318b2022c4de43df93c2036433389dd0536278c3528e0313a2274c63981c71c5e1bc45af86890f1e2dd451888ed08de344c52780d911b633fc14186d718c624645c784211a520f7c23384b51271119e4e889e10dda35942378d131b1e311c6218d07036a346c421851b189a35cc233832e896b27f45f343df93a60c4c4f189d106c60f7c35482f51141119e6ad8467182510863e787d318b10f7e4f183130116123a18ec93b12520c7212bc54304ae335c28789e08537152c14d43a193c217f44a388d0855314cc5b6429b81b2154c14d83a10536036415489dc8743274c4538947074227843d2855113b2088421085c10ae60254472883509690aa6453894713c220044d687a5111e1ac442a86a504a10a6e2a989d30aaa278c14d89d9106a088426a815b01221a744f187c30d6215c4332429b93c62774352855313a627441b1803f01b226544f088010d621f745b686350a550a0e41289fd17cd095e2dd84be840b1f8435840ef932a18d41ef89790656160c07741c1811e226a06cc9df03820ba406c81df0d8a27444ee836d007e15244e9820509ce26f4154423d84ae274a0e0c0d903be1b144ef89d10a92274c4f087c30536300a093ca2b024d03664f080d90d8a229c4ef89dd050627444ee803f0d8a277c4a3854f040616b44c3899f0382207c5558be306ae0af411e86628b5b27742d689d113be0ba4140867c8b5b27444ee89df06da00fc444428393a62ae45f0812b11e908164ee8a3904ea112467140d993c2274410289d313be036434f86c5114e0a0c4b3429b8db62772141c705114e277444183b50b5a1a64141420593c21a7c36286dd128e153c3e18ae70e2a229c44989df05d2081414d46ef93ba00fc1b682490c6229145e246dd93a20364362820513ba277c1b6839f02aa22dc46540d993c21a7c06c468f8d1e276234fc9dd0d8a229c4b3845d0d3d1b6e17486788d8b278c4ef89dd13a2130c12486310c9e0ba46298a668d871a940c346a9875e0ec402046a588ba1a7e1d4820c8d1f16fc542467d93be2ee4261890b0772314a33bc68114be11c471745fb812a1c0206cc9d90d361a6434e85fb01b1001e39d87550e16001a333c8af159914564078514841b05ec106466591e20ea4068466188ba10e430d4041808222aa32dc8e50df9191e65781e48c771a446ac462f980228c2307c9d9135a241a18bcc49062d0a6e4f189e10f4a251c2598cbf053509564f187a5128e1ea412a8282827304fc09c415d93ba09d4168815c8bd7) (q (ReplayFast.packedGroup 6 0x6a4717880503e212941f68835125a24a430280f10a66092c07380870616288a0d4c7c31b1e0a5c19741a38d461a4a0bbc02f074100ae01589d3030205dc01783a082ef0d8c11080b7007a27844ca89e317a604ac3e18645069a0d5c0bb87b1089e03c430c81450c3e27ea034c06d126601a20c0c9d3007e0d8c5af8689038e1e3c60a88ed016e293c4f0802f0f5a2dd46398d13007a1bb44ca8e030cce0a0c71786d7186207cc31a8c6318f620f467f8b8f112a06043e18d8f1aca210c06d8d071a3631340668d73052e0cba0c0c02f0741036e344878f182a274c5278b7505061bc46398b2d096a1dc2015c9dd13b200bc1d08b630eba04ac30c88710e4e0cfc109802a80830ebc1d88040819316c442240c7841e124a045c3b1035100f601e802f18a900f64f1808b02b627845e984d5007a02fc06d8a950766277c174835f02aa130c14b8935164609040638311019211b447b82730782227a045c9d9007a02dc4e980bf0ebe102201ec0db13c22f4c01e84f309da27744ef82e906be235446984290db2005a01ec9e117a6277406d89df05d2278c4d988af13c22f4c46a88d3011600f20b7c9e3075e094a06dc9e1005e2f4c06d84ed09e61a4c00bc9dd13be0ba431884490a82005c13d8a67090220ca06dc9e117a6036c4ee89df02aa068c31840db93ba0a2c4f0802f17a6277c174835f13b203b41a7829d01b627845e9828b13ba277c1af82e913b203b41a789b3089a0dfc0b740db93a61d7c2cc83211346036c38180a70e221c2c0c083ed194e184453e432193ba277c03089e282df09ec4ef82e90986150400b848102dd0bb65f3805a81db278405b80bf198203b20c0c9d30b320602145c02f0d25088e59a8738834f0a7444784e68347277c174827b0a82339a017c9e1005e13dc5e9402f805e27841cf8bd282730a341ee402f805e274c4f089dd06c609fc09c83ef113205ec01f843f05160a844f180a7068a251c3d284790fca18a432e868b034d04e64ef82028117277c17483630db210a2017c9e1005e2f4a03bc08b034500be05b802f13c227741b1827f051601dc4f180a70f4a251c01287e3073e04e43e18222804b223c012428b93c21a945e941bf82f608842b6402f93c200bc27b8bd2805f00bc1ae4077851a0fbc1db8970805f27844ec802f01f201dc27f89e113b200bc07c89e30d4a277207cc9e51346128203bc02f13b201dc00389e10f4a26b44ee836304fe1a94453803f087e0df415089471002223c0df87ff08f901de4f186a513b900be4ec89e113be00bc03b89d306a6224c1c880a680ef0a2c1af851915e22ff2017c9df06be27644f08077005e001c174832105da274c1c88cc1017e03e44ee42ed93ba01dc4ec89e113be00bc174800700e6085203bc9d913c20bb44e9807713c61a944ee407780ee153c2de8cc085db277c1af89d913c202dc1b982ed04fe2772176ca1f0c1a0bb454b4373814e27644f08515081217041b945158eba276227fc9c313a50df64f087a50e92001c05b836304fe220c297802506ae1ad44a386190fc50d4e4f08bd306be1d7c14589e105d218341a980bf014e0df2271c5bf017e11d225fc9d902b629ca1eec9e31142094c18a4373911e2d8c435857f036d0cbe4ef8d4f1ab20cba144c5c30e2a0a220eccafb06e61e5a09cc1d902710e464e985bf07210d764f0807517a5036e3b088f280c3279406d803d84f6277c224824906ba279417484c307322ee4214857b00c2299c240813f007a0f7222ac9d9188e1bc44df40f986ba0ba422a894301f1036e1748449098609241cc8aad01b511c66898b7513a633242ec878688cf37842cd8dcf1c5e353c6b283068353278c23589d306f62f64129815b002606a40f5c481174507064f282e903d506fe3f28a8b0fd1068e1cb817b02b623043ba81bf0382068a21eca630ef5108667f8a148217042c5d5441b978232f21b8c43d06e1104e3af88a287bf2e9453743c789fe28ba066c941019a25420b2c16502ce21ca010c021003e00644e880b719290b4616886a68777235c5758a86860f004406c85b1060d0e9600d813119222cb20a6c3b102990e864a78c5883fb07f45e04395841e227a015c9d1007e0d8c224823f0dd21204015431d84f608fa0b8c73f02e2066420941cb802203640e542b788922e84649423f807e112411f8c08852f04ac318427387760f1a12bc93714b5094646388c51061082e4f1859b1b9e380c00880d90b62285a093cc51104a049c61c41d39a12346c35d41cb8b62167a0cec73b0edd02760aa809c8327274401f8363047e050c49a8730830b27444ee8363007e00143c2402b93a20d8c01f8449033a24d4015416f93be1124189824904f606846298c86807b00f430a414b98be15e462e413180460084105412982de05c463d40ef8326066463d401b8032006c10540ed800e2f4c4f040d193c6180c1cb84dd01a1036667f8106814f001c5e989e080ef195443a402f93ca268409440158c1e17d40764007800e274400a86ef13bd005600389dd13a201dc06c801503b2076c139828d0a5a278451b89bb13ba112448a8c60802b27744e88363000e276400a875f00ee00bc4ef82e90db6029c3478014814f0adc51c89e1017e0a744d68599047a19cc3ce878110c60c62017c9d9052e0d8c13a89d90ebe1b1c01f825704a2) (ReplayFast.packedGroup 6 0x1a9a052c0b7089200fc1b18025014a084c30f889f01ee04fc0de40a582420092049c0250d822762045c41d01721b946398c63060e016c3b6402582ee001c4f089d3016e27741b1808b0442055401f8449062618fc10280050dd213cc0608351004a076c049808f06ee0074193814f028606043d280a513c226b454786f710721c9c1098184814b15740f780a5091212641ea4181829e278c1cc84d503f617c44b081fc823f251c48d8c110fc50476120858318f5046e44b87650545035e63189e30b3637846898dcf0bba0e940e540cd89aa0e6430685cb1109022e04584f71c0633fc4e989dd08de344c6398b75109630c405c86e518c62e3c46d891902ee278408f89bb1c5e251c3768d8f000e373c5af878f01ae28c461d8c431a0e06d406688450cd2046c0038dcf1b1e277446d8cff13a631cc5ba884b186202e43728c63123211bc6898b8f16be1e3c5188c3b1886341c0da89e102ee1bb408f80d7019a2114334808b09ee380c27989bb1c5e09cc6a78d591aea361c58c8add14c2374c57a8d831aca35ba08dcddf03f2294c27b89dd089200fc1b184c3049222240108297019e0e9c13d808106362b8c4e483b31235022e61889d313ba359467f846f1a2631cc5ba884b01721b946318b8f11b624640bb89e1023e26ec71789d9135a1e944a380b70dda363c0038dcf16be1e3c5188c3b1886341c0da88430cd2035c0668d731b0e2c6456e808b0f4a2774224803f06c609240d38021052e1d4c4c68c1f0819022e6a78d591ade360c57a8dd30a2637ac5108e0310ca19dc35281b9118608546ef829d06ae20246f2808b045e37dc3258df081af2dd4425878f146230ec6218d071a3627844ec89ad189a04a407789790d0502362798a5307322774224803f06ce0d8c4e980b70986092444480cf17521d4c19b808101ae0c6c046811d0235047e67f89d313ba11bc6898c7316ea212c5af878f146223b43728c63171e236c48c89e30d4a380c003859b1bc227643788c4706c602dc52789e102ee1bb46c78dcf186230ec6218d07036a047c27982731a9e06044ec873f15dd060606c8be7108a060423886691756119c6ac8851131235d40f98d8716322b746f48dfb0ff6131425e85a70cde22b46e98af504be304c64b8c7a823f274c4ee846f1a2633fc6398b7510962d7c3c78a31186230ec6218d0711b623b43728c6312322e3c0da89e30d4a380c003859b1bc2311c4ec89e102ee1bb46c78dcf1aca210c334885103520e644ee844906c6130c2738249019e0e9c1bf811e8353353c06c8d731b0e2c6456e8de91bf61fec262825309ca2f9c2d38471035109ce1cc89dd08920d8c2618249019e0e9c08f42538e7e2bba08fc3f9023e0822120c12901de29bc30e85a507fe14a2102c0b70626141a0fccd4f1ab235d46c38b1914122bd46c18d651add06a66ac83a30cdd068e4f1846b088506061e38b5e802b27644d6801482ef001c4ef82e913ba28fc067c9dd0492130c3188449019d03b63d3838c81cb10ec1af80210a4e20dc104887e819f0e9c53340c193ba055411f83148083137c60a402f9292248a015c73f0241001e020812b13c22f4c00380a7005e00ac02087c7128e27845e98007114e1a4c06080cf0b2a11e462d83570d16112c0c240cf818200bc01589dd13a60c4c003822113c226ec4538693007e01043e3862d0f821e944a3812b17a6055431f8975047e0b240c28c4f0dd2230418a8213077212c419f8093019e09e426e8bdd003a2fcc0fc40c193ba277c020812b007e18b444440a793ba055411f8934808300bc015894718b1001e01589e113b21c7400380410b2a18644ec89e100561d7c38e850f166a1022020c0070056276438e89e117a6274c05b808b005e0104015408b82561e943168619004a1ad2020c94718b1001e4ef829713c200ac003802f13be27642cc875f054e1bbc35e88a7128e2264490892d01c9001e4ef8007025618c2003c9df0dde277c4e9802f0056229c4f08bd3128e2484497800709da13cc00b400793c200ac3d2894717a6001c0d387e2807b0d8c354834b0b96123a015c9dd005600f44f08bd3007e09d402080a70596022a053c9e117a605bc0aa893480cf019c49980e700ca2442045c9e100560d8c01f8275007a2f4c0458a5306a2278c23580a7055a202a053c9e30732158a045c9e117a60d8c2f58972808305bc4f189d30082274c06085c902f22c4a020c0b7011500f64f089d901da00f44498041016e0d1c053839080832764076803d0b7e104c3af89e10b3200ac449802f092608142fc403d93b231dc4f0802f17a60104529802b04ea0d8c1a889d901da00f42ca81650c6600fc33682b308960a82020c02b13c200f44ec80a70cce0102076c02f007a27844ec802b17a6274c237829b10021ac40ce87df129624f4154404193c200f45e9828d13c6203c02083f713a609d41b1828d13c22f4c3af80ed0e962f44297404193b205bc02087be8057277401e802b13c200bc2ca803f02ee2a343e3861918b60af45ae844b0d160f3c44f4177805e0e82015c9dd16be1a240e3878f182a23b44e980b7149e27840178bd30f5a2dd463989e3007a344c3768e0306c606046248a8118c630c40158a5319fe2e3c48c817702561f0c3e383511aca068c5f38939078e255c18b8d07036a332442180cd1ae6))) (q (q (ReplayFast.packedGroup 6 0x208a089ce2f103504064f689d281a3057c068408f88ea023a076c90313bd03ae1d48462805700ac4ed40dd8af6277a06dc4f30471028e1cf80a281af05a40b640cd89d60dc205cc17113ad02be1c489e48157113c4ec4097804a1dc203bc81513c101be0b9881080cf059c0b5402580b62092005c02500ce002c4f289e1100a30142d786cc80cf019c4ef800b004a279414b88f50b5e1b32033c20313bd009600589e113ca00944dd89df052e080c5f1402580de274c11080b713c6056c012804b0026130423580dd051a18541cd83f30312078c04b402593ba274c03789e302b600944a7810f016e0124082829d06ee0dfc353809d001627944f08077100a327c25084dd0156353c5af81bf18e6019a055c9e3016e0d7c14b861701da1fb203bc9d3004a043c05b89df06be1d140378049020a0dfc1bb89e3000e27840738617010e01dc4ee409d85c2277203bc9df08920c4c124809d0439009603789e302b6274c11080b7001627944f08025072e117403b8203004901de4ef84a1100a262426e854d01a2133c36787a7011e0542012c9dd13a600fc1b1800700de278c0ad800b13ca278403b8805193e128426e8961004a088405b8b5f00d218541f98469014e353c639806796ea212c012878f105e236c00589e113c6001c3768e030b3637840378e2d1b9e33fc5ba884b11da363c6188d6500cd029e15b84c9098e0c345bc407780de001c4f08076813b277c1d9839b0f720bac629407793c6056c4e989dd00e3278c4ef80210c2a0924224831307ae0b9c03b831313be278c0108615089209241eb82e706be02dc15b85f70992131c47580710102082405780938222044c0e2408f828e075414e857680a327944f0880500a1022e09e852680e3299c114405193c627842508c9f09ba068a012c06f001627944f08b0f1346277c01289e313a602dc025801309820dec02a810103460ecc1ce8b41183900964f0800b161e277446d8cff18e62dd442581c7004a23b44ef80071862281463182031c5a363c5af80db1aca0142037c00b13ca27844ec89a300de1d7c2cc870300e22ef445c85df04561b2c111407180e2278400589d9161e277c377407787660e6c3dc8c5280e3278400589e500de1a24689800713c6166c6f089d913461d7c4dc829918f62c3c6a889df1c5a363c6e78c73082e0bb4476884f0dca20f463185b119fe080c5c78e0318622fac4248c3b08b501be4ec89d300e2278400589d9161e277c3778d6500dd01c600589e1161e277c1af800713ca22e431c881f13462d044ef8cdd13ba16dc124897500e2105420083db07a210b40a28b4513fd01be4f0800b13b22c3c4ef800713ba236c67f8b75109638b46c78c73040600944768c310dca30ec6318c4300a3380c6a889190b62344c4f1859b1bc2373c06c820b1a0e21246bd8d7d0646346c433402593fa0bb2005c0250116002c026c02b007b277404e8449014e055434581848017022c4f1815b073213544b0802502ee002c508816f17b20fec01e836702aa17ac1468139126a230404781a31136013401c805109aa0e644f0809309620ef41e1819b04260482028c0ab09e6048c03782d500a2086c10781ef00ed02ae460815509aa0e6434b83bd07861a2c0cd4077808a03aa01ec4170049002e0058025017e1b32005c9dd011601dc0aa803d09e6294c276800b13c6056c26a839906c600fc224800506a2318411f880b0dd22ca408c8383070a096c12c85e9078a0e544bd407780560092033cc491a262a0461d8c6318a22e3c48c83070b622cb4421814b174a19a4537836e807b00f44ee404793c613541cc80ab0f2a0a4c14883fd00ed00f60058d650116278c26a89e102ee1bb46c7800706c6236c0668d4f19fe00f45f381550d4a00fc224841d186231cc10280050a0e380c5b9834b181e1ba40bc83ab008e2d5405c83271c5e12ac03340b9817231245408c3b18a2035a01ec4170049002e4ee89e102ee009401e8093000e278c52986890d820f2447682a5001620b46398c630a0a022c0aa8e2f09ee380c2798d6502b60e6426a89610b3637843768d8f1b9e0d8c01f8449000a0d4431881851016353c1078119060e2f040078278807b277437889e1004a22646898d65000e278c2cd83991bc2022c0bb86ed1b1e373c1b188db019a353c67f81c702aa00fc22486a518e61a240498205000a380c5af800b1c5e00f45b986e91862202405c8b591896137c60a8a051876318c1f381cb165a1dc45f3873f02e20472052c9d9135a08ac3af8595068a22644a387a50c32176c29088810e821e24339408b93b2009404589c302ed022e04589dc81270944566408b9aca278c3528e03000e112446d83630b360e646f0836713c200944ec85990ebe05dc2ca86ed1b1e373c44c809317ce30c4052814f160a38bc09284f30116353c261824917520e9c0918209019d04964ec817713c200942ca875f0b322264052814f160a024c6b289e306c6059444c89d90b321d7c26e84d7196604944bc823d017e329a0b2cbe7000e30c44f186a51c06236c2cd8de113c205dc3768d8f1b9e38bc2d18d4f0115053e2de87c7035d0296003809318622f9c6b289e30d4a380c22488db06c6166c1cc8de113b227840bb80250b2a1bb46c78dcf016e02942798165160a38bc0458d4f09862ea4662861705b6) (ReplayFast.packedGroup 6 0x56c4b089d30442200430a88f70bd2256c23487a70b9e1f8c295855506d20c9c056860b01c612ec52b810507262e4c19a81e9091d00464ee8007002e002c4f0880113c6327c4e9801105a2068c02a8489091619e2008cd1316ea212c0118be7075623b43728007186230ec22a88db188e31444ec86f113a6293c4f0801700162d7c3c38b950022200405b84490bfa278c64f859b1bc2380c3768dcf06c601bc024861500aa2ea42658d4f03e616c406c8a5b108a33fc6838d1b18e631345d58d5918262da43ea86e30a2221445d78dfb0ff6131425e811310d62c12037cb751096008c5f383ab11da1b940038c31187611546238c5113b21bc44e98a4f13c2005c0058b5f0f0e2e546898c8311b600442fe89e30b36378470186ed1b9e33fc6838d1b036a01bc1138c7304e611c46a789511ab221145b486e310a201c45828121097a044c3fd8dfb175e14446b28d6e80ef31cc3fa40718b862f22037c007063a0d8c4e9831306ce002c4f08017100202dc01f8449193e01bc087861500aa2ea425d809301b60d8c00383670016278400b8801016e00fc64f8055099612ec543875d129e09bc28f819d0e4e329c437812d0e86295c23f877880df0fa41c980e706720114240829e8047005c00589e11002278c64f89d3004611ac037816f18322f640ad889b016607aa037c9fd13b1015622481d68047278c4e9805502aa056c030805500462772030c9dd063a2ca202ac9fd13b1012e3e687cb0bfa2922014c9d3016e012a011c00b13c2223c3e180171002278c64f800306c6274c05b8023099607cc05c806f0655008e00b800b13c217f44f184d5000e200464f873f0046170c58284b103d20074393861500ee1bac1ea8a711935008e39f872e8007278c26a80030c2a23dc2f4895b0f4e1d0200bc00b13c2005c05180170016008c1d98966802f277c377802313c21e94005888f128e1f0c3f6801700aa16fc24e8029102e267c45c85d7147625f416088a50bc900a602a80290016277c0e083430c6101560058017004627843e189470f4a015440b899f117209540d94055800e01544e989e513be1c14067405593be080c011800b0f860eec4ec4017804627843d2800b0f86223c4a387ed13be005c2df849d00c2205c4cf8a83117211dc2eb8a9b12fa0b0401489831302015449288a505f627c2030c0170052277c00581c1068618c2014c02313c20d1400589d90b3226b425381dc802f008c4f087a5001601cc2aa89df000e274c0148817133e2a0c05b8a9b0bee091c29380170a7d00a64e989e50052274c4f289df00c21c1400380ce805300a44ef80070109018600587c313b2008c1dd800a802f00a41b38227002d015626182e909ee03ac521402380160b2c4f1800b00460ecc1cb8ca48047274c05b89df00e2274c01186a71702084c1bd89d3021e2872011c9d3016e277c1af807100c2002c4f0881713a6278c4ef80070046274c4f189df000e130c1238cc511d61104223801f13c601c4235800713be002c03089e1102e068c26e88e9019605d404c87a70266274c02a84d509a627640468a5717260de410f82d8804702840d184dd11d2027401140a1803e330a011c05513c611ac4f081a3019613740118b67014223144638a19179102766628a27031a064406f80e10c2a020461b848080e3018400589e113a6278c057807102f610ec06a803903862abc04e4071801627844ef835f13a602dc038810f0e8a0272038c06113a601c206ac00b13a6278440b8007016e277c1af8b77087611744f08cc511d6132c06a89ab01a10276353809d111e1f0c4a781b70fcd01c600589e1016e277c1af89e3000e0394516807113b9039640b802113c618540728cc508963362072c0d511d2276426e86ac815f274c01489e3015e11a41b38016815f278c1b380db002d028644d86f5064d02364e989e3048e130c0d18c93064e1374266844102ea295c38985fb141502165bb843b02f6091c26184f701ca290a030c9e513c600a44ef800713ba02340304029815e002c4f080070302205c4ef88c913ba09241b6888f177e028c21c83db014209fc0148ac1010a0c3c3d0852283130ecc1cc8a6482db1b8c6ac88511ade0494288816c8303278c00389df13ba09241b680af0016278440b873f038e028c22e81cb0e66060413b81890e5e00a427183ad191e05420c0c00b13c2223c4f181cb015e1cfc0e3845d014615ac0e281d513c611742b187a7030107565b3854d0f4e06020e5c9fd13b1071e057800b038a329400541c5959214f42e083e0837b071c40c41b78d361c9a0d7c113097906a608984e483031a6c0db40778e7e1bdc37586f900ee1ddc3158a1882f335bc09486b68083071c02040af815e279400384ad0016277c174835f000e130c4ee824901ba15040bc8180834f21dc3f5418193ba251c3e18bf50b422b020bcc12b068616ac533891d0bda2c52057c17913be02bc4fe89d882f3002c4f2800713c60e640bc834304d6112c66c417993ca278c1cc89df05d2130c25789fd13b105de430815f0b36377a0a7cdd3029d05c667f891882db2ebc25e8dfb0ff6048a0b5c5091b0a0e020b4cd830a15059e592885282cb2c946f5415f95ba214a0a7cadd1bd505166ba8d88827b35cc42341399ae63622092ce2d10d1048e716881a824338bc434411d9c5e)) (q (ReplayFast.packedGroup 6 0x37f400f415d9bfa1a020adcdfb0239055e6fd84c482ab37ec00f41519baa37920a5ce030e5104867018120824b380c09241419c06204a09ec841027904ce2d8813c82472254421410b9082210a07cc8411089009601286d681d730e436b40e58d22356a020cc4d1ab5008e020802281432bac1444017802e276200cc0190141038e51781e08013227400440db833a276a06ac31d13b90106020882a81a3318c1998170819f25fc4cc897c819722fc2054095812a2c62009cde11baa37946fe88ad0025030635788af130a2b3a05ccc0b181a074432c40b383ea2f2a058cd130d0e0e3c02c40af98620782056c9e51312012a053cb2f0ef9029632e8b968083010402740a3889217da04eca2b18f902664f288af197608c200ac8970029025e5d28b2c812b05844e0405f89d2281c02f407197d6041c09880ef06c20c5a02dc68900b623b401286d718c6041c5f580711521024e0128c50811f2eac32086868047191c359864117ce008a046c9d90b221c3c380402f914e00ba042c78d028901f64ec83250c9a16a203bc131195901d6077843080e304c4077836080df344c6318b8f01b22fac596814b14dd01764f1805d0ca2176a036c1d31ab101266fd804880cb37540b24063925e249a030c92f1245016667f848480a7166c57e405195ee209c19187c90fa1013e344819e809727944d1804a809b23ec540404b900a180a024c15f07e9011e4f289a30aea1cd2022c14113b900264ce80088087331c085403d93ca205c45c8b8c807302543a64037824612f2011c0971659007e70187fa803b044c6fd8680802f31244e580b10d7d004e340811d0351002e3f989b4800f278442c85688007005c4f0801d0b2a002c44985bf0006200400f800309ee2774001801d002e001c0118013007a0072011c2bb014a278200fc55f01f20ecc4ec838b0942277426e843904fe0d8c50687a70f86328448b854f0085004e00e800b13c2007c24e80030f86005c0298595112616fc4008073068a251c2ed8a470a921b5443d887d08121d6418480130b1d007e001800793c60e7c003401d8006008c4f08017003e002c54d89d3016e088440087c30f4a251c0478075180601cc2aa801c8047277400189e10016007c54d839f00461f0c03a8c0300e6077c2aa888f087605ec5aa89d3016e27644d680171002083459381dd006e241c04a824507c632c2011c01f13c227644d680030016005c40080530096300c039888f03be02e4593401f803e274c4f18003004606fc0ad822108ba005c00589e11002327c05b803909ee011a01cc9e50abe1dac25089891426153448b80d102a21e9c0474023802e002c4f089d9161e000c4f1845d1002327c10689dc803f1cfc00b800b13c220044f189d3000610ec00f80030016005c22e89e11002327c587820d13b9007e4ec872f15921704650815509ee12fc43f881c802b1d84482400782f619844ee4003801627840018007002a013454d4015802a001c4f1815b002e002c4f08801193e000c4ee831d007e11241b185bf116a1a2c44f813f028624d4398818512a60d0c19e8a6713ca2c3c64c804500c6284c0f740158056000a009c99305ca27c2008c9e513321282003c00b000616fc54289d88007001c4e98003021a02dc1bd8a0b00ca039c1b189dc800f274c00589e1002e200405b8003021a001c04882210b66282c2aa804f06720cd419d832900e601f407389e3193e056c64c89e700da0304587400793a6002c3e189e1002e200444780b70006043400f89d9000e01cc3d2894708ae300c4d685550e8214fc00889dd07c6183c32e4007800e005c4f089d9161e0d9c4e9800b100202dc001810d13c6327c4ee831d06c61124249831300fa039c107831500ca04fc0ab864f14160ddc1bf8cbd178212344b040038016278400b880100062c3c1c589d9002600a40284013802e2784001800b1002274c2af89e5118a158450c888f0f8602dc43c83650026043c3a2873c8027002c00b89e10006157c4f288c51002158450c89dd007e2c3c5ba884b13a6293c5af80411396236c3e1888f10f20d9467f80b71a26001c1d984a109ba0e2c4ec89e302b625842cd8de11892380c3768dcf0c2a0fcc2f4895b08d21e9c6188741014e30ec1038d4f18a201646b281710b62210c00a800b002e157c4f288c513c220042b08a190716278c4c48a03002611b200acbe70f0e2e5468380d91a36270403b816c802704b433d4003802a278400580170006008c4e980b7050e004c14680c08047274c40080730f86155405b8c03003b277401f84490f4a223c0aa89d3000a0c4c31f831d06c6174c46082a10676103465f89ea802b274c0018015001627740ae8449007e09d406183270286007443b81a708a5007600189d90776002a00ac9e113b226b40058017100201cc44787c30f4a251c22b8555180621543a089dd081a00464f0800b002e277401f8449100227644d6888f0f4a215405b836310161d4c19c824b002a13ec4e28a190bea1022001c9d30016278400b880113c6327c008822102b61354001846b02de30645ec8a79016612046694003800e002c4f08011002e20044f18c9f0f86274c05b815b02aa008c03089e309aa056c4b089d3000600e4353810f003a00b40f4833506760ddc1bf83290eea305c5e0400386ce223c00189e309aa) (ReplayFast.packedGroup 6 0x3745f3898913b62034301860113c6166c6e789dd087e00fc0018bf916be05946898de11a9e236c67f8c7305961584462895713a62dd450c8a4f004a1cf41b18a87140610246048c630e86311462480e10eca092c48c8b8f00be021c02d8c31142a029c5b881e1011e03e46b2830510f606743cb86b91ade05140af86e3175e0124507816b0c46324206ec989101a00ec300408593ba09fc4f089e3003620344ee806d001a1edc4e9843f007e26244478085111e13dc4ee843f13b6253c00d880d072e1edc4e9803f001a17042e187c306c6244c62282a10102092c2938c2112ca07f42f8852b0656125c0d1408586c6280c15080e1010e029c3e18965016e021429540818f86276c2e185c1111e277421f803f101a262448982a101ba092c4b2808703fa0752036c01b001a278400cc9db115e253c3e189271252255c14d880d131207c40678769154100363778081001a32941d988b913ca18c42618343095d003606f800d13ca020400d89dd0e0a07044ee843f06da276c05f8b6b003201b4124839f098606620e0c1c1061613e20e0ca990e79037e16589d2801b020400d800d01be006c4ee8a99061609fc55d40df8f6e274a040c9dd13c6020431880df13ca172c61440dd817e039a040c9dd007e2972006c00d039100ee4ed81e91565006e4ef86ef003627744ef836d0102081c4f2824909860c642a080dd041200ec4ef8296807727844aa89dd06da2fd42d081c10b6a01b44e48337068200ea104c02f074204ac302420797d20a5a040c9dd13be092427c401b93c627744ef801b13ca30a42e586308037276c0018bf913ba30c423d89e31a26277c67f8c7313c235944a782070036081c4a789dd13be0924261808102560014130813e8103277c318401b97a6373c0408d8f0c620a5c3838b3916be274c5ba804f1552293c50280230035037e62a80808037318c068801a8103276c001894f13ba0db466c87c3194a112c13688c5118e011405b8a190e7a084c3b98b7f01be020406a856e840f27744ef824909f1081645f824280372e3c4f1859b1bc2285400d81290301006e5c78d5113c6166c6f080d90035064640289e0826733fc6898bf9009e01346318b8f189227644ee806f17d6095c0494095929e277401f836306760d0c3e181470c620a8437480a7005a2f545b28326810b0da4398401b942a04cc0428669003602540c8406b93ba01ac101c9dd06c600fc13a8bc68403253c4e9867f190907f632183e10f3e1f043d741fb93c607ec1598a6d073507ee4a782c5057e25dc61941f9853a223c0dc41f593ca237c2d78c0483e7278c1ff8ccc8287050c4f141ef88a22b820f5c4510fb5050e0a183ff18da066a0dbcb3717060c3415b419193c637842cd8036810b2fac04241818b8e06040c881b68017002c4bc41d78a3a15ba0ccc44504f905ce4ef819902e6181c0778d4f16d2108435b40e5880a0c92071c6cb014d01b62618ac109462c0202ccd130de22fe40ca80e3175630ac03680e51aa201643868b0a8347160c0eb4179873217c42f9824b070d05de6b78af71ade373c09981450cd2068a03bc6b701de01da0b8cdcf01b205da09ccd4f020e04e409981708273353c0838a151a9e277c4e0813902f2181a042c1810d6e02140db41a9821e04346494093809e2fe45528092811f2fe40d4808e83d317042e183e083cb2dd409b8bf91552024e0498a55184906a65fc8bed03c224dc1194127824e27dc612419d8d6e06740d441e396d20b5c0a2412796e60eac09389d28393279440681c883bf25ec1f840ed81da239a0eecd130a76285402141db907a246409880ef0c4e16120ebc9df09b214943be41d58a56029a0e9cd13190606fa021c06d0d6e04c40778042812f30c4624896b1a2627644eb865f142a025a037cc6300dd025e35b8a4d05be03bc100807780da1adc03b8baa80a3353c0368d6f00a100760b4801c80df036404b806e82cb059447d416182c223ea0e8c49f03c906464e080850dda0642029cb1900a501466a780508207224408141cb917614da0e0c5a117d207020e3c55b110107162ad8618838727040db405389b6014a0dfcd13021633fc50a41bd95ee06320dbc669163200da0dac10b0246285452682df04022cb20d7cc130081069e12a822e80c32524453806080a7014c0d340338c3200ca0d4c2630c75069e6e7801e83472c6400f40f981f22d8409e415f9a26353c4ef8511190235ec19183010fa100de5d7815f006d05de50a89c1163204945d78af702ee35bc09086b709ca006c089841902a9062e35b81a6829f353c0368d6f02722c6400f80518346062c028401f829e05dc090801f0979069e6b78af7024901b6689806c824b373c0cf4037824a055401b41a39a9e277c57b87bb00a3344c028419f829e05dc09084e5003f044c0aa801f0b36377c507409d81620274609419d826203bc665418d975e283c6fb818c8327216c42b871718590636430801f0319039667f80e48323354435b418d8296050425e41858282052c272401d941e00720aecdf702b906066b2813c82f730c4502417593822c640b741718cd22c640b840539912218409084bd0226014c0aa4171975e057c0ad8155035d00766fb801c82df2ebc0aa811282db277409f83cb0325059634481bd009d058609b884b0c5d04766fe811c803f)))) (q (q (ReplayFast.packedGroup 6 0xd8c6c7801b11b633fc5fc8c7313a62dd4527846f026e0584689803f001e04ac2e58005076200e425884cb0b3a0e846e7859b054a30a40ac8c631a9e24645c7805117ce02e406780ef0dda2782007c9dd001a274c2378d1313b6000c5fc8b7502c204dc4258a4f017e37844f1803d06c6363c00d88db19fe31cc1a5835106ee27846b286ed0082005c5f380ab13c60e644ed800317f22dd44ee800d13a611bc425813702c20d8c4f08d65003600f405f834b06a20ddc020801717ce1bb401f8d13149e278c26a8de11b1e236c67f8c730c620a941648d4f18c612c46188919001e264450a80d91382014c57b8d6f16be0212055cdcf0c62166c1528d4f18c624645c789910cd2214409084bd022605545d78b1901562702077c0c916d219a458c885101d32ebc0908155022d033e6188d1318e62d7c05440b998e602aa028c0bf031e04b433d403993c6277401e89d316ea006c5af8051129e04ac48f800513fa1194498803880a32f9c07789e1007a278c09589dd11ea112400283a1027e21341d8842f06ce166c5af8dcf00361abc4c485cb007e37841b186ed00a213cc19b84910be211141ec852704960a5424980e9041e021c4bd836b0ef901460068d8f003633fc4ed89dd11b631cc527800317f205840128c63123207b42378d13142a353c06c80f90cd20d9c01e835b0aca12e41bf8d65186202e44e08473163201440c640ab80b62d7a00bc01b0dda00344ee89db1bc2278c01e8d8f11b633fc0018bf918e627f4624801718c6246405583a116ba203c0dd80e48157373c318859b1a9e30c44c8896b0cd201bc42889c102422c640b784bc80831bb427984ed13ba00fc4ed800313a611bc6898b75026e02fc6f089e306c6363c46d8cff17f231cc4c486af0362124422486e90082277401f87b50be21cc41078197197901065f38bed0156276c0018bf916ea2fb44ee844906c600fc374895703e21abc37684f31a2604dc4e98a4f13c6378446d8cff18e60fb44578667019e24b4624804d0f2e318c5af806d107a2e3c0f281230cbe28542e389c11632136c42880411ade2bdc6448155028212f40a58df702a214343188d4f0fa230c404740ab9b9e17c4318859b0a4e353c30f809f0e4e21643ae8361009a0c5c63181ed142a036448c810b138219a458c8851175e05540a084bd029637dc5078af7012e35ba020cb5f008230c4047409f814e2b4a01cc9db0e7e253c357856b12de0f8c4f08b5b007202aa01ec00d0036277401e809f020200f44ee801b001a027c27b82150d9a274a080c9e502021b344e94101887a085204fc27f06c602fc1a584f713ca06441c5403d813e1b344e980b70079027e00689dd04fe0d8c05f834b084610cc01f803d13a600ac34581a5013e07ba01ec9dd001a0d8c5cf827f0696108c01f82a102320f3400d84f713ca262414e84ef09ea109c21689e31736298c4f084cf142607cc39885270426083c074897b010e0fc412e87a7170d003601e800d0036057c014c9db13c2200416589d31292277461a87c30f4a223c204836317ea0dec05b827500520f8c0a380c3064e0da401f880b05a60ae43f781010a9608da0afc9db007a003400d8c35081204ce3ab87c3186a2784400888f180621e4171887d10f62d6c18485e2807b278416589d3001a277401e805f001a01cc2aa89dd13b6000c16589d3003602dc142803d073e26ec06a84f711821f0c601888f0f4a040c4008949035a1c8c259877f0366069c42d864906922bac5008879060614c201ac03502fe02d208bc1130979010e618804281532fb40118a15010900364ee800d04ea278c165813313ca003400d89e11002327c4e98c1913ba112401f80a90a4e278c1b1867906f602dc101836709e603844058105022e0b3415781de828b0b0c16385008267006c00689e113ba09d44ee82cb131220044e989e313ce327c22f8449007e02a4293813193a627744ed836306f602dc1018ca707c6051a077c9db00062fe455489d3149e2dd46398c31004503864e989dd06c602dc15a82a080bf13dc33c400d93c2278c4ed805f000631542cd8bf905962dd40b0813713a6293c6e78d131bc200346a7801b19fe31cc3768b5f155202541528c3118c603445c78023142a036407c80dd17ce02145b486e310a2048425e811302aa2ebc2888d651add01fe03f819a81bb33fc6898b5f18e6276c00182cb13a6293c5fc8aa916ea008c50a89e318aa166c6e78de113fa31240218b690dc6214409084bd022605545d785111aca35ba04ec20f032e106a04ac9db00062fe41658b5f155220044e980b70dda278c62a859b16ea058409b8a4f19b2112c6e78ca51a2637846a789dd11b633fc639898900762314463836317ce286401f8025150e280c2048c631892114409683e31232024c09980950cbe03246188a1501ba078404786e3033a1f544288511175e05540c28df7141e05a46b287d080bf0b2c4e980b700be02744f140df911e20043e1894f05422594610852b0656031e2c180a6813b27941d489dd06c609fc27b835501aa0d9c29c84b706ee0f945d680c703cd021635b819d02620212047cd1319fe27744ed800317f231cc047809c81bb28546a7817316d21adc0ce813118fd02160778c7e80db02dc6f88df3081e149c2498211041e101a02fc9dd04fe006c006806d010a) (q (ReplayFast.packedGroup 6 0x2f9c1768b5f0e86187c3b9826909da00fc47d80f70222045404386e516ea07940ec8c6301362cb45c78a150b8e04f401c86ed0cce1b9c4e08053140e2bdc355800e807322244ef402f8022274a00fc01b13a600ac224801718c1006e4ee836313b6001c4ec875d136e02dc4f0835113fa1c9c0a483770426187c01f84490c623184398816d0222277c0cd80ad039a13b420d401793ba00fc1b18c770d1602aa008c3a10f82217a007c1af1add003600389d916c627741b1800d042a13dc5e989e0801b274c00689dd06c600fc444400d93be276c63b885f069613dc0334001800e2774000836313b62764435831f0c62277c4ee89e30e120e642248a87017e00fc3ae872704261714228873100aa0da426580df13c100064ed800713b22a1c05f89fd0eba1c9c109831f10d631545888001001a277c40789e0801b277401f8abb07a614745c08b33040900264ec875d192e0cb4295400793b6000c4ee800d06c6001c13a8b9b13a61d8c004803d081216e42de85db038a235a003c9db000600f400480070ab6276c3b1840910be16e40e54007800e276c0018b75026e00344e98a4f13ba006c01e8009001e2794689894911b633fc5fc8c73105201346318919171e0044095800517ea0e842d08dcf027e10bc6a7858b17ce02e400b89db000600f40038011025600244ee858b17ce25245fa85a10742006c00789e5000a04fc2178d4f16ea274c5278bf919fe033a00bc0170dda278200bcd8f019219a45b48b19003e2bdc6b28d6e8023276c0018b75026e2fe401e8007001a274c52789dd0036002400783631b1e236c67f89e11aca1bb400889db0e7e1cf2008cbe70022276c20487650eae189401788a7041224b40c985370496201c2be8a230e7a0c2c54c40118c62353c00b40078036001c37689e0800f277400480070256276c001803d12922fd42d083a10036003400789e5000a2d7c09f842f1a9e373c5fc8b7502c2274c5278d131b1e236c67f8c730022277400480070256276c001803d12922fd42d083a10036003400789e5000a2d7c09f842f1a9e2fe45548dcf16ea058409b8d131b1e236c67f8c730d6627f407583171892318c0ed81ed142a010c0838b6901f22c64371801f15ee35946b7401197ce00946318919171e02e40648669186202a45b48b19003e2bdc6b28d6e800f276c0018b75026e00344e980b7149e277400d803d0012003c4f283631b1e236c67f8bf9143e0d4427684f313c2359414e86ed007227744ed8003007e27843d286ed1aca2dd409b89d3149e344c46d8cff17f231cc359850313fa01840088c49009a373c403821718c61124318800716be24645c786e91a9e2aa40f281b5198e01c418b8669029e02bc5d5403997ce00e44ed89e10236189401788a7074224b429b8269042e255c0c98556807318c46a7801782c2344c63982a518c6033c48c8b8f017205da008c619023d003e4dd89e0801300344ee800f001227944ee800d06c6006c4ed801104ea06445cd8c050b5e274a008c9db003600244f28989002216bc3a389e0801f1b344e9800f0023276c01e80090006253c689801117ce006c6f089e3001a363c5fc8c7313a62dd4527816117da005c09583a10b422d7c0128c63006d005e4ed800316ea04dc4e98a4f00222f9c00d8009007a37844f1800d1b1e236c67f8bf918e627846b286ed161e2f4c0268dcf18c6166c3188b5f12322e3c6a7805b002d00de6898cff171e276c4ee88db1232166c5af8dcf00062dd409b89d3149e31cc4f08d650dda2c3c62481e50cbe28540df8669006e2c644e080d90b8e353c6938d290146008432b40179322070a008c00d13ba105c4e9800f19fe276c46d8c73007a002400189fd17f2105c5ba8137009a318c48c89e3003602642cd873f0ad61d946e786b31bc20034689894f171e005c095891f12622d7c5548317142a255c6c789e11aca00443cb8180802f33fc4ed88db18e600f4004800313fa2fe420b8b75026e0134631891913c6006c04c859b1b9e37840068d8f0c6227846b28d4f0dda26443348b5f006e2aa458c80711381003e13a8bb4801300244f18de113b6000c01e800d1b1e006c4ee88db19fe2fe463986cd1052274c5ba8a4f08de02dc09b8d13009a318c48c8b8f001e2f9c2cd80170256172c01c83a11852373c6a789e1019e02e40424017801a00244ee86cd13a6278c00780b709aa0d8c1a889dd0892318401f89db0d9a274c05b840907c620a41b1873d1406187c398816d01e201fa007c9db0e7e1cf2004c0bf13c627740068363007e0e641b3800904ea25cc60c8351101613cc03583750201002667f89db13ba236c63989e300062fe40078b5f02ca002402782a518c62464618859b00a22f9c0ca85b90ec6378401e800d1b1e344c4a7823b179a042c09585cb000a1c1c1d08c2906ae2ce46e78b351ace04e400b81d116e6302c36f80228217276c4ee8449007e1d8c05f836318c21a2c055410185620ab410781de81572774224873102da073a042c6ed01dd0146015800e8083253c2a9824e802f11bc2f785370c32099a004c9db001e02fc4f1803d13ba00341b1801b0b5e1c1c1a581b1092227844ee803f13b602fc3b18727042604b44ab84fd0b5e1abc4c489e3001218c42248731014e064c2f8400f93b602fc4f184d51bc2000c01e89dd001a) (ReplayFast.packedGroup 6 0x5419e8000802b27844ee83630f86276c00182cb13a6000400d89df016e353c67f89dd11b631cc0068be7149e2dd45fc816116be009463189191a262e3c05c86ed0192278c00c843f007e253c62282a118420d8400a89dd087e00fc1508c4513b6000c16589d30002006c4ef80b7001a253c4ca80df02fa0cd41b489e9005a149c109832701ce04140a380870aaa0f8c12640159b9e30c405481e3000e1b8c6b28be705962dd45af8c7313a6353c21f8d6f02fa00544f4851f1891006600083a9003612544f082cb13a6277c4ee843f007e0d8c00c80b7188a17c439885270102280a00dc2e9000100364f0801b13be276c4ee843f007e000c0008809001a1d8c1658bcd0b2a07d433a855906c6294c17a82f302fa09fc21589e305420d5c1d4852d126a10d414281b908b2009c07f811900ad0036000801b13be20243768d4f13b6000c68988db19fe2fe463989d316ea293c09b800d13ca301441d8b0f137600ec6e78c49009a278c6f08d8f16be318c2cd8aa903ca24645c78071019219a461881dd03c62c645d78049141e2bdc6b28d6e801b274c1cf80010036277c3768d4f13ba10fc01f894f06c6294c17a82f306ce09fc05b8c6f054207e4097801f1b1e0d341ac837f005e007401a87a516a200341bf89dd06c610fc01f827f05420004179839f14a60bd4637812f016e0d9c0be8c9d013a14b405a80f3092500366ef89fd001900d64ee843f13a60e7c1b1836704fe02dc01f82a100020bcc52982f518de04bc00f8359069a0dfc017817d13c6327404e852d016a03cc249400d9b9e359467f89db13ba236c639800316ea04dc5fc804d18c624644c886691a262e3c4e9836706c62d7c55480711382003458c8d6f175e2bdc4308a0f023a12f4089815d082210641078622803b00044ef89dd007e26ec24a89e30be20072017c00114a6277413f80b706c6007c1a681f9087e00fc15084f9049605f400d89df1012276c39f894f125e18dc4ca802f016e32742968685016a021c56d402f93c61e944538b5101d9007e4ee800114a602dc0fc84f90496006c4ef89db129e1f0c00f87c313b61cfc4a7880f00c622cc50c873c803f007c28180a10fd5007e4ee8363087e00fc13f82a105e60e7c52982f518de04bc05b836702fa278c1128c9d0a5a00d4477868d0fce1e9c16e8153003b0274398401b93ba00fc52e401593c637842cd8baf10a230c40ad80b1097a1f4400e4011851e277421f803f04ee0bc41b682ef1576145c1e988bf05fa0be416682cf03fe04ec309400f97ce30c4054400d99fe31cc04b40078a2235946b7400193ba276c00389d9000200341b182751736274c00d8c73000e276c0018bf913ba00341b1800104ea2e6c5b981610dca318c67f89d90de2311c4e9802b17ce2d7c0ca8137024e2cb40f688db1232363c37d800f13c23594512801513c6378437685950246004400086ee8023353c08389c11632136c00f89d316c6004200fcdcf0b362ebc4288155028212f4089863d1609006e4f286cd0c7a16bc4f08425008d005600089df0ddd003e4ee8001001a09d41b1803f087e13dc1508973055602ec05e83b501aa31ba006c001000e2764435831f0036276c00389d90eba10240078c3513b6000c00389d9001e252400a89df13ba1d742048aeb19a227543298727000200fc13b800d13c1006e38486ef13bd00563778000801f27844f189db000e276400089dd007e147c3ae840901b621ac18f87270e86003c00a801b003e1624400802193ba112401f836310de01ac0968178803f1d742c48b63132a08643198b11018a25343c585d10326278200dc6ef000100564ee80010596017c4e9400f80021bbc4ef400b8e862764329875d1002040c2d4800d0d961b244e7883f014d00064f089dd000e000400589db000627643ae895500f2274c007865109c201742ed85ab0035003e453858113c1002e00389d913b6000c000875d13aa1f0c393874300162782006c60f100216a429586c901c5002e4aa89d90ca61d742d48103001500064ed800713b2000c000812b004227844ee800713c60004095800f002a09fc140827b003e00346a7859b1b9e02dc52783631b1e276c001894f1bc2344c4ec875d0de2311c46d8cff17f231cc3768969005e2764587839913b6325c05b8363129e1d744c4880512de1c9c0468213007e0cac3118451025a1e64138805509222eca017c8390e4e1c1c5f382ed0426187c5af8b39007e23ec1528451022a07945ba8c6301362cb45c78c3108060164077402184022782006c00d13b1007e00089dd04fe04ac1d04015801e276c001894f000204ac4f1800713b21d744ee87270f8a2a1c435831f01b6084c3a1803f017e00544ee827f0001005635885a1036e2784004c94f030e27643ae888f002a25a44008009001601f4132879f0ba2161c538898f11f21e0a007c9db00060004095800713b2003c00089dd04f60a0413f89df0256278c00389d9001a00044ee827f02560e82007c20113c1003605b836d13b61d74393859d0042329c109844b007e043c0eb400193c6276c00389d90eba2774000801f0002001c4ec8b63001a00bc000800d000e27644ed800316c627741b18d8f1bc2344c3ae86f1188e236c67f8bf918e6293c4db80b713c235941a88a8713fa036c39383a10dc2325c00a8bd30292))) (q (q (ReplayFast.packedGroup 6 0x31cc61881e1033a35bc57b8167024212f4089815500ca14343e8808f17ce24bc0728163196d00260098d8f002e373c67f89db13ba236c6398003009e2fe40268c6312321bb44c8866913763124006894f186225ac03789c11632049457b8d6f0012077400a8aa8802f377c00b8dcf19fe276c4ee88db18e6000c0278bf9009a318c48c89910cd231240068d1303ca2aa4037865f138228540b88b190252062a00cc8a70cb5005e2ad8018802b1d8c61988990b2a159a009c9db186a04cc20440099892013c4b58d1317f22f9c007819516ea197c11d8a150d6e0f7c03b4007800e000400482e913be27843768d4f1aca02dc4ee83631b1e37844f18a4f001a276c001894f1a26236c67f8bf918e61d744fe8ca717ce0bb45af810f022a04340ca88fb0e1a296c585883d01d626446318b8f17d6270400982e913be2784254849501820152009c05315ee35bc35b8a1515222dd45f7863d0081001e4ec8c490002002417489df13c21bb46a78d651b1e37844f1800d13b6277446d8cff00062fe4639804f009a318c48c8991000e004c0038001001235941748d4f13be27843768cff13b6277446d8c7300062fe45af804f009a318c48c89911892294c05b83631b1e378400683a102560d341bf8367186225ac03789c100a62bdc6b78097032a2aa40158be68027373c2cd8669186221444b5812100de05d425e400796be278c26a800100120ba44ef89e10dda353c6b282f714a602dc4ee83631b1e3784527803f09521254224800713b6255c0f889dd0892277c4c480b706c6003401f88af101e0e841f687070f8e313c494892d069a092c2998a230ba2027c4e6821301a603d407885e70cd5001e6e785f10b36001c31181ea800f33fc4ed88db18e6000c5fc804f009a318c48c89910cd2344c5c78c49001a1a2c6188b751552008c0f08071142a06744e08d6f000e06f2004c9e3001a277401f89db0006253c3e18c5519b21684225800913c2004c6a789df001a31546e78a4f012a1bb44f1859b13b6000c5fc82cb16be2aa45ba8161026e37840068d1319fe31cc0bd8d651862318c01180d1020e074c4e080dd0dc6003c428800701d100264ec875d1052036c435851f063e1c9c05f87430036277c00489e080270ba4000400d800200344ec8017002a009400b800d13b2276c3ae89dd087e00fc00089fd10521c9c05f8213002500964f288210f21005e4ed800d13b21d744ee89d309f209fc4388016803f274c17489e113be25742de8040802b278c4ed800d13b21d744ee843f000200544f2882110521c9c1cb883b017e006c4ef8b0f13c1006e10989dd007e000454c87f705fe06a200ac9db001a27643ae89dd087e00fc00089fd10521c9c05f821300270d8c0be83cd13d10036000801313ca208400a89db001a277401f87630d1609fc63a8363015613e200ac9d3002a18e44f0401593c2276c0018bf919fe344c639800d17ce293c00989e5000220844f1801513be30145af81650ac2231442f8b75004a318c5c78d4f0172236c48c89891076166c6f08dcf0dda012c0648c49186202a404781e30faa14443718baf0092283c0b48d650fa100564ee803f14b9004e4ed80030036277c009801f13ba09fc00a401f93a6156c4f080198b2a1e4a00aca4f0026000400d89df05ee353c0068be713ba10fc01f89db0006253c67f80151b1e0d8c529817d09f202dc15081b913c23594125829d0dda26ec3d284fb16a200745ba801913b6253c00a80b713ba000452981b9053a10fc01f83630542004c4f087a50036277c08d817d05ee0ea426a861b07d63274296828511de03cc07e87e512ae187c3fe87f90e4e264c3ae809f003e274403489d8803f217420640199bbe00644ef8995114e2b94044852b018d00666e780191be2106438c83be803b0d140e3401997f230c423d8d1318e604dc0678a0501a235bc631899115ee2e3c05c8669141e27044288b19175e056c0ae8116802b00040be80b70596004c00089dd05e60f3419a89e100e61554477839f020a2304045852c802700344ee843f007e276c0018001002a0d8c52982f302fa0f3427c827f0542278400c8001002a27844ee827f087e00fc1b182a102fa0bcc52989e30036277c4ed8003129e02dc0dc801316ea08ec2a9859501fe0a1429788c106ae05340524013802602dc1e6800102fa27741b1800d087e00fc4f4801d0d162dd200ec9db00062fe40b08001002a294c4ee84ab016e06e413f8359149e006c4ef89e10dda278c1d4843f02fa186c22c8d65007e0d8c15084f9079a363c26a8de11a9e00345f3894f1a26236c67f8c7316be27a403680250426318c3938c31019e24645c780b907c61d740f180071ade264462484db15ee023c4288c890fa214340a8815d1bee055c25e86711b9e32741e7852d03420a1447780fb0166126c499803080272774000801514a602dc13f835913c60ea421f817d0c3611641e68d8f003600344ef8d4f13b6000c5fc8161016e293c00089e10dda359452989dd06c637844f18be7007e344c46d8cff18e62d7c4f4806d004a084c6318c31019e24645c780b903c6001c6b7899109b62bdc4288c89002614343e8808f15da312200cc9d30ec600644e989e3075210fc30d845909aa04641c1838504b609641b38b17078a2b0c4d74019837202fc5a58934802b) (ReplayFast.packedGroup 5 0x144ed800113ba278c00389e51042003c00689e0801f27643ae89fd18ee1c9c109803f08921bbc03589df0306327c26e8142801b27740028275000e00044f2882113c6112437780c313be30142508561193e231426e885f08be274c293813080130a3c4ee827705e20bbc06683e5118213c400840079bc2278c4ee80050002276c46d8cff00062fe46398a5305ee0bd417982e913c235944ef8d4f0dda001c4e98b73059605846c7800913b2311c3728c970de2318c5af89191322032c00789df13b6000c006400f9b9e166c3348851001e048425e811302aa2ebc58c89c1020e2cb4049889916b217fa007c9db0d9a16bc566400d929e203c64240098002276c4ee8003000e274c4f184d505960bd4529800504ea0d8c36680bf03f60d32003c9db13ba0004529800507ee02dc17982f505ee278c00489dd0002294c00283f70f86253c16580b706f609d44f184d5000e33642d0844b1832030c0d585270122020c08481450a5900264ec875d10521c9c10980cb18aa0082003c9dd0002294c4f182f305ea032c002c00913b6000c0038001000a274c4a78bef003d00164ec89db13ba000c003800113a60ba44ef89e106c6154c4a78c330ec6003401f86cd017e16f41278357046a0014015868b0cda23d422580ab189d00264ee89db000e274c1b18763001a00fc4f28449082e1b3431e868b18ea16e42d7807b0e0e02ac6274007801a000400389e5104200245f4838b052e277a004c9db000e00044f2882113ba11244f18363016e00244f089db000e00044f288211076278c6f0800d00062fe4639800f016e27741b189db000e00044f288211076000c4a78449001a00fc14b86310492011417388f50b420cc45e2813f1672120c2f9802d11d5003e4ef8095180a2c3c2b08c9f16be363c462804f10be01345548c63006d00264ec875d194e043c086861513c227942c681890d29001e00689db0006253c0008007001227643ae89cf134a19444ec82f705d227844ef813509c2325c4af85db0fae23d2004c007149e00344ed8003000233fc5fc8b5f001201e455489db0eba01e45ba894f139e31cc52982f705d227846b289df1a9e26ec3d289ad0dda004c2688d8f0032373c5fc8165009e344c0bd8c3118c603440118991142a041c33489c11632067c57b8d6f001e01d435b400996be001c527800d0002276c0018a5305d227846b289df1a9e26ec37680091aca33fc4ed89dd11b631cc0018b5f009e2fe40268c6312322784376899113763124527800d129e1ac44078d8f003a2dd40f28aa900de197c4e08b1909b633fc6898a15001a276c001894f0d62363c30488a70c4a)) (q (ReplayFast.packedGroup 3 0x274c3ae858901b61c9c11685810752006c00589de801f11bc53a89d2801b2794410863913c100264f089dd007e276c001800712920014000800908de0d8c13a8a5305ee0ba44e989df0ec611244058c6105a6092c006800513ba09d41b180bf05660d32006c00d001e22f431480d7090e14ac36986d10ef9003e4ed8595006500364e9854703ee107a004c007000a003c16589d30002001c002800913be26ec006400f801e1bbc002400f8052277a006c9d3051e0bcc460800c80130a3c17882ef019a0ed4460801108c20022006c39f13ba09dc22489d3007e294c17a82f306ce05f463787b3086e118452b80e0800f) (ReplayFast.packedGroup 1 0x275c4e88001000e0034003800513ba002400789db000e00244ec8829186a27844ee800504ee276c0018007129200244ec831f10d6176c668803f0596))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000009000000484001000000000000020084000000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000009000000484001000000000000020084000000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000009000000484001000000000000020084000000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 86, 91, 101, 156, 170, 175, 178, 204, 207, 235, 250] 0x400080000009000000484001000000000000020084000000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)
