import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15a2744680d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca31461845)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c437869) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21a433865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc357f2fc)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045f8b9)) (.fork (leaf 0xc21742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb215c2a853)) (.fork (leaf 0x16629451883) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbbd702de)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619431843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ba354668c5)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10c145) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea39471865)) (.fork (leaf 0x1922a444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcad8e240)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac3284d) (leaf 0x132834))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3346588d)) (.fork (leaf 0x1ca1b432825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d81b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e43a869) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb6d66234)) (leaf 0x3603c0600b115c2a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc31833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x17e2ec4f89b)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc758723e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x73066)) (.fork (leaf 0x13a2544681d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbfd782ee)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b234464889)) (.fork (leaf 0x1c61ac33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1722644a889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1b235c6a8d3)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e891) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10f18d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233464851)) (.fork (leaf 0xe21b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a23346588d)) (.fork (leaf 0xea1b432825) (leaf 0x12a824))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb4d62234)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f85d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3545a895)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21a433849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12222408809)) (.fork (leaf 0x14227c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f80e)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x202304588a1)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a472869)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1b23542c855)) (.fork (leaf 0x1c62ac51883) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5a034)) (.fork (leaf 0x1422744a88d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbdd742e6)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc32863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422644b889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21d439855) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee39c6b8c7)) (leaf 0x1622b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1b43584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba16c2681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c728c9)) (.fork (leaf 0x11218f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x10e1a1) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1a23346288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e42c839) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb8d6a236)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c32863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x10e195) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a432829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c51863)) (.fork (leaf 0x15224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x120810)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12681c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da394668ad)) (.fork (leaf 0x13625c49883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021f43d85d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11e80c)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c668cb)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b23544c859)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xf61ac2582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x15a2744888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1b617c2d81b) (leaf 0x123816))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x105603262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f821) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1a432825) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x110a1f)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11a804)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436869) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d452825) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be344678c7)) (.fork (leaf 0xd219c32829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4b88f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021fc3785f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc4581300)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f8a1)) (.fork (leaf 0xba1542681d) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea35469895)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x15629c51883) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5602c)) (.fork (leaf 0x1422744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbcd722e2)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19231c62889)) (.fork (leaf 0xe619431843) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10d197) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3946a8c5)) (leaf 0x10f1ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b435863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3a472865)) (.fork (leaf 0x13623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xcbd9031e)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742d855) (leaf 0x124818))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b6354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c27847)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e478881)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43a839) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb7d68236)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4768b1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc29833) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f636c5d89b)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21c434865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10114b) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x102a03) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc0d7a2f2)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x112a23)) (.fork (leaf 0x1722844c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235464859)) (.fork (leaf 0xf21d432855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c6b8d3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1422744c821) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19a32c6288d)) (.fork (leaf 0xda19422825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb5d64234)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1181ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c69857)) (.fork (leaf 0xee1d439863) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x14227c4e89b)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x15222414809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc658523e)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239454869)) (.fork (leaf 0x1a224446889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd219c32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a3144684d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1161bf)) (.fork (leaf 0xc21742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c72869)) (.fork (leaf 0x11518f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1141a1) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7)) (.fork (leaf 0x17627c4d81b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb9d6c236)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xce19431823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2ec568ab)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x13a2540e815)) (.fork (leaf 0x17e27c4781f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da39471865)) (.fork (leaf 0x15226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc9d8c240)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc2d7e23c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1b434865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13e2744d88b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x109147) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2b44888d) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c48821) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219422825) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb355f2bc)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2b452825) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0xd219c32849) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4d897) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc3d802fe)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x12581a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c629451883) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1a433847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4f01e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbc5712e0)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61ac32863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da394668c5)) (leaf 0x3543a8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x107169) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11e23445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcb58f240)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xba16c2a84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3282d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1942a845)) (.fork (leaf 0x14227448821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1d432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x17627c4d893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e43a859) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11b806)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a815) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc31833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1be36c4f89b)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a432849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc758730c)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x79072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1111f7)) (.fork (leaf 0x1b22644a889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ea1d439855) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3184b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f89d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2d45683d)) (.fork (leaf 0x1b616c2581b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e2444788b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba334658c5)) (.fork (leaf 0x1ca1d436865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10313d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62744d88b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb5563234)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f821) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x114a27)) (.fork (leaf 0x16a2744c895) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1be35c4f897)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433849) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11f88e)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc217c2d857) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x16224446889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1c62cc51883) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x1ba2844e895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x1f61ec3986b) (leaf 0x13b846))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d80a)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722644b889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1a233c668cb)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac3184b) (leaf 0x130830))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742d81d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c728a9)) (.fork (leaf 0x11318f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1101a1) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a23346284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb956b236)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xce19431843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3945a8a5)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da394718a5)) (.fork (leaf 0x19224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x120890)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3946686d)) (.fork (leaf 0x16625c49883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11e88c)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19431825) (leaf 0x129822))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be3746d8d3)) (.fork (leaf 0x10c175) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x107147) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2744888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822f45a89d)) (.fork (leaf 0x1b616c2984b) (leaf 0x123896))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c53867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f821) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668cb)) (.fork (leaf 0xea1b432845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62744d893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb4561234)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32462845)) (.fork (leaf 0x10aa13) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c436831) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x18620c21803)) (.fork (leaf 0x17e2844f88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3783f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc4d82302)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045c8a1)) (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3582f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1662ac51883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5702e)) (.fork (leaf 0x1ba2744d895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a232463889)) (.fork (leaf 0xe619431823) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x13225c4a889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21d439865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de39c678c7)) (leaf 0x1161ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d2394628a5)) (.fork (leaf 0x15623445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121812)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2a81d) (leaf 0x124898))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20238460881)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e434839) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb8569236)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe618c29833) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d4568a5)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a432849) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ce39471863)) (.fork (leaf 0x13224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc8589310)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a625449883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1de1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc157b2f4)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22844c889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1d239c728e3)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xd618c2582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122894)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xc21742d855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x20230440841)) (.fork (leaf 0x1822844e891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da374668cb)) (.fork (leaf 0x1ca1b432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb6565234)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e821) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61d439833) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ba36c4e89b)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13422843) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x202384688a1)) (.fork (leaf 0x18622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce19c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x72064)) (.fork (leaf 0x1ba2744a88d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1be36c678cb)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x118a2f)) (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a473869)) (.fork (leaf 0x11718f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235469855)) (.fork (leaf 0xda1942682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x15629451883) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x87)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba56d236)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2ec5a8b3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a432829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea394718c5)) (.fork (leaf 0x19226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xca58d240)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c69857)) (.fork (leaf 0x108a0f) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a433865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f42e83d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc357f23c)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x138840))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10c147) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0655089a50d1a1ada1bfc1d306be2154476409181221954556437b954e063429682b486970c841a5437187b60f5c0e4436d948a0dae0fb8aa686d31ed41af436791d22d9c476435f91f223cc0e941918322071c4ec43598d762a821a9c95b06a50d561c6838f03890d4e4af81d286a31afc550434b863a0712046c08d0f5104f609e813f03910d262c480a704790ce64878911038d0cde1c4838703890cd62b987a886670df41bd81c4865b3cd47a242bb85763662191c2bb1b2d0c6e15d8d94862b0aec6c943118576364211bc23719650c3e11b8cb0861b08dc657430b846e32b2184c237195509ce1398ca4860f09cc651430584e63282181c273193d0c061398c9c85030a0464342f985023212179c28119050bc61408c8085db0a0463f42eb801631da173c295183d0b9614a8c1c85c70a5460d42df852a306216ec25117f909e613c8bec85b709e45f5427f84fe2f7a153c27f17b9092e5e782a704962f02168c2a717790b3e54e82f885972a6416e4177953205da031ca9d00c50b1e4c78b6f13250b1637f8701157d0b0e5578845143227ba160c845143221d215fc1d70c92245c31f42bd9b56218c6d642bb9b1a00046c742b999121d0c64542b583e62a9a159c08b010d0ac6552877d167a1dea157cbf517ee0aae3298aa8850331ec0f28c7c84e7326464d818f831e2a9a12acc8915ee322a126ccb5196e08ee0de8aa6846f329c0f68ca88463319c6328c3915e230ea08fcc4f023d002e0058c61189e08d40058291052a31841188c0f183e30c4005829504a231841188c63188e312461c8c3b185a30741558c0c846b308c5778c248463313c6028ae3180d002e1578237052a30841488c130502300c13c8bf304e608d411d824d04aa08c40058f431e822e0a005c00b172108c61188b9e84ab09545d4424d849a2eda11dc23b178d08d611a8bd684e709cc5f24237852a0a44128827904fe30d461b8c25183e303c6088c0717fe2fb45ef82b1049608dc5df8bc117762ebc0898bac85632f3c5e586cc855f0a5414882511896313461c8c3b055230c460f8c1105572ff45fa8add17ed0aa661d8c3918462bac61242a7854e2eac0ea8bac854f08dc5d74295982a07a460b429184a20a04600425185220a54128824b046e2f445e98bcb177e2f045dd8baf02122eb214ac27f17c10a4613c8bee85030a0413f827317c50a0613c8bf084ff2f640018bda84f32f9c0eb8be884e708d41288bd4846b08ec11a8bc48477093411d8bb4849b09541268ba684ab09541398f411e7e2e02139c00b171d09561188b9c84a308d41258bc2846b08ec11a8bb28477093411d8ba4849b09341288f3f1e7a2dfa128c00b171909361188b9a849708d411b8bb0846b08ec11a8ba2847708ec1258f3d1e762df2125c00b171508ee1188b98846f08d45d0823704763ce479b8b788477002c5c3423784622e5211ac235046e3cec79c8b7a846f002c5c44235972e08c654e8b9280172a645c2400980122cec005421f80122ce4005421d80122cdc005421b80122cd4005421980122cac005400780122c3c0054005800a2b3c00341ed800a2b3400341e9800a2b2c0034003800a2b24003400180022b1c00141e580022b1400141d780022b0c00141d580022b0400141d3953e2a6c55d41c9953a2a6455c41c795362a7c55b41c595322a7455a41c380162a4c00441b7951e002a0d2ca790015068e53b800a8343294c005419f94a2002a0cec9cf0015066e4398006833321bc003419790d6001a0cac867000d064e4328006832320cc001418b9062000a0c4c82f000506164168002830720a4005417f904a002a0bec823001505ce410800a82e31d64003416f8eae001a0b6c755000d05ae3a9800682d31d4400341678e9e001a0b2c74d000d058e3a5800682c31d2400341598e4a000a0a9c7210005054638f8002829f19e4003414d8cee001a0a5c675000d05263398006828f19c400341438cde001a0a0c66d000d04e63358006826f19a400341358c6e000a099c635000504c63198006825f18c4003412d8c5e001a094c62d000d049e3158006824b18a400341238c4e001a090c625000d047631180068237188400341158bd6000a089c5e5000504262f18002820b001c2f080048203001c2ef800481f3001c2ee800481eb001c2ed800481e3001c2ec800481df001c2eb800481c7000c2ea800081af000c2e88000817f000c2e78000817b000c2e680008177000c2e58000817316f400440b78b76002205ac595001102ce2a380088163114c00440af889a0022056c4490011027e1828004813b0c04002409b8586000204cc2bd0001025e1588008812b067c002409383360012042c1950009020e0c9800481030644002407f82d6000203ec169000101ee0b2800080ef05840004075817e0012039c0bb000901c605c800480df02dc002406d81620012035c0af000901a6056800480cf0214000406181060002023c081000100ce03f8000806301f4000402f80e20012016c031000100ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1df455244dd8eee2a9226dc9f3155d136610f8a868013002454844d78fe22aaa26ac7a91551134e4f48aae84df09bc555427184e22aaa268c1d70c7d133e3f98aaa89731fb455542f38fd22aaa171c0090b9109fe5578a3908e6115a026c04d0c0a2a92065c2f3019631bc6388c6718ca08c413f80cb18de319463386f684ff2a840a28c4f18aa30fc13f823598461a7c61240cb89720b8c627823505c6313c26784b9019609fc6208c2705be127412682db054e12cc1688bb915a62eea267c2e3189e12e45508c3b187e032c13f4235987230fc11a827e8197308c0658c24899b0a6413a41db83b62a92265c9a10d1a0b1a192c3250656071206dc0df01b60712264caa10ffa19441ac44c7954e06e40c382b4832b2a842ff8194898b26345b6899289872a9c0c0820103f913064e0887911d912fe00485a50b9112f64b88977157d12ce2598bcc85c70b8c62c44a389463c2225dc4a31e0d12e61718c5a849b09345fc449d893a302225bc0a9054608f225acaad109626bc497435d9bfa0d746ff43f59c9a258472743d9800a07221eacd73045e35c21b1cd471a4a34b2175cdfd11f637fa16ec7fb0fd50a76522852f156107ee0fd8aa6845f206414e8aaa845b08bc11681c4855f0fd44b08aac85532abc22f429583aa17b2148caa90f622d6c3d642818e721ea204dc07f01360712139c917122a071a12ac3d907aa2af2128cdfd06c637fa11bc99116e62632005c255096a08dc1398279192e0a0416e82af00160944148829518ee319463c8c2305520bac6128c2318ce31945fa8bf701d21a9455042eb97fa30441758c2518ce301c36142eb983e303460e8c33188e047c62e42af855e30b4175823118850b76175823105ba311c62f800b18f112d60da8cc084ab335466984b51986095466244b584f2324c183830f05f306d465f427985f212d41718c5f04f20b7462444b598ea0b8c62c8c4f18e6319c5798c6485c709e46228c43055209fe1258c2884f3092c1578c2e84970b8c25a84b704f209fc259824a896f09345fd44b5893a302a259cbc90c222f2a258cd7f000e3602257cdb9000a36ea256cdc7110a3722255ce7b139639f2254c4a9155e3b7451d8eda89533b6c28a8edc89472acc782847f1e050b9e792821f1e4d0b9679680091e5d0b761578c3305ce12741488c0e855f0b94157824d05b90abe24e8c0c849b2fd45548bf7055e024455041b5996a06d465a824d15561d8465b41b5954a06d465b42bd9b5a0af455882f71b5512863a087a8893f2a9c102805506d5127660280ab180d126e6fb8e0b1c1a37f46ff8df1163e37a20fbc5f30d6d07ce55381f3010607da24cc9a50bfe21f445b449391fa124a24bc7af155112563a087ae8927240c0e94491955e066c0cb89ec891f063c055823c891b2abc4f78b6513e1122e24287b7072912264968aac890f1e9c55444858f761efc1af448381420722240cd371a721f0c554447f8ae211cc557447d8abe2aca23dc3c7013e0f3223ac23b0ec22aaa239ca67155111be372813708db1bc40e944698a16145c55e44678d7a2a82232c0cd01a20712230c47908ee071222ec50d0a322af222dc9091216074a09bc6e5026e1b8222cc92f1559115e4f58aae88ab1c3c3888abe88a7286c50b8a151432074c384870b157d11467608a1d1d85113e4ba897903a511364ca8b55132d112e4db89bf157d096669b82591a7111263c58787157d00de3c4878f157d009601b802515662a842d585a7134a1a044e088791321111643e81c688873c2c2c78f0c8843200c3f5441b954e0db429b841195f207e21d7ccf11a0d0e364e0899884d724dc55641939542052c0a386b4831b09ac555416d954e07f457d836a82cf28345b38a10807b05b4552403b8e6e1cb201cc6a70d561b92017cb2f09fd00a6777821b1de1009e583826a804b00e401d8037005e00f40148025004e07542088aa7154a2a840018ab3075e26940b3818d0a5a07e20b3caa1154a2a9c1c68ab102ce2be414b81f9155629140ca81430325059e5588ab315422a941c681fd076e0db40c781950286059a208c037154200e4552838d007a26941c943c995560a5c1db419387922acc0b3816303a62114557845e82cf0f2455281671566064c4228aaf08d1059e0e9816702de1d740c481c70c8a2aa2201c87913290fde72683dd1c9d0fce1b9855e87e3388471b43ef9d0e086474443e39e1e0fba0c4cab110ba06241f442fb8a7e0bea0c9c19307c60fa21e1c3c31e310fbe1e18f1687c30f8455643eb942e285455f43e9941e2ac21f1c199033622d20cacaa1100619fc35c41938326065445a42d985b20f8a1f2c8d5119e22e21f1c84f155d059e552877902ce1dda0b7c16f154905b60b681690ee9058e0b18aa482df05bc0b5877487c30ea458983aa87bf2a9c29a836a87a73b042638ec2879f231c46988b8879322dc5b588b4878b25ac55f43c39e26087478a416382c2058c3ba43c1934a0ed21dfc8f7146622e21dec6e1169a1b8a1c9c39315410eee55088030cfe1ada1dcc6870d6d0ede555822504d107f60fe8aa6876b1a041d9c9c113210ebe51c8aaf08bd0e7e0a5816903a50e5647a88f7157d0e4e35b8b4d0d690e3e4318ab0871b2024554438b9a6e093c69c438791ce2dac47243859542200c1c0426d84da2aaa134c2691555) (ReplayFast.packedGroup 6 0x8a42e34211844a084216ac29d09fd057e55682d507ae0eb20aec15f02ba2af2312c5f5052906be0d781c48c4702ac05486e08c4310dc064840c8c3f205440b83ea8c3b04dc372812f0bcd059e0b38ab08c371d7c3ae81c68c3317dc14a461783da0dc230acaad0c9229942b945d18d362a843fe86ef0c9626941ac40db81b6174209cc13902961b9a309caaf14ca212c29b403b8eba00ea2b9caad109615ca304caa10c9a1bbc1ac460783a60d7c42b88ee8c0b2abc26d84ed108a180639f81d2833313b40cc84568be3266c4d183ea8bdb274c4ea81c68bd720f429c45e9837606ac55287fb08ea133a2eec9d30bb9084606a85ce8417082c10883708bcf286450d81d28a9f196c2a745e5907a00022f1c2ab1541178611782970a0d091e1228ae5048d1046553841106d5177e18f80d30b95177641f80008bb700fc06981a90069176611582290389175e40a87f70a0d1756100820506e107660ec8afd03b5174e10082050391174621b840c8b9f0a5c13d81a704e915de2398577155d17360c08253048101265528049040a077a2e5c041037e00d22e4c69309a110a621489af1559171e19783310389171642d85388b6f395c72c83f71c8238947174573955a267c22c45639c56390a2b0ce2b1c79157e7018e188abb0af46f6455b9bb237b2256cdd91be50f561ea84ac896734f46a844b19a7a355a257cd151a5112a668a8d2e86030c0468341b5836a338a251ccc919c5111e0da8cdc8623332466e430385b612c470242db857a12bc6f742bd857a0b6c18183111b450af615e8dda85b70cb416d85631ad10cb618485611aa50c26184855f1a7d0c26184855d1a550c26184855b1a2d0c2618084b31a110c0616e830919e50b760da830119bd0ace0eb801306660aca0dac2ed036a332a156c1bb155606ac0e082dd1549021e0eb80cd0116088c043417b855a05ea032c2ad00c90bf622382fc84bb16dc12e424b849615ca153c24b18aa0a9c2548c6c85db092c176832d18ad00a601484a28ad700a42b545658aca15aa2e1cebf1d99170675f8eca8b7f3af476545bd9d3a3aba2ddce9d1d5916e6735831a8b6b392c72e45ab9c9239722d2ce4b1cb5167e7248e5a8b37388471c45999c4638da2cbcdf91c1d16566fd8e0e8b2737ec7084591861a379215dcd5d057516166af82ba8af734d46a445799a1e3482005c00b19fd15d60058cfc8ae73154176424b8ae6092c6154573984e3102172cf1d05c90c3e78d82e4860f3c7479042f99e363c82065c0cb19cd0b460658ce48017032c0058ce884f30b4466640cb8ae60be41878307019609e464a457385a233422b8c2d1199d0b9678f82e487873c441e144a39e02128a2b5ceff094512ee77e84ba8acf3bec25d40299db200a22b2ced70051127676a849c89573b4c24e43239da20c8a18dce7906350c5673b831487df39d41f784ab1d010fbe1f78e8c896337ac257c2bd1bad0c366d4830c8617369c18543059b4a0c12256cda106050af618884ad095e367c15e8dae895f12bc6de44ad895a372a15dcd6f05750bc66b682f085bf35ac16f43d59ace0b6a188c563062212c46b283d51ae912c62588d828ac7353c2b0cd3b0abf349c2aecd130ab73414259ccef0613336c180c1b5198d0bb663582a6836b12a40da83090602323463482ec836b06d465c44a998a60cb66138c3c849b2eec12642e797720932172c32d05ca0b9c79542e585ca3cca196c32d09520b9c79444a985ca3cc2014c0291dda12a4771402980523bda24ec49d1dd612a4770449d80523bd2191c3231dd212a476f432380523bca18dc31b09563a1218dc3ef1d210c5618a84ab1d050c561f78e8e861b0c3418a82bd1b6d0c562578dc4861b12b46e9430b86160c3415e8db4861b12bc6e1430b895a3742182c30506160af46d9430b895e3702182c4ad1b9d0c0e1818305057a36c2182c4af1b7d0c0e2568dcc85770aec18183d51af90c0e2588d8a85e30c8c17883d51af50bc62588d8885bf0c6c16f83d51af10b7e2588d8685b70c5416d83d51aed0b6e2588d8485a30b4418680cb19220c12168c1b519790a9e153830b06060bc464742a7836a32ea126c2df093a093416d82a705a212ca2acc745155111c6300804d1541118e2388ab108c6275c55745559dca0a7477340018002220442e88348a9f075c321863e8a97075c06180a3010d0796559845e8077079401d445583ae029c0434453942a285c22a84528a93075c0458375010d0b0600282c08a8f11ac55945458d421e5c15f40c183d203022a1c7ad155115063d58aa88a7f1ec4554453b8efe2a921d2c3a5155914e600088348437086c52b453793da2aba297ca0b156114ae5098ab08a532834558421d843a29ea291c00510e9147e5048ab08a3b2844558421f843e170208bc1171541144e35b8aa08a1f1ad455045098d722a82283c7ef155514163f58aaa8a0707a433d450192622ab227ec21913a10e8e1d18aac874f0e9c55643a987522ab21d6c3ad15590eae1d58aac89f707b43ad44f983ae021a088c1111541046608c8aa0806b075401a41f983f22a9a189c005062507d60fa8aa683c7078c55241dd83ba2a9203cc00300f107660ec8aa483bf077c55241e183c22a9227ac1e50e590ade00382b689df27bc55744ed93e22aba271c77b154913863ba8aa489bf))) (q (ReplayFast.packedGroup 6 0x267c3e347dd9bfa2c7c6ff47d392320dcc55647c786e62ab23b0c761088b21fc22247b5954e06ec3c445af8b5e2a0455547b193821b822bbc5771551045e08b8aa08e4f34b46a04675954a17fc3934145954230ec0a244598e9619d21c5c4591559096612c838b15791ebe48d891d038d1eb655088090f4d1eae2f982948f4f2a844d285ff0a111e864d0898e8e8734dc3988d3882eb05d43a18aa48f27029427c40c3818603140e247918e963aa23c5c0a90efd1e2629a82b48f0f1ffc51a84d88ef31de42f3478396220ea23bfc3cd162a0f2a3becaad075a2b6c1d344219556186c2104777817e02ec3bb8aaa8eeb1dd4557477b81520f322f1c7fd0ca2144a048c0910bc51d9e552851b0ecd1de600181c88eef1fec30d85048eeb14dc5ac84da8ed325e42f3800307ce07223b3c04b03b51d9642f85388ec72a9c0fc8ad503f51d8634689a5131d1d6e2ac86368eb321f42f54385954217fc1c24757954a05d40ef45598ff620040ee417582ea1564557469585d6381a323c6950c8d1d5621f80a9078d11b6377846c8ea721e44d289908dab2a942888aaf0e8228f426e4683814e152233bcab308bd19c6550868306b1051611882ed028a313a2aac6970ebe183c30c427f955e20f413f43a3955a0e8c59083a48853270434d898c85cf0b9c2aa86d485cf2abc2aa8ebb0b861ca433842b98aaa10a41738e0d1c3e381c33b4279857233645538aa5198a1adc13c8ce119e916e62aa86708ae310a42dc43238aaa0c8a1f7c42907dd0f5615c8570857b1aac1ea424d85721aac12682bd1be50c16355830486130ae412683091aad0c2e355830a8b231aac2c842d185720b423a8c2b904f106d612682b90369032e15c80ca85b70ae4355824d05b5157612682b90d561572181c24d05721aac1818e18888f093415c8446865b0ae4126832c8e9f093415c83091aa10c0615c824d06010b7615c824d05b90bb615c824d05d908c615c824d046115e600585788acb15542b240298aaa00a22b5c5550ad512762aa849c8957155425545bd85ce16f22ddc2e70b750c562148314863710a4736831a8e9b0b9c74c474b85ce3a6a342c6850d12071a16cc84d05b22ab23a4c3630e8b344468c47318f821ef40e9438f9562074c2f3885707d10bde552827b0362076a08cc2f7071d045e08c8ad1022d088e42e82228e5f07d458181fc88b3268422c409181222aa2396cc670dee3192362caad1c4e0fdc362472b955606ec138c29704e11ca67638ec908a23acc75a472790121372392c24d05723364180472393762662390cceb0d6e1e2455243d38aaa3aec1e985c30ad612ac38fc3c30ace0f8c38e471b9562059c43083eb1486147a35ec87710f6071a2bac7fb1551002e15c85750d7a335c356871b00151af6168800a8d5b1adc66142e788c63a5215ccc8905ce322464586ad05722aa2356c17515490b9e55785591915093612686bd1542180c17346ab8d561ab455644299ce239bc21489b515411c7679182e48e3709e40654719955a193c4bc848880a7014c0128034883f107c2138abc8d7310ac206415f8d72057c0e4414598ce05146324717882e103234cc6950d32071a02dc05b0e2b00fc01a4713934e105c4ca411382260424370419b955e074c3028845033622fa155c2ab0ca20eaa32ccaa10de217ec32c8711968a142237ac6f30dea2afa32cc65915411166328845887c30aac32883e08e1f074c306846e80a3009402880348e1b10cc4e5835f0d4a181a380caaf155203c407c873f0c0a05c424b46ff9476145628a8aae82d313540b485428df3010c01a46779c3a38d472286768db30d7c0e98845117d0d861b081c88cf72aac14b867a8dab3aec2e1867107a73b1c76483d31d623ad2369c8370a711b3e675821719d91b3666c83108d8b38bc7208e52854f2aa42a08b570a85092e1af88ee8463092c11882a68d87023c2e946bf80060dc234ec27b0d3a2aa235ec2e7009a093235dcceb0f0a33b235ccaad011e0f6c1f046b799d6082467643ed9c9a0fb472744df954a1cec3c284de8d6b3a9475a46b384362afa227ce4d089e393a0a4c26b02921162111c83b0a710886110822303891ab66cd82d91b3910a673784291ce11aae6cd884d1b391aa669b87bd1a711a9e39784f48d4b272c1b3860c8cef16d42db85b91cce16ec18a86768d471cfc50d84d28d3b1d04552469186e20eaa0adc85d07d105566338c6502aa056c0e4416b82d6125a347ce451cad19ee0dd82688cf301742ed43b785320eda093c4dd024e137a33bc5bf1d3619c433acea90ce73ae476342af855e0722338c56509560f0c2b382f907c60c3a337cd191a5919b63c684e08cd7193c49c4669954217ec45c8639025e2d1423346678c8a1342332c45702d6136a137caab04d22bfc1374663909622dc09488be8cb317ec37884668caf1bbc32f86e68cab2ab44258a6508b1194e2ff8a39116d191e33084d08c7f2a844d685ff0c7d190e378839e8c7f2a8432888090a2515de5348577155918f6556864f0ae518ee44d88a509b518e609781290a1118de26a8147092d18d655086ef0c960d62319caaf0bce181225acaad14ca12d2318c0cf01a60712317c29d09fd18b64ce89a907d518ae14e853511c9000642080008c532abc27685e7024a04b4270424184822be412146278456) (q (ReplayFast.packedGroup 6 0x20fe4d085128b8b20fc2e246558ca219524acc257039103de07d80f687cf39341f38e4e80132724004470f81ea1c3a07bc0f703b5255e557884908e11bae5a586ea925f24bc0e949538aba157a345c68b0bea144a24dc35f0935244e4758b4311dd209630187568c4b183c312438b907e0e2a392c3f71c49159e2b383e288b3268448684438d0226f44ca437786ee110c22c42bb86ee110c15d471d88861c72173c44305cd0f4e22183d285730ddc22182b8846b244c11a87248b73110c2dc455f86ee157a126c913046a20941264309846a244c184459b86ee166a1f8c37707e106d611a81b48abb08d4489855c888f08d4223432d846a244c196474f846a244c3a74301846a244c18042dd846a0b72118c23504610ebe48983ae8af3244c2bc400b9226002c6878d228787110c1e143e388860f8a4a7c3771c3924de4898d0c926b244c685493386ee387a498c9ad0c06144a32ac9ad0ca924be42b8607168623aa245c9c70c1e23921b4c48b06d20e52496c67f08da1b02495c67f138e195c387430382ca05c41f442db92260ddc11a82db0abe1f74181471f888615ac38f4929922608d422383af0d5a0c02258c4b105bd248e4e0882c924310f417147dd8fba37a21b1cd3306c508361cf89188417082c106825492330d6459f835082d705c40b5439f89aa0e7c2a149139a02089c68147499a4a34c43a4488995660e0c2c48ab31111242e3c88eb89107220444181c692132acc22f4905820203d42f38aaf08bd11c65578a1909b506be0d981ae86eb12cc15e404f88e2013c5524087814e0dd4043490395560a643e3826e92031a2c4d2887f132123565578a190ee91b864de894f0dc1233669b82531a71031e14c81b104f6031c2d48274919305d429b48c58dfe13fa29cc1c70f5e14e234bc589096d0bb611a8c4f0e5a0b720a2c23505da0512297cd1b1a5a14ba113c2270d2e2aaa458c09106b10fce2c483f2915f202c6fa48ab955a26b43288488912b35343f18d4a91132cc423e48758f2a1e5c0e34501955a12245b9850090e716a443542ed85da1cb2438c5f510fe269445e486f955a267c135486d83ae071a435c1b110d3146c27f475591162234289451d87d22da428e458d8d16189217ac2f50b1a1d52433c11911d5219616f8d411aa91aae0ba81da85e30e9403883ac85bf209416f42bb904a15ec69982bb1a8a16446ac859705e20fc4405859f1bea1d3470585bf1c3e1aac2dc42bd904a0af2431c82505e11616412858490ab209415d42db904a0b6a2aec8250ab90c0e4128302909f2ab40e4837105a60eaa426c681134a2662423c73f08d92106398824690770f341e589cb023223ba06fc0df00b200d2361c3ad07520b4c36148378ad215b43a5421f8ada087a418caab0b5220c2030c04700c208f22ccc41306de103224dc3670c1a181a22ccddd1bee126c2c98e1f0b3238cc2cf8e450e9a395c2df880108b216e217bcaa500960bda41ac67f0ffa1fd2419c731155120c6555872b15d219ea3c6cceb0f1a33b2354c6a9155120be6fe89051bfd14be6a18d11095d134e37f851109a5147e558851f16ee14ba416c99f10f211321b0c9bd105909466fe8dff04a20d82416c699038e21fc4ca417582ea2aa2042c2990486021411e482b8cc21b82414c9bb080506f655581bd0791116e6fe845b1bfd209e0548437078d20966b182871ac1032e0658cd919c10dde70a8e1306ee246455642bf8d0e0afa411caaf0e82212c410c4d310372ddc22b4703825a074a04fc6fd0e06074a04ec09d013e0eaa02dc1b300b51e86557853716c613b23cccaa703560ad234bc79915511a4e3498697038d1d2e103820315791aae7198ec71c8a3ae472b88010f21187e66284a3154a33d467b86b719ae0c42136caab01aa09ec013caab004e09b230ec2730f410ede1db8aaa87eb394c72a83f51c7615821e2c9630789085641e8652841b083410a8370843b296c10e457b8af6349469846178a12050c28941a588ae069427744738c662abc2f3847316b6299427782c3109e074c30b83ac8b7b187c30e45bb955e0fac55f8a5b0a6d15c62b885bc86370c6c2de4305863616ea16fc2df06090b461688cf88197032c67d45bd8e9616f2186c74b1d550c2e18586ab061a379a407c30b1bc5202e1858de0862b39a418a47f181ca1fc2143c80b1552203c1438aa090172a944058aa88fdf03c43f7472f935a206a36ac51b0da9016e062805a844721dc11146a588661a92379c67f102a1bcc372400193a60002108c5ad0421175e2eb8aaa8b931e5c32485c88bcb274c2f245cb8642172a159c00d05651c5602c87148c8f2474323465b8e5e2a9a320c7950e6a1d7427a45dd8f2e196c32085c888ff24542ee42698b5e11fc23e423b844e08ec3f082688e431c8467644a387aa128a40fcab308c1117613b845c903b11a427f481b8ca2204a40cc5fb1179204e4258a65127120362358ab0900f1eec55f48019cce0c523f7c7ef155d1fce02e80348fe3039c0e247ef8bce1cfc29b47ed8e7213d23f5cab11432216429447e9956616b423e47e7845e09ba21dc43b08191f1e06c80dd03891d362b885ba8e2b03140d4871485970b6416547299ca60fbe3a68e6307dd00de675803719d91c765578e9f1d4a3aec2e1856507861c741f185670e5212aa163c7d3058e) (ReplayFast.packedGroup 6 0x29de3fd88750a0929d64cf8445132929ce68c8a718e4e26a2366c4a30d9a24d2353c7470d4d29be0df81c4837306e40e24a6988661032352c8f90d49299e53287390ca21ff43d44a638a0a2d4426b4a5d8ffa295e346850494ab35044314a139016284a529cdf510f5294655085fb0de2142243dce3b10f5288e5508689144529162f38536904f2a844d68826939f17ec28448ab96e222aa4b6ce0b0b3522de0a283b5187521ee6ea82eb1bba382c2cd82b890cf212c45b48439096230225ac28704f612d434548278d1609ca3e2cde905d625b2397cb5509ad18f618f8968860f0e6438c42e5860e0b922a9c0a5155e117a25ac651154112165228aa8887721dc43d8a2a84db349416f424b90c60c2a089c11910c2209a052c84b053a13c4552899f154e14d42968ab110f21794397846308be09b425a8aa914ca1fbc089829d0a6a13cc25a884b0a5a2ac4532846308be1fbc12583830b12267c21d80a9086e029442183cc82271a6c4e08a491332193c3e2881310ea1f7c3e7814102261212125c879133e26ec430866b049512d64cf887904da20b44e040a5870611dc23c863110f210dc38a862112d21c5c23084b50c7a029404881d306be13e445e85530236219c4e74a4f8e2a11821c6c69b07191f165328879133e18f4327843b102605340a0814f0d36270437385430f8a2662524c35f0c0e18341b3472f954e14d443c852d15622a940d5899f10960a742788aa114922aa4532872f0d02118c23b847908be1fbc52684c90bc605342fd835f125d293655587f10791292e5178a1509b529265508879133e257221dc379082e188427940c9819210ea523ca6b043928a64078df484a3094422d454b8456152a136caab036209ec013826d1451291632887fd02d10a16142821e92bf11dc23c8461018602941594793866e1e4a335c95f0cd528fe1f58abf145e13ba51dc5ed0eb2071a512c3051449193655089f90c9928ce1f8893713e528b62f387390f411dee2c4877a94531a7c5144a2b838e17b439c845692bb1a044ae4a29938226524e6c9c106cd13d62c4822913990c3e39984f485f30be41874a278eae1352512c31513e113363e384cc93d31f1c4f4409f98ce027c6324a23954226b42fa85e294430c5c21d428195521e543fe8280943f08c41884a139bea28467058936941f028c27c42719556069c138415d98ce0574632482f93a2253c417855b0e860dd2506c81301560f743bf4a0b9baa19f2499c9bb10591b0e7238e568cfb12b417589d089f71cfc27d4625955a109436140d78176035a2c2c87b0cfa1892185c5850615215642a830a8b2316142c843c390aa1642183c3c3060d0be61e182f88b3724cc2cd4a09926638d249bc9331c650b4616889368197032c49b48639ab6218a49accf7126908361068aa090771dfc41d490f88c22aca421c8431559171648785c48d171a2c55040c7844a031a498c9311541280e22f8ab287e70fcc55947ef81f21fba144c2870511195632a8aac928b2464550458d90fe163228ec51d1561155643d855480c71844031417782ea05da392c7250d8904fe022813f040a015403c42bd928a0af225ac4170969094e4cf872282ab319c632825302a9280655089ad0bc617d443a49ff9562286c3a3851c93fb114c27e83ea8c9b2a8422985e70c9a24624fdcab10a3a14ac537848e8e9f1d3c15e49f9900a1fe41f54965847a01b412248499a4a14ba184c3530bce21240e942df86120b7a2f1c5e315411bae08a81c688df11b4375846e890334dc69c848112c927ce2cf8e450e9a395c40089f19d622ac45578e9f08a219ca4f7c3530e5d27b61d784a893d72aac14c822504dd2516688874e9287250c4a2851e90932164424852283c3078456881de84f309e449a461f8c3e24d24a7ce09129d21be32a8b290e5d210e421897510dd0d6e2158abc81af035c1ad49e9853e09d2128c1ed04a1279637a8918896712cc15e495981161e4a129c005013d03de129895880fb2ac450c88570a5501ee318807d00f603da4f1c6010919026e55988890456026a4cbc10501ea04041c745c39a6e34e43a1825704a60f621e9ceb907a6170c7528ea108a2265a4bbc20312ed278613b82748967270c25949df844a0fca092c1250a251a1e6628aa5154e336435b86868d2b1a544a749dd807e2a824edcdf113a1273e21b89ce857337a417582b887a30dbc12a83d093b3356443149d799ea24d24e8ce07129d0b1616285e68d0f0c441d7461d80da01d43bf435b8d0e1872189c35b0625273e05283c6939b061c25b49c9875e346a4e2c47b078e0b3e08c82ce93870ebc25744bb86de120e1b8848287c712ec1f149b79bbe37c24d8ce07129e38ba4d7c5e707d10ae66f882b889070f441e682e9090526a66aa82de810b02a404249979d8e12ac38f432d865a0af2339c5bf0f2219cc2dc49798bf622e2392ce311c820fd43928e5292ef0a0c0ee497180b203142e546938d26071c242c60f05290da6242836892df29ac29545c98ff62aa22afc1c70abb19842e442db8aba0b6c2af835d1ba925b62ad855e8df71bec27e496b9566117a250caa914ca1282429cd3704ae34e2369c8530da525a61c184190c41259e306863911cd25963dc8abe92c7212c2444961844e0894282495d93822652092c12506b10a063288a650501)))) (q (q (ReplayFast.packedGroup 6 0x18620a9c9ad0bfe28e442140d795421a344d680d71146178c55440d79566117c47a88f9154220143468aaf1096035c53e864d02a6136c5328aa882a72abc4ea815314462aa20a9c2731245035e5578aa110f2035c0a985ed14462aa20a9c8f5155e2a84402868d11f2136432684cb109623dc43c81a50ff2136c52c8925072a2514413817f02a2054c3fa48058d1a29fc4df87528ff31fe440288f5155e212c4fc88250729070e552861b09b906964258aa1135a069422b848d14be19340e185eb089629fc4c844d9935a297c51a880509b1209652c84da90470c7c43441ff8546017c0ff481b917622fa2c0c43505c515f62be85808f8b08a411583248ed3040407c809e8ec717fc40186c08d470d7c1b3418d850e1ff40c642d185a233ac0658751198a330c5828cec8d331e5453346798aa22bb22f5ca3f155d10ee21d8aae80af015c5534355888a1a6218bc31706a915765158aae85bf0c0416f454b92322a82180c30115a912d60dc881a89130c045714427933e12d2087c10f154d102e4e985ea8813274c3b24407864e2a62200ca571555094e486825287a329745554285884e0a121d0ca4b155d0d6e3518aae85e70bcc555432986fa152a17fc3290cf10abe5318aaa80b70cac02d409b92221572038c2af1c9901961ad83d08033007400c86ce803f008c00f86ce80c7205c565404586ea1f1200dcaa70812102c197833116360c9c198832f154e1004204840708162214559809b0b12189c23184f709d613cc230846b155e11f405384f9156215dc588809100c6006400d8aa9104a1a0c5568573133e208c425890d154a12241e68205008a1da458c40639566162423e8aa9014e13e404881d7155e162458b80910aee2ac45578aa7133e208c42583a1154a12242b9893f00e211ec4e281c90ba60bfc0c08763082201940314b17955a1a0c55089a50ffa1a2c0e38875162d2c6e55582210cf52c663ab87a0904b000c5578aa1070a17444d287fd154a179c1c98205104a1e8258bc73906692c562ee81c696270e541b345e18d361782588c5eb08fe246c556839707992c3e1ca844b06cd096e398825a961b39144e88a2483b3076455247338e661e8257dcafb1559289674f8a24961728c437a4a7794ee2aaa584c5e709dd289671d85b70d8a28923d3caaf154228e416187a70e7a11b24a3caab0c3629da3cfc46d128d140e1b485028f3b1e7c3ce89448dd705643754b07882a103c3a5406980de01a411f4b0391460d7c44e861687db0b641d242af9c9e0fb4157420f98762a8462783af046a33ac67686bb041e05524a3c94712921ba2580c46d03a6197c3744aff83562a9257dc2cd07492bde2bb84968e6b2a9439a8674956f19640e948bb967e22ea109c20304260ac210bc1c90ba6085c1584057882207ec02b8ab695eb1a6c4e0823685e712e45af82f295e72a2c0facafd03e90d663fe850906b217ec32585e695e30f6c1d44aef831e0ad2576caa90aee153424387c10485152e045854a95d72a045554ae9910a2572573ce470b6a1d342df856505ca159c2558a3d9d8e3ae43c8880110230fdc72b44a189422aa228ac1ab09fd005e00b8011066e16241e344e3947a1452224caa50bf2138c26e881108910d8605f80bb017a0d823b2c83d0ec92b9655089a50cb1046608c886107952b8e56a89a895c3272c4dd83cc95bf39541f74add830207ec04a82468aeb02442ba84d495b717543124aa3864a2a8a087c20115b50436086810f03b92b6e0c081fa95b3198c0e941178116045a4acc0c30e2a25640e24ac5954e06ac29a8ac482d718dc0b581d295372a9c29a805f153501c6038806907992ad655381a715691e0e5568783074d2a261ea8aa719b233845444ad7954219444d08358841f083c5534699838e1a6430c49398ca226b449c4ad5828a0f5467089d7109125de4bb8aa495a73b1c2b5c4ab0ad52b462ff8a390f01032620b80c889a31e5c26842c58bce0b1430686e4959f06ac293850d8a1a13fa566c52709fd294e6f4880f14a5206647c881883c3221445e41db9a4a1d3a083c1e11549040e081810703b50ae671d82b8903707142e380de8e3f37543e2456b8ad61c7c2b38a8105f1185655689170c2917ae42e85ea8d9f33ac6768aa70d9e206a25bc181096d036e1b780da9597205455f4ac986e21df2563c3cd13962392562c20500ae1042561c861138e2392560caa91566117c2358ab1152b2a54557450f954226b42ff850e84a721e412945b1837616c255dc445109924ce48689329573137c1b544398872160c25f4a579006295a545c22f15150316062803486ab10641aa80c8801329b40044ab78302072255ac74b03f52a8e02d81c4953f243426244a18c92128254ec6bb0f1a074a54dc2a3098d2a66442899f08992a5e633870518c92a565328822952719442504823955e28e441145b18b6213fa490c58b12412a46372813705891b8e3748b510dc51c1e2578235075e319c6328707006d206e10781c889a7206c269472f83761cbc2f44a8f8c62106420644c5937a1a6c2624a8d88ea00ba2afc3390abd06e60df81b89517063c15a424983020922544c6cd150f1ab44eb4a859d9e12aa541c2c303a51cf6557873d143613ba50ac4450ca516062c08abc858b285450b82c494f716044904869835621a253cca651455) (q (ReplayFast.packedGroup 6 0x1a7c1328a4b01ae050a0a9c0f10e1d035e5578aa101ae21e40a985f31551050e34f8267149600ac71d84b1156611e423b84650fe2397c550846b1d623b3c557845108c63a7c0a18ab300561a7c1328267149638ec258847908ee11943f8846b08c62aa4627823107aa032c0058a891a3e15ec4948d1b06c62ab4424886306160fdc7138aa10e5a30e472f8ef919b22a9c76787fd0ea61f8c3f2858506ee14d418c850f09fe2a942ff86d486ef14a44078619154a331435b8d1104d9050e6ea8753134a21e41bb87e30fca25741c285ff1472085409a81430d25186655087fd155e1d041c28a390f4e191441e8143038d0dde627823107aa032c5448d1f1252346c1b1800b0af6164455683f71c4e2a843968c391df233645538aa5198a1adc424886310160ddc688826c8be72a844d08aaf0ffa1744328865914ca179c49887a1108e1aaa2f7ce271c7637541758ddd1c1637c449b8b0c8b1b11b415845299d3e37a41758df50b2e28ca0cac8a111dd050e55089a5155e0e1430d8803032a1cdc0a1821314a22a0a287c535063221a2258c0dd01b2118455944a588c60a74252852a894f118c0c784a70a510c4e1b882d3062511be2358ab283b305d40ec430f8c1a1862158c7fd147d098e4d2882884c312c45524245824623ba10bcaa50bfe1382109c747061d068610487851549067e3168638819b071c22288a28173330c0e88cc4805700ac55440b38c220a7415a40af89b62d6c277409593222dd44c7402b80562acc3cb87950fc61a7c23c84770fe2119455089bd0059019e3a08780805b2694287402b80562a8406880cd08c22aca015c69f120e00ac3f289bd0ea500ae559847908ee1f1c367846508d6241c016846314962abc13382650d3e019c4d2802a80cf1fb404a80af137a1f6c32b8a7f14fa2ac43fe8aaf12fa1ebc4c2806715620a74162851c80cf13fc03386ff0cd217d42f388470a1222e428e8a5b033e1bd2057cab1155e02bc4d28360815f071c42f8758812b2abc3f686cf137a2aec48087ae80cf13fc43586d50be62a92015c47908ee1f1c36789bd08ca11ac558818f120e00b43fe84631496099c13282610d3e18d4033847908ee11943fe869f0f8e18d44de846b1562063c016846314962abc133826504c6098439c8747012a1f4c48680b3015e18d42358ab108c61844015846100c2163c109852b15ca179a057c7b510c2259c2f3852b0b1e11f42bb87a0812b11ac558874714962abc39c847908ee1f1c23287fd0d3e18d44de818f120e118c132826304c2264c3ed8a7d14fe025414e8a5f00560d242304067842e0a744fb84ff056a1844015846100ce00c4030854d0b0615fc05787db088a2642057c6ff053a2abc41a86e514fa29fc3788443108e2d6c52d84ef0dea0b640d083a7074a0ac405c80af1569085e23c847708ca1ff434f87c70c6a11ac558818f08c6292c5578261048a1844015846100c2163c10b852b10be16340e3424588f211dc23287fd0d3e18d44de846b1562292c5578261048a21845584245848a179c3da8966848b11ac558846314962abc130852b0b1e018423081d50f5e28ea10bc9bd143628642f3846d08de14243ed85ef0f5e264a109c8590f3d02ce557846b15622a9c39c818f08c60a744fb84ff14be07ec37f80b30056084c27684ef08c215dc16c803100c20e9c1d285830afe02bc05c8abc812b2a9c5588861058a24ac29589fb000a163c53586e7077a08f412286f50c2201b432d85d3012a2a94518821692933444136490781ce03942308ab2908f1bfc3194443955e29944ab8847091900b6016846b156500b6016844301b21184559444389e600b42318a4b04ca098434f8a5d1566118406689bd1562221455789a50ba22b9422189910bce1f943ed8a7d14fe241c3088a5f0b0a1eba483c9bd155e163437283bd0f5e24f44a487ed0e721d1c3d0846f14b60b0448386f494bf2bbc3f64a5d805a03942308ab29467382c51944bb886612ea1ddc5ff07752966466815487b323341ec874294af2ab41b887829497117c5594a3f8c96251251ec64b03a528ae552861b0ceb28e43a0867493f3227c44e84dc93df191428940578416015a39acaa50eba1cd2367c6450c8d0ece43c83b2896317fc26e42df846a344425781450d9a212455484b105be214c3a180050d9d27164308a6d148614aa494ccd9154e2a8461c872d1251128655487fb094126fe05d80bd02cb220c4dd88e482c305840b24925955a15bc0af4919955a023c578491196c622e20b2c165092d23de56d81dc916f1d040e1485b828a22dc4d28c3a8eeb1f744e846f99a4a34b221cc853087110a6442831f0851172675c85c115a514c6472819f11d9143e2228990836706cc19086f8826f1a6c4e0813689c72a8431f88090ca22d3428744d389c6134a21cc743000623340e442af817611140bf40eb853614c421c40e981d603a41d240739556089c2e482ae80d701ac039823e816f071c42d8538816b025c05a80b71579145626d87750dfe145455248bb938221e442648a38f5e102219cc33913dd12fe19887148883110425f484381220a42412cb6311791fe634f8ab30b5208942e786811541193629385331579186647c83668b733b3c23589f089b3319c37b8c64899738bc72385b50e9a16fc51e85b8834b0fdc729417f8ebe) (ReplayFast.packedGroup 6 0x2a9a204c835154d09c61388aaa827b0dbc09e42b185622a82150c2a108810ebe530878680e7089403942af817a0aba1c4cab30b1208ac1c486d486af0a741ab412b8c2208bc09586e48627119c55043118daa2aca10fc423043d0ba6174831284272754109424b938a2ac2107c877081504160788104805b00b466c82d0805b083c0168d4b0496344468c424b93ba347c42a836313b1083e13c8aa71566083c4b8846b15622acc107824b155a2a5422f424b95660ca4230420f989e08c4544402d805a270406b402d954e2acc22f831119860ebc62782310d9a00b43a880cb154a1f243f28aaf0e8228e4130824b19b2083a125c9dd141e212412543af86222a944b883af1566117a1d7cab30a8e2ac454a8aad0652207a188caa7156600b45408225034e09ec14b8274805b2a9c20c802d156608942d484090b9d00b60168c3b028a0f540658cc30d9a347c4ee8aa519b20c446928749049614bc1d783d91a8234b46888d18871b21e44cf8273071910660168c3b028a2a246a5802d187605141ea80cb13ba347c42a874913b110264e080d6805b00b434689a5076503563d784c4805b2a9c06a802d154a0844559418b8e82179c4258a6513e903560168ab30b520c7c20c80d508be11ac5588a95155a0de42068aaf1472118c33f85ff134a2a9c0dd887911761a94204818b010e1914230876300a21bbc2394409955e28e43a082c30bfe1ff40c284290e7a10241af442990fa2302204c64b12590e4643e891b0811062e10888b6826b21e4391402d8d1a2acc0168d4b026a3364168413593ba2962016c2790ffa2a241188c4f085204d4282818b0f2a1b7c310802c831712e430d818b0722216a282c1350ffa1414283875d0dbe0e440164429951208c462787fd0c7a1e5c3ca87610852169c4b4463d8a0e18f436b86668c7b1ff4282850714621d7436f8aba8c43169c31e439188320e4418f85a70c4104d63fe8797026a141c36589a50ec51dde3448776916f2a943fd88b694bb270406b420f987605141074a3399b20b4413c89dd1a96215451989d88eeb15ec3ba49fb93f6276252cc85514662762525c9d910a91dd63ba88549467347c3a44a31989e08c45444a1984620f52507cd1f1a360d8a4fdc9fb1a890f6642980190f1a0f624fdcd251a6127760058d1f0af5276e5608afe932737a46f88694931f26943468094835f146c0d74979839a1042454c395157e2904477488d954e08bc0c78af28d572234454844c896f0d7c412802285c714cc17143f58ac60fd209ec4170d5501b61ca844b11dd015605482a3096e01b409e80550391259e442831f1329258e5328962929f38ec36249299d3e1e4417383ef1cbe169c23589f0920f11ac55948c1934a17fc46044d789ae2d54267474f86ea1d3c480c6a914b106967138aad0ac606923adcaa90eae1d6a2e2cb630fdd045e5508631022d088e4e985c50316088a451c30b04c9091612288e48c2f2a842ff861690d711d427f47ff8d6e2a9a3f4caa90a8213543ff83688fa71f4c559401395660e0c3f4400f801e004c55984608ab727444a787dd0ab50a96152824290a30cbc2e3863101161152291c8450a4625d41ee8aac907f20f40e3473394361cca173ce9f1d4a1c7454082e68807270420148399542192c1c2483580be0f7a388caa10d1a178a233c71108cd20be55787390c251fde19484608f6b2a9405f80bb147217dc0e1478985f216cc1724105820a20ca2e4caa700be1ed224acaa910121252292c5570aa21e0a110c221141d07d60fa82b48013290c40b8a7f001114363c885c882773ae456940758a4a1432037c07500de0eaa02ac055027506be0d784fe8eeb1d244ec47458ff61ff44ee8aa48e2b169c2d789928dab11f459946878a1e2cca30fc1ab0f110d5e3088357070d165618f8ae88b2723343a180030a7b16242c942438a7a29ea036c0a100da090a2c9c3730905148656e8aa684fb035c4e0421f84fa1684290821e85e3164c2ca87dd1be90bbe1b987d30ca9005e21f80a905de005a15dc145062106a65018aae821b1fdc25e40998e8a0aea03fc68d13761d4a011c35f12f21b62008c07f0aae154404c877504f2187c36a86870462313c0a28c3b18722a945538715110a00fc0d4801103aa00344d2845f096a13ac557895d00460a0413940238efa2ab455280230baa04341784821955a09cc32a4023804600745648aac8fb32abc4228a19015d1e9e69282251a22352c539479f903223e42fd891085e32a9417883a50ba6042c0ee47858f5e098a3bac4770bb11b9e22983588c3f089455540998132313c118861f0d0e1b5204cc0990bb22a9413c86d50d0e051461c8aa70e2a01640d482250546344468c84f30dcd1cde67089d68dcf0ad46a589a91a4a08cc373472784e620b2387c9d9044a352a373cd370e4d02be0578aae8dab21244d482251a951aae00d86208627008c00e831284e3089413841138706044a349c83f15410a3e147829b157918664108aae8be71f643ed898c84d72ab4486826a896312b4258453990a220e429c45859a623512294cde905d6276a258c775105d01b6036807507990dde55786150ab9099e39f838e82a703bc0a942659baa202c294425f902a1b9a107c311041d050e32886c081af035c558846b1565035e2318ab308f211dc3f8846504be))) (q (ReplayFast.packedGroup 6 0x1be619a81750ed6041c4a286c68bd70a0c1a886c6843f06ac117861106d60a740b6865b031e08b428d8aad0d1a1ff41e8821f012217ac19a86bf08c6265a2f5c5a9155a25841f9421f845a08bc308865b031e06ac0b68ab107a216a4556821f06d6149c299829d000e1a343fe88c10df215dc3f6864b0f46118c421825504ee08bc3fe8611132e17ac46c80d712c209d2421c2ab05b21fbc1c7860c8fdb2ab42bb851b066a05a40ba8741020e251408e814b071e118a37cc3d1155a16a434687fd098d1afe0ba874116b6041c4a2839f823a0e7a2f5c22f07d205ac26186be89fb27543f644c792c20fca22dc9d5007508b63fe8aaf036e2302003cab3000e08b43fe81b708be2abc556868d045e18440d581350baa0ea42bb89a50ffa0a443258645092e1cfc39c8445096d0f7e0d583de826b196c0b6836b031e2ac414e813510c20f764a6851e845b2acc3fe8aad07ba175434684c705ae2abc42185770356001c3088291092e191439c822d022a1ebc0e3845b00022ac2116caad07ba175434684c705ae2abc1e8822c88b708bc1bd43dd800e2acc0d5822f0c220f7c4dd816d156221841b5829d0cb6063c34687fd07ba147c4a689550986199c27e81150bda14744cb8a1b08b513f61e8822c88b70a44048864b03a6000c1228a57110615dc0a8849687bb2abc22f4007800e2aca0dbc9a50d1a024436086c6800f001c49a8aad0ffa25ac55783dd0baa06da1eec007126a06b4117861102da2ac43fe88d4836f269414880910c9619141d48577092e054439f8445096d001e30887fd045e1a3449a87d7126e2ac44a48ab31666117c2318d4b1c7634e455683f71c4e3364688829105a202443258007040a08042ea884f14ae131c29285770a9a0b6424a87ef1df209e451987491a32276437c886505e20fc42cf81b703ce25920dbcaad07ee389c343845b1d3e38ec6f48a291422391472b830510bd001e308822f126a1a3449b89490ffa0a44322864b01222acc22f84630a3606b41b585330a4e25a411786110cb6063c1ef836b053a1ff414886450c960244558851b155a1a341ee800707460b640db849714b629844d28817102a1b1c36d839509fa17aa4b4c4c7075206dc57b485f9046217a0dbc73f036d258e2c480a106be20ea0dbc175022a2ac42f686110cb60f7c1b5818f053a0e3c08e876b02a2041c0e388830a1200044bd877c800f045455882910c8a17b432585770ada125c24a825502ea054439f8007020e071c441838f10ba047412283e90a1206dc3164949955e117c5594937835a08bc1bd493587a2069c49a8ab1045e18441bd484390860ea249acab307a224d41e8845f045a2aba49ac1a70ffa235622f8aaf0522192c04889a508c62ab4117861110f212dc078873f092e15dc1d283a905b2175445e865b06da231c0c788b6845b1ff4308847908ee0a4404888d5036608b422a81c491ab035c36d48c1955a0b5c2b783a4917f37a476785ee90bf217c2dc44c78ffa0e9c15585770a850a9e6a6827d1a9507665548a6505220a9c0ec854080c32a9c26382b500c229ba0fbc0bd017e07da45dca1919b233823cdcd390f362aa245bc45f08d626bc55748ab86f2104c510485f9cbe20022b1cd2d1091143672285a51cae1d34400850c8107158c0418e59062a0c14286477d90ba09123accd4b154e2a9435b827913921be442443a7875a1df41d38aa1012226d43fe85128daf3754256867d0dae132a0a1c7fd028516360e387af10be1d62189c9a5128a0c4c2fa87af0c8a28ea1c9c58d154100ce5508091006606341c94135934a04d21fac37507b20af2041c3f503490206041808103bd21ae599886a8b172b0417f8aa48543162c15046439542150c26a8643128921de0e08aa690c725b43ee859a90b7284436b87dd8fba37c2369c4450da6071a1e6c58907060f3242acaaf0e82298451b861885531d041544261954a28e41304145828a24d466c82ba90a31da40ed41f583ea2a9a424cd110a7234944e145598ab2289a0ecc28703b120d62bb847c8b0f1cc43dc87c311fa2afa295c58f0b0e14aa40fcaaf108a235202bc057154d1c76627872d088d0f4e4eb86ad04610c3618683d30e39015e1ed83d700ad203e4f28aa09007270c35684ae8977081410084ba8b932a9c14f85c88fff2a9451c87fe83ef1a1440181f6901714143a4414f8576270a0a3c147029e14023ffc5f7116d1f26425899f117d1ede4dd891d13191e1e2ff89a511711dde5578ab308bd08c6118893519b2287a3bac0cf08c11d866628a1e8e5f1cbc5564733894627243ff8cc28e5f212c53288ab0ca91c8e2bc87748dcb12a4282857b0e92292a36fc9d514bd112e3db814b029e1efc55f844b09f906d650c81b48daf383449b46d59c1a28222cdce0d0b351b367058a0885e3203c17846cb901e37da31ec80b05e1187e6a188628a73350c4d442d185a23472297c2d11a3d002e168800a8197032c68e45058196347a254c0cb001508d611a84a8895f08d425744a3846a346a0a2c14509450f560a283d4846308c4251435986b22a820c5ca3903150dbe1b7885089a714e40e343018602252225cc4d3155d08860e0872e822f005408b400d801a0882089c589022502de44180b684db0c0413644678eee2aaa220ca93155110a64b18aac88332754399440b8c3e) (q (ReplayFast.packedGroup 6 0x274472b894f060a0c540814151955e117a069c3e31d9e0c8a047caad07b6034c1d44063845e1844040836b011e174c0028aad02a215dc03b89a50ffa1a340f980b7155e0ebc2ea800702360dec558815b05b2018a0adc3ab0556083407983b30b12169c2c0801b0d7220da047caad02a215dc3fe868d045e1844040836b03e602dc55785d5000e056c16c884507560aac047864282b707a4557808102361a34117861106f616240508ab10bce05c42d3801b02b505c6570875282b7118c28a41518ffa1a3403b822f0c2202041b581f3016e2ab42ea83a9075a024416c80d30ba60b244d28aaf075e08bc308868d0ffa0dec2c48ab113821d4c2d3801b0d8e018c41a89450bb61762031caaf0d1a270443c87530b4e006c46284631036136c1d088f5142e018a069c0911232251436340b7955a175410283e1124a25143634081835a020203bcaad00ee17540038109045e2acc0698aaf02b60b6416985d302e20a740f381570aee07a434687fd0b12028411f896504ae258424b829110f2054439f864512c6118c05b417180ee2ab40ad82d30ba60b342ea822f0c2207d40b8857707520224559818706962ccc0d7417180ee2ab40ad82d30ba607a4003811b0baa2acc0698aaf15fa05c455885e705b204240ee839d034e19142f688b3015d069e3fe854304ae069a0eec077155a056c16985d303d2001c08d85d51566034c57e817115620b643fe83a9012205a40e98463116611c20abc22f02ae0ea20d3c5890142090429241798c5e2cca0b8c22f0c220dea0adcaad00ee17545598007075a0eac1558afd0ffa0cd43b8817507021a3408a41578b1201a208ac5770a8604542c480a104ae09042a841158ba600141cf854a81a72ab416b856f075902060d383d080ef2acc11786110356196c1ef8de90a36001c3018aad07ee389c35b8cd90ffa01dc0488ef901021f5c3b68d4b198a09e4519875703ba14bc19a8d110a7e042c3a481731872276415d875905e228a41f8811501a6349471d85891386167c18882331a6e0dd46ef899310b6253c7228811062a0c6c4b58102822b2abc22f408180ee02440d580070c062ab434687fd07a216a40408577098d040e76789288103146c2ac82a909a901de117861103560dac14e816d1562196c0c783df1bd2001c08d8109155a0fdc71386b70d1a33644608aaf1df2040c3eb876d1a96331413c8a330a5e34443a489d900ee192c35886450d5e179c61c85ed0a3a0fa415d89971c76234c46c88c70eb234943a189911bfe0bc451489c30b4e3b3c1f88a1106ea167c722811480ef08bc308865b035605b428d80070c06042408d83df06d60a74081876d03be01dc04088c102ee16240bc82fd0eae2abc556868d0ffa1be429f83a915f60e24188817307ae0b3c0e2823901a60f1c0d989cb080a1d4a08acddf13262892081c8c1155e2ac40c781ab0c061a343fe83d109fa040c2bb81150c9619142f381c70bda056a08ac8c10a362ab451387730552186419a83ec820716a42638aac800f001c55940d383561a3411787fd0c22196c0b6836b031e2ac414e89bb10c2250c28f894d14da255433380d3022a17b428e89970c5a2664461888313fa0544530816b0c19034e55884fd08c6220c28e862d1331001e0038aad0d1a1ff430880d303562ab434687fd02ae087c127810301220cd40ba876b0bd5040e1278115155a055c10f856f0aee17541008205045a146c0d580070d1a08bc308884f0756095c16c81030c8a1e8c17b82b681a726940db80d30aee15bc55781710baa0eac16c84b7022a18940d5822f06f5189655886250c9619143d18766896f15dc2b789a5155e06ac34687fd0c220f442d481930f4612dc558896108c61b1c52e87a10b9e0d623b3c5ed0f42179c09188791179189636086c6896f08bc1bd4193934a1a3436086c682e32abc3fe89a503561a34117861102da2ac443c81930c9619143d184b702e21e842f6860e832705a4360814b096d034e3fe81b7134a06ac556868d045e18441d483a50baa0b6432d816d06d6063c558829d10f222f440c88c711961d4c26185a700360dc41f9846308ee22dc2ec819301a601422f5c38106a21b1a1c0c10b0ecd0ade55885ed056e14da17bc1ab06f5040e36387fd066a0d440ba876b02060284060424f955a055c10f822d0a361a343fe83d105ee0244363824e85ef0f445568157043e17541008205045a146c003868d045e1ff4308884f07560b64363824f0f460bdc0d5837a85ef15bc2bb8ab1056e118c29b42b783d2179c306424f866a0d440ba874105ed087e55685d50d1a1ff41d4862501220d4436341578fda087c08a81ab045e18441b5829d02da2ac432d818f045a146c0038aad0d1a1ff446081570aee1be432586450f4617b4127829d031e045455885ed0aee06ac11787fd0c22265c55684c306e2000c0b587a0849f0aac16c87ef071e18320abc8c1043e04540d5822f0c220dac14e816d1562196c0c7822d000e2ab41d283a905b2055c32586450f4a17b44cb87ef03a6000c2618a5682af06ac117861106d6149c299868d0ffa210c2ce82550bd606ac261824f06e20adc0ab8380908706ac117861106d6149c299851b0d1a1ff4421822f0c221a343fe85eb0cb606ac26183f304660dc415b81570701210e12a828506a21b1a3f6c7fd036d) (ReplayFast.packedGroup 6 0xdac14e865b031e05b400089b50d1a1ff472f880500f2010c71d808f14fa1f543ed8ecf1a963be46ea8879155a0fdc7138cd90016280c68882d10af60f0c13289d90e9209e42ff8a3900ce0efc45c83cf02fa01b41b4804e811f1a344da83b280f32abc50140779566018c3088a030d8e183c2848945026a180c2bb803500d30e242304063823a273a027ca5b0929008e308822f03560dac2788cd90d6e000455684251872104c72f8423083a184411783df05d606ac0b6836b0a4e14cc14e865b031e37a44da868d009e118c01187db1a962acc22f80431c763a7c77c8ab307aa33844eb852f155a0fdc71382591a221d2468c872313b2165c1f8859f0e9a16e44008e571c8a284451488651a4a34b2027caaf08be2aca021cab110c20f741314023900a2ac43a983af11b21b9c1f440078b4a395c3a688010b710006034822f000e06ac308837b155a2acc031856f0aee2a043ed8d4b0002010c02785d50412269453e8a7f0ffa21e469280230816090c0c78837043201e42318076804721e4175822f03560dec5588dd519b2002c5568ab31a220b442bd83c30ad215b42b785770baa08241018205134a3be476783f71c4e37a42cb83f10046193410c80791032194c2e182790e9234644ec88af142234b42d288650bde21844dd88ef06d20a4424b864b0e7e181a011c879045e0dec5568ab30ade15dc4d2888d08c601dc16c8b6305561c0419a85430046279c1b4821b089501e62bb82d916c60aac19a81690a86279c011817306d21efc359407790f22ac44d287ef074220641c7864b0a860da42254069800e2acc55680630ade15dc54087db1a960004021804f0baa08140d587d514fa29fc117861106f62ac414e86df08a23ac46ea8cd900163444168857b07863a7c4d28ef90d1a1ff41758879119e237c4718a411bd2165c2318069119e21e44d282d916c60aac1f287010a86046c225819a80d334946f48cd905a2375476788190ca621c440d85c304f223142c28d19003627646968e5f132a22bc43287af10f5018e0008dd5000e1f6c6a58cd900161ff455680430baa0ea40db85ff04f214bc2bd83c3075a0b640488611045e2a0402781ab1df22acc76787d514fa29fc1fb8e270d1a0dec50183f315620a4400887491bba2764365885b0c7a0fc42d280630bfe0044117861106f62ac42c48109031e079c11c84fd10f20da4570811900d22694767887911c60da45708de9103617bc46287af00362652034c81b11de1f1446240638166102c6f4887906d217bc4308912809f280c55740438c2208bc0d5836b09ca08bc30881ab03fa2ab4559804302da15bc5578577031e0dac14e868d0ffa118c4cb804f0c1e183409a404f8ade2abc35f8334808700043fe8a030c2208bc43c81ab03fa0dac4d28ab309860e240c3847709ca13cc2308043012206dc301803501e61b1c3384043955e2ab41d183a905b20f5c1b88653059600940ef82e102f605da000c001040608041028aad000e2acc02185690ada2a0428d868d045e1ff430885890aa211e40278aad0baa146c0d581e709fe0cec1a582ab0756022c08a404f8f3201dc32684f30ba6213c1b282d3036e180c1a34001800e1f5454081ab00c62acc2358ab1045e18440fe818f09fa0db455680430ade15dc28d868d0ffa130c02780690002118c325860b071e179c032c73f0f41010e0038a8115662ab402185d5075a0b4c19d85d310d2079c0ab4043800e2a040d58ab308d62ac42878de900c61f5435b822f0c2207f40c7806509fa08bc30881fd15622a040318ef915661f6c6a58ecf14fa29fc556868d19b21ff426183f308c611dc68882330bb234dc02181b300f202440db80f3010101e671382eb05a234942c2800b0af62764185859707e22ac455683f70746295c19f807901da047c61c8a1919c2275c3d38a291422169404788610dee0c4a047ce3b1c8a28944e88df11bbe0dd44e184d9088d02064a288b3115a114c0574077845e2592035c11b06a101a6556833502ea0aa408389450d8d013e0d5846b0a36024419a86bf132e118a000c58908d62ac42878aad0002192c32285ed038e220c42e83e90bce000c3be8371109e02845704001835611ac558851b155a0cd40ba82a90eae0124348804b0086013c289897d08c2000443640659566117a031cab3155e117a003cab3011e1ff4346807700c6001c08d81090aee080405b8aaf03ce0a744d2822f0a5a14d42998ab110f201942c481e7045e01a42e9808108ed0196032864b026a05841af892e80cb162455685690ada0cd41488739155a1754101820700d6174c04e89c1132226643d7806480d7028412b806b0181023e3fe868d00ee080405b8aaf00c6079c55685d5134a001c08d808f07520eb42e982c901030014048822f0c2221e44e0899100361b1c4a285db05221764420407780c60a74040800700ee17fc4d2811b0c060424556868d045e18440b681fd031e040c2bb856f10f204d42b78aaf0ad215b42bb87fd066a15640b481750dfe139c27481e30db20404106828301f6193435c83b4826b2abc558864b0c8a179c2f682670f41040e117861101023364005800700ee17fc13c852f0af61a341ef8de902a204d471d82eb1baa2ab41fb8e270e9216242c8859707e2167c4b58e9f1df20c44008870f1bba28a442d8df11c8a))))) (q (q (q (ReplayFast.packedGroup 6 0xb4410b85d5040a15ec35b824f0a1e170c66282791baa1d2468c85910112238c151878b0646010a044cc4f143e0ce444a8d4b054e022219cc9ed036e219431e8ddd07e21b2c36b83751a4a270a191c611031e102a18ecaaf1456274c17e431390ee06ac034424f8a6a0a0c287824f09fe11e4442832503ae0afa10bcaaf15621ff455285ff14721d0410b81210342077c3ec846283bf1ff41894089955a0dcc4d28535000217a4558845f155e16243fe822508c620d418e85cf14a218d417b85e70dfe28e45b188c50a6e1fbc23c832502ea074c22a8005011200cc2e9860303bd0c7655787fd154a17fc51c8741103e03c40908313947a24b217ecaa514561d0413f419590460a740ca42b78ffa0ada17bc7d9041a192c31942e182020e4a16bc611031e196a166c29d0a6a23ba0f1c0a306521b2445884f882e72ac450d87470832078c0b340c9956225ac1628a2b10f20de44d2800111c605cc29a86870b1a23143cf89ff0fb21b6449580c90ba10b1648d820e844321f448d87648057089401585ce80c72abc3468263123628ac03f8a7d15622acc4dd887910c2201400087fd0442269434382cb09e62ac45578ab30ffa1a344d28001044220144308879137601fc53e8263123628ac34382cb063a0c842ec833b067a2ab41b984790696118c162846315622abc559837310c2269434687fd0c220a8c19481f500c60b240c784a70a3a163c49d88cf04d20b0410687a10c961802162c6570c1e0b142c687390f4215dc52d8835074a14ac048808b1482203a165c51b155e18bc231824511de2294453889b015e179c229864b0d810b2653e8a7f134a1a3437342bf8ffa085415bc61b01010a0e30882090821099e1948aa281e303c407c863284c308940f4424f8c2207442084249934a2a945158735107a28520a8cd2502a1090e25186ad139102ce62782310e5a0bb450c880b036e1adc5528cc3094602ca11fc8370e9615fc23e40ad815a0dd2116c63703a5087e4fb80ae83470f5c1b880f7049101f652d84950c6e068c3dd807d03a507ce2c48aad06e61a3455880010ffa184426b82210fea086c14b82251212106c4be897f053a0c4455780d708f207cc231827503fa1d0439f869d154a081443486350696074c22a80050112072210dc589155a0dcc34680010ffa135c3fa8297044a242418882690436270406b421b88c62abc2c48aad06e62ac43fe861104362a940d98461014e11540488397052204641a48241031e1f0445b421b88c62abc55882a90c6e179c51c84ec83fb0dcc2c48835066a07f4048862f08aa0d2a10cc9710fed07f631b884683d30a5c015827483c7163c41a41b7939205a2000c001156611aa000c0010f9e1e540db860f071906de558800115661f343e582270ffa18445568373036e169c4b58aaf00d21624007883508c611dc363860d0c1e21d441e81e306de176c0f3c6310d0611820f1caaf05621e74522419590c226ec0ca81dd955e169c0bd417391a21a1c0b941b780021e5c3ca86bd0f9e0f020d6c5a3124106a66968160834f0a0424283388327052c148417b88c606ac3fe831f0a3618bc12288ef11e62294453889b015e286c2f3864b125905de4e886d482e72694084891110e105c6557884b14f105b6057857707d905a66928d2d015a187a0b0c86507b2212204ecd250139056e6ee811482af183c2af41519392158a0a1c9c913d90476256855a80d7047403541218242046c27041358dba313a08fca2914210456365885a82072abc51c874108ce108407dc5ed107a13ba076ca290183377c4c98a1100ed0276688866f013902de2ff89ef128d02ce6928d2d14aa187c1ec80ad9a22270a04ec84907b2219203bcaad1c4e132a000cab300022a943fe807708ea01a40d44077934a1b1c552868d0ec61914325822f0c220dec5588aa50bfe1ff4154845f155e28e43da8a2b09c217b441e8121161101b6430894d0f5e129436f4069954a1d04130400190f21a3400089a1004608bc308806914fe29f40d588150d8e1b440a182bf02120dec558806d155e299442585ed07421fbc03b8aaf050209ca03bc939097a0a0436981d280db2acc22f40698002194403486db109a2acc139845f05022aba034c7fd0bea064a027c7d3132a0e0c5594023823a046c0a14001955a00041b98ab280031ff43468001136a2ab40278417082a0ffc1fe840f07f60fe40118afd0406081c1178611156615f436385090c0600d455982e3106e01a2027c879009e397c0118afd000226d435b868d19b208bc308806d150229fc53e87d50fb63b3c6a5807715621b7436386db0da2313c4ca8a191406338455789d7013a252c49f86110c1e1ebc36f8213053a14d452488ef0c96140a04eccd9155a2acc2c48d1105a21c8c2ea8201040a0fdc7138e3b00f2102c24182430efe02b441b823907e5023e559838908c102063a08ad080f33be43a48a0313b2099203bcafd045e18441bd406d800226d434689910db5013e5568023000226d419e8341083a10945598aad0baa0804102868d0ffa013c5408a7f14fa21a4235845f0eee14cc5588463106e295c1d380910101013e4c886da804700044da887900462a041fe83b48047000455680230ffa1a344da841707fe0fec308822f035605b41b5829d0cb6063c03b40238046184411783df0356) (q (ReplayFast.packedGroup 6 0x352c6ea8c4f0786349440589d90c7a0fc40b78d2518760f5467089d710ca34b46888d1882df377436586d706ea0dcc2c488351a2205ac0b7417381ae173a0b7c761138505ae3fd8a390e820202033c7fb1472019a0b1c7fb1472186c03340fd801e11dc0f340c995422ab41bc846b156218444848589106a183c064807b01f903265528a390e82186441e846310ea03220abc3270eea29a2089c5f1075e0faa07ec47708f2079a078c5dd0c8e074c04883ed0e79036e35087b681932a943fd8a390e8204843d0819902d50226532884b0cca267c48686630cd6066a040c7a1033205aa03dc3310bb501e6000846a80db0dd425840638f7a1cec243402388d600063468ab300022ac4307845f155e008c23f887480472ac4000806308be2a545528aaf0c1e1844007802308ee18c4037822b014e1524140882080472ac400089ad0046018c22f806d152a2a943fe8aaf0626299442583830b12194449884c90bc618242f384630fde0e843028847160611b451a8891144e001442b82c112e6148c37a85d31486028441d406f88c2171c2ed406d955e088c140815680c700043078b430e4e117c1408aae80872abc4ea882e807b0a5c13d827d044a09d2000cab30d1a0002018c4170c620c9c53440259df201da000ccd9001616240008aad0062169c1b98d1105a215ec3cb845f155e183c55885ed044e0c4417e86b70ad221d441e885d08ee1e5435e800f1df220d43068b430e5a010c6f482eb07ee389c4d2858d02f638ec6ea8a15198a09e40378749189e164450f8597036e0fc4457859f004a1adc10888bf187209b2012c7591d9e17ba000c4630062006c4d28cd9001618345a1872d0b4e010c6f487fd08be2abc1898ab108a23a7c2c482eb155a0dcc1fb8e271d620004308803d0d6e018c6ea806d13123b3c77c800f004a083c6888cc504f20b443a4857b0b22165c1f8807b044a08ac38780111a96133c457815b1bba16946f885ef13a221843678e2f0dd6391c041847708c21c7c2ed8c390ba2076c45b8c4f05aa01e420d407b9c4e0bac0218de919b2002c55683730062169c0008ab10b12117c5a1860d134a00f468882d10af6018c6ea8611004a09e43a485910b2e0fc468c8cc5001e3be476786b70c1e2abc1fb8835062211dc2b4856d00f60dcc2d38aaf0b1220d400d87fd06260a5c52e821104ea0bdc13b88c50c9a103c35c407b9a9627644578a110b4a01bc6278a1f13da21242f786cf0b1a195c5164079839a12d2037c01b134a1ff45578313155a2ac415186c9027a10dc06d850905620d641718b070c061e84423875680db21e42d387fd155e0c4c2838225042220d42e882f70dfe2d8c31787ef1491018e22f80310b4e269401e86b7003621e466c860d16861cb40218de90ffa2abc18982eb155a0fdc7138ab10002184428d862f0436018c3f28ecf032a077477c80251a9611dc71d81131a22331413c8c4f05a21d2468c8a1f0e4627644f6859710920fc4514859f1422391451289d11be2377c0ed8c390bb601ec23085d90d05018e00d85a7155e16241b987fd0a0e089452e8211106a16642e882f70b8a1c32018c87900622a041e0403190f226944028e5f0086117c5578aad07ee389c55887fd0766183c4ae8a7d1d9e33640058d1105a215ec03187950f2e1f7c44a88750f0a064442e8e3b00da2abc03486b708f22ab41b98589044e20d44d283b3112a21e46888ef919b22d0c6f4831315621844165834b06760cf427980a7050610441208081040208140378cc5109e022401881e3189d01b66ea8215078609e403c406388c6336455689a51a220b4477c8ecf0c1a0ecc72f80431bd22ac422f8aaf08a23a7c17583f71c4e3ac400087fd0c2200f40128cc504f21d2468c806d0fca352c39189d90b2e0fc40648011145228442d280770e9a27444f88df11002377472b8dd51c8a38ec367806281930bac6f4859707e21adc1b989a51a223be466c860d1cbe3a7c2c483f7156220d423b8479019221e44d2895d0c1a183c5578ab10d9e08843c2894d0dd61ce40b987eb0459032671d82650b3e1d344f888011cae39145088a2901fa1b241b980c901e22562064c0c905ed01b65568879134a344430880011562117c1d9860d007a009413c8cd905a21d2466286b7001615ec77c8ecf12ba183c72f80430ffa2abc18983f71c4e133c14b822514ba173c61c82c9057601b40db8e3b03e6228a07ecc4f143e03ce4f6884881e30ca41a540c991661422012c9a50ffa2abc1898589155a0dcc2ff8a390fb2077c0f680f10e7a15dc41a82d9107a023c11283a7099e17541b8861b0822009432284f3006a0e1407980fd074500f630687fd155e0c4c5588611154a085c2ff8a3908361f640ef816302de1cf401e81890522191451540899432032c69289a51cbe2ac455784511d3e0bac55683f71c4e3ac467083d30e921c8c4ec859707e2287c4e18151145228442d280770e9a27444f88df11002377c72b83751c8a34e43cd8e3b06d21ee43d08263137624fc4fe40438ffa117c55783130b122ab430888d111ae14d402185a7064e26943078411042e12ec462850f08c6206c41e88750d9e0322021c8e100862a043a94043934a397c3fe845f155e0c4c55884511d3e162455683731c4e3ac430888e10a6a1d4c77c8ecf1a2215e43068cd90822) (ReplayFast.packedGroup 6 0x8946a58ecf11c6234446e88e119b210446708d250342161438787230f4e0bc41f880371c4e30ec1ea8d11019608946a58cd919c2068439182f107e208a41158ecf15421adc2878aa303a237546278cc502b63774086811d004900de5528cc30e8205ac15d8a6114b600dc3fd87430d36389c55681d51562344461d8aa112e2172c1a28343189e0e94074809118ca0a44257830306ea074c6ef8139022a2a2c0ee845b03bd00de6ea815b1bba01dc0ee806d001203044e181d319da1c8401b878f078a266c37d403583aa29942c5884b01da18cc30c869b0e7209cc2a78a3b11b629d2003c03d0456001c0df8460800f11ac5588c3b07aa00f468880cb044a352c66c8ce103421c8c3a4870f1686183c3068de9045208ac76782271542184403d8aad1c4e0bac2cb83f108c6155c77c855108ee117c23080070c4e01bc20b86310bbe00d45528cc31baa01343a2874114720aec45784dd0eba077c71d83f70b3e02742f74007807a08ac230845f0aa23be42ab84630c2218343078b4319b211ac03d8e2718760f5468880cb044a352c67081a10e4637a4175859707e22ab455887490e1e3b3c1138aa11cbe1a6c43c80f11cbe117c74f803d08ee3be423186110c1a183c5a18cd908d601ec7138c3b07aa344406582251a9633840d087231bd20bac2cb83f11562114475887490e1e3b3c09a8aa10d6e21e472f8e9f1c4e30ec1ea8d11019608946a58cd919c2068439182eb0b2e0fc45568ab108a23ac43a4870f045208ac7678227069606bc0c88c4f03c228e40b587d914c2296c3a180070d6e33640b940079452284403b89d11be2377c1ba8007001221841668d25072a046c4e141e19d3e0bac7138ab108a23ac468882251a9633140088a29142201dc4e88df11bbe349408641359baa22bc508807713a237c46ee801114721f643a187a681e32a9466187fb14721f640f08c4f026a25c426b8dd50eba22bc50881dd0f5e163438980f083c318345588a390fb21d0c113816b14b6298466c82bb1d3e389c1ea8d11019633840d0872305d6165c1f88aad08a23ac404e8a29142201dc4e88df11bbe0dd40ee80091a4a1c1a0efca390fb21ebc078858c83bb3a7c71d83f713e5046e54b8446800f3a7c71d83f71c8a001a03dcab108a23ac461d83d51a22032c1128d4b19c2068439187490e1e37a4114822b1d9e089c55082eb0b2e046c61d83d51a22032c67081a10e4637a417585971096299422887490e1e3b3c550845f06963a7c54a8aa5198a00442318ef908c21adc434807b032228a43f7829d1cbe24cc627896d10f20ae452488511bbd046e6ea88af02362a94037845f1cbe24cc77c81dc823729943fd8741094218dc08d41dd9d3e2a54008887a83432a1c0a2419b918a00bc23187d8804b397c01241959d9e3be40f28264832325c4230418b9baa282c25686d48313268c1d7417b8a0a1d243874173844a352c61d83d519c2275c55087a702a223343548155088d05be4e181a502bb0dd438f414786e60dc43bf412390023be433941218c921ea2086cc3b05762a844e1874e81330fdc7678ef9013103f64b8895e807b00f430640ed8a6a2b044ed8aa51096267c076403d807a11ac558812108be00f42358ab1154203f408f887908fe212c53289230c1e2bd4139837710ea29f453f8739008628bc2f3864f028e140408687b282432a9454a845e823f185423f884b14ca18441c1807b0c1e003c43a81c708ee11843188739008611542f38091028e150207ec61112122a54552811f00f603f208fc87908fe267c4258a651246183c57a8927122e0644139887514fa29fc1d0873900861fa42a0844b0bcd046e2f6818a81db048c08d80ed0a1e22d2076c50f03c22312064c99f04d500f601e8aa50ff628e43a081210f6a2ab42358ab106e6162448488350c3220f443a8463010320d404040c1954a1fec26f81a10e7a1d7427087af0d5500f63068aa108d62ab4064803d018218445a1817318760f5435b8cd919c2275c2828d4b1bd20bac55689091d3e0dcc1fb8e3b1cbe389c5508ef907e615b42b48d1108ee11e43a48d190e4627642cb83f10b3e1d3407685270a6613cc0ae89590b72313c40084471cae27b4424811f1c8903b672f8aad1c760fdc1758c3b07aa1adc66c8ce113ae14146a58d110e461d244ec8ef90356104410285c31a4a05ba060c61107e615b429a83730356104456282010a7a10bc21e823e807b18345568aa1018213cc01e8329149d00f62358aad0192118c3078ab10182149c29989bb154213941428e2705d600f46f481731a961adc61d83d519b233844eb82c50dca165c1f8880b13b221d422f8e9f1d9e3be472f84511d62313c1b9858907e620d42b48d1102d60574662848901d9030601e8de90d6e30ec1ea8cd919c2275c2358ab101920b14307887508be3a7c2318aa1137605cc6a58ecf05d63be40d58e5f1c4e2ab42288eb10c22104410285c31a4a202c37289d90b2e0fc41b98589106a34440b58d19198a34b415d8865138628a41ba80c082df389c6f4859707e2117c74f8ecf0b3e09943a6885f1cae39146888a111a3229c451440ed83b603b201ecac50b8630ec1ea84a90d6e336467089d70a0a15ec2358ab101920b14307887508be3a7c23c847708c63b3c77c81ab1cbe389c55684511d622a8401e850f04ce))) (q (ReplayFast.packedGroup 6 0x77c2288e9f1d6233143a8801b1cbe09e40d4836711f223cc3a180548127118c1d087ef012603bc0808743020e397c13c8054820f193c53e8a7f133e1a6c4258a6513120524409813d097a05340a0825e80ab0bac6f48d4b1baa12a4282857b0786165c7678ef91a4a202c4ec8a53009f3444539403f933e023c43c869b1382013c0d78aaf156211fc0ef884b14ca2a940d58ab3016e08dc007801b08c611dc3f786310126015414e84e5020e07542ed803f10ea07ac3ad410781de11dc43c8589133e2abc4258a6508c217640538683023e1c64074405588ee118c557847f133e270434d88791332245c11b801b0312013c2c4884b14ca02dc46285150f92219c2ae88f503aa042423085d90b7a029c21b847b00a9024e0f0829d1491023e5598589133e077c0d78aaf109629945588aa5035614d4047888510fa21fc462817106ee192448b854506e62832047c5351566267c0ef81af155e212c5328ab1154a06ac05b81e308f2079c0d78aaf10962ac45328ab30b12118c05b8aa5133e11e40d5832b0f8a13ac1928337011e029c3bf82410732187438c8093069a11ea049caaf154a174c083817501261de430941e783c2231430c873903ce267c34d81d504e627044ca41e7866e2acc2c48461011e029c183877e83c70e0c2198535155e212c53281ab0b160c9c0ab81e108c2105c38c80a707990786557884b14ca23140cd835b15b1077e0d68ab2835f2acc22f41ad8b5e169c43c8af48353008c01a418b87d602ba0c2c3d519c2068422382430351046e5578a6512ae179c4f140fb9df22ab471383f7035a03b2078cef9155a389c0d6818a816f02dc5588ab308d502de55980f1016e280c5508023070a2a84322864b155e1a343d68a39055e03ec2f680e30f2a1d743ec86a70e060ada08ac44103ee21d207dcaaf0e822a843468a39055e0b2407d81c68207071c30d87aa816f03c44848103154221e41e08aa1070a19145578a3910f2269441c868d0ffa008c15780b70bda179442e8185130223b439e835e81e32a8434687fd134a06bc0818de918720f5466c8ce10342141455286b7198a0aec4e48363095215ec6a589d906160bac2cb8879154238ec1fb80f10b5e29fc53e8ef91d9e008c5018aaf1d3e114416481ad022a11ac758811b155e2a844d28711109622cc23180ae8237389c0768e5f1306046a078c0f1020621e4550868d12122abc57285d11382179c011811a835f2ab456b8651024a117c0c8caa1155a19444d28aaf032210a40a685e6822b2a840118ef906e60fdc1758de91c763754457896d0b3e162408a85ef08d50456557887915421a343fe8a230ca211fc02181151402071c148854506d202ac5708366835b3444079411b88c60d9c452889b015d045655087fd0ca20a04413886e81e30fdc0818de918720f5466c8ce10342141455286b7198a0aec4e48363095215ec6a589d906160bac2cb8e3b1baa22bc4b6859f02a237746f889d101e22a843468ae5020621e44e083c10b4e008c1b388f30e8634946a58e3b1df225ac74f8d11060a270c1ba871f0e4a0c54767846b13e1041610e8b0e82072acc55087fd08be2abc1898d4b18720f5466c8ce10342202c4ec86e51a4a117c557811b0e823b3c5608aad1c4e14d455087fd0e5a040c2d78ef9004628e468881ad0d0e0c642358cc309fe0aec28b809d026a0bc462783f1020a0fd46ef811503ba397c4c483850bfe083c32281c2835b2abc550868d02e620e457287950eba084c4ea81de82072a8408d8ac1155a0dcc2c4845f02061a1c0d682270f2e0c7418841ad82060c64550811b15822ab41b985350ffa10042f0886b035a145c02b81af1541077e3ec81d2826b16241b9853505461e2c0d680568207117c557811b0a6a2a843468135070a20e44d2864515ca179c081879502e6111414182be835f0e141a183450555062e0ad83f103b905ce550868d070a26941578645107e285209acaa1070a28e4322824882372acc61c83d519b233840d08505154a1adc66282bb13920d8c254857b1a9627641858aa10d1a1ff43438dd50c7a34940a88ddd0d96218c08d845f155e2b942e885e703223be45528ac515421a343438aaf15ca170c2e8872d08a23a7c2c489a51baa3b3c61c8cd9198a0aec35b87fd1c760dcc05082511a22270c1ba8a0b031603c47228305026a3b3c0d58535064e169c23588c5144a118c0b941359cbe04d43288281104e100a0c8caaf15422ab432a86510086209a0b9caaf1542268456b86090de2179c22141399372266c4c841359d3e38ec400879105ce17041f7856b0d8a3b1c4e88eb9095a3ac415e82f5189d0476550867f01f20b82078ce3b0b6e03c4722411b9c7616ac2cf8e4507ee38940ad410585ba200a078c6cd0fba1b52076c2f1006e0fc428640379bd228a401b40a181420f6c3bf40e982322b1a056cddf1be21a5203dc2eb12a501be5568aa5009623da01ec03d060101b669c81051a6d00f63c682de806f0bac5084035800e2aca017c0ad1bbd001e01e822b000e06fc2304007807a001c3e28535045208ac1138aa108d600bc4628ab108c6155c23b8461006a2ab4018860d007a001c3e2846b156214d4308845103361d0c72f822b0aae11dc5508227005e23142318461006a2ab471381d51d3e154477c8eb109fe30ec1ea8d110196) (q (ReplayFast.packedGroup 6 0x23cc160401d934e105c1d940199baa37a41758a12802f2acc2358061155a2acc1b98589003200fc0f28aaf0e820104113847d08c6015c5598061155a344405b801906e6010400b822701fa313c50c80cb08c634940f28aaf0b1220d434d842507ee389c5588451007e3a7c0168eb11df2352c71d808b0d06033c72f801d156616241b9853501310076767801d14320f4c66c8ce0803b1d2468c89d91a5a03b4432881f0039015e23081d504fe21d200ec8cd10a610e400e884e80831a6c5598061155a34441b983f71c4e162400c8ab103ca2abc2288e9f016e005c0168eb1007e1fec77c8d4b1c76336476782d108c611dc23c8219189e286467083d30e92276404681bf0642023c04e8321008206fc55683730b122abc3a08ab10a6a0a9451c868700ba13fc208851704161dfc05589c10f621ba41178057106a18dc314409d938203dc52d8a61106a02745568373084a27045578ab1037e023c190863100a203c409b8815102e21e4589409d9cbe03b43d3809d1a6e34e40368a1f0f82330c28d862f01f503de5598061155a344468c8d251a5a02dc00b847908ee118c767842506e60fdc713858900322ac40f28aaf08a200fc3a08e9f005a3ac43fd8ef91a9638ec2ba849701ee2ab42128373155e1d045588551074a0b6451c861881ef11f42b480ff064206fc5568425151e18c42ef84350856014407b829303e2207207bcaad01ee0ec40d140f787560b64169861901ee23140f7824681ff397c0768865119a214c427800302d503ee43c8a4881e327045578a3910f20c3c239408d816e01845568017156600fc3fd847908ee118c21283730b1200640f28aaf0e8217640e28835014e023424b82410b9a095c427800302d5018601f81e5152a2ac202bc53500ae01743f9877f0472018200fc369098100665598b32802f00fc55880fb152a2ab4557874101e2155400b82270f2e21d41f985ed04fd005e55888791382005c187803f01f62a5455683f71c76389c1758de91a9637545598d110af23364168857b0786165c1f8859f155e3b3c51c874101e21fec05b846308ee11e4161801915620b0c6f4887915662ab41b985891baa3be409e801b0c62313c38b8a190d4a3384040874307a605ec45787a70bdd00663a18e5f13f6065200bc0fb155e2ac401f8ecf15662a54556837314721d040788ef9016e352c231847708f20b0c0188cd91cbe007c00c8cc30d6e005c4eb8c4f1432338200cc5890ea208c46708c4f13ae02a400c401f9baa34442bc82d10af60f0c692887915622a547138aad155e28e43a48d1913b234b431e83f103ba056c432809d00da1d0c2c9809f11f210fc3c380fe8033006400f814681ff313c61d844681f72acc22f40f19baa3ac45588ef91566352c71d85af0b4e397c0788de905d621e457a83c1155a389c66c8c3b07ee0f546888ce10196068439187490b2e27641f888af0b3e28447228e5710020c6c4848aaf1d3e11443c885bf1d9e04ea078cab30b4e397c2ce85af0b1237547588ab1007e3be405b8d4b1c7614d45608aad1c4e1a6c1fb837319b2344400582d10af60f0c4848aaf1d3e11446928099055a3b3c09a8c4f1382286445d875307a630ec4058d1913b234b431e83f10b3e1d342df856b1d8e3ae43c888011cae39140ad88651202061204ccaaf14721d043fd82270f2a1e5c18884450aee186441e88750c3605fc3ff85f703560a0c3c0406f9bba14a201fcab3007e11aa025c897113a02ba01fccc50ea22a9401f8099155a02dc68880cb005a2ac40d78aaf08a23a7c75886b71a9638ec078804b1cbe3b3c0378c4f04621d2468c89d901f6336450f406f95660862025c0f11bd22acc6628751154a06ac01f80990a362ab41b980b71a22032c0258977084a00b40848093035e389c35b8ef91a9638ec310831f001e313c11887491a3227646928d2d1d9e208c567853308ee095431886b90c9a09642b4886500de1e0c01b82f101fe042c72283f118ca30ec2d58a2519b20af405640f195662a943438099956606bc5578109011e00fc05b80f1155a389c6ea8cc51a223ac45588ef9138221e41b38099156221e44e0836711f223cc3a18aad07ee38ec71382eb1bd2352c6ea87510952032c2bd83c30b2e0fc42cf813d189e08c43a48d1913b222bc6928d2d10ca3b3c2f740999cbe23e44798743198a1d4468880cb05d637a455784511d3e12a46a58e3b04f2026208fca7d031103c66ea80b715662a9401f8aad021206bc66287510d6e352c00b8d11189e032c1188723101634644ec863d023e397c76780f119b2287a08fcab3023e02da049c5190509005e2c483730f16005c2ea8092823f0dcc17f841702ad04265598b32812714d40d58267030e07fa01fc1af155e2ac45528ab3016e00fc28d80930212023c08f8aaf08fe270434d8aa500962994425899f10f220b41d98367122e29fc53e88a511f2229c479817106d20d6c0e982950c9e1f7c0ec411f835e2a9405b8aaf10962ac4084803f063e118c04981ab0a3618bc5598621011e270434d8aaf14ca1fbc1d0887911d2292431d88f5020e06242de4109835a2aca049c03f154a1a1c559408f804600d202ac4630fdd00fe0ef81af155e212c5328ab108a23a7c7588cc50ea22a940d580b7133e023c4e08879007e024c0478879138206bc5578ab11566) (ReplayFast.packedGroup 6 0x37546ee86cb10c611ac758845f1d3e34947678ef916aa397c5568e270dae014c03683751a22270a029c00310c221e429a89bd009a06ac76786b700a61da404f815506be066c10088f1069e106a029c8791baa37743658e5f1c4e114455686d7137a349462782bd18762694131879f127e00b458040458006012c4de8d251d9e2acc53f8b550d6e047c72f8de905d624cc43c88611452389c1b3801f12da284447a8d390b7a014c6ea8ddd0a5238bc22f8e470b6a2ab440888010ae23be474f879105ce34441f789c3008a0692027c003009a2acc0278a9b00b611dc23085d90186099c5568a65121a15cc0488792809f000c0268a81156600ac6a58035198a1d4413c880b13b21b94692805108a2012c7678ef91cbe37a417589bb126621e42cb8367155a389c1f888f911e61d0c235845f04323ac474f8dd5003201dc294804f1bb9014e452889b08c6117c057405195662ac4235404b95662a040284035809a06ac5598a8116aa000c3fd8053072206a415788750096000c029839116aa01340d58ab3150206a4157887514721d043fd822f0faa00d429a8ac108be2ab404980730412081c10181d10396073c568806709fe17f42318479064a1f14045837d010215fc2c1854d0e96107c1d480b1022101ce29a81fb06d6063c02e84fd06aa075c23040358faa000c1c88b5515662a040d482af10ea28e43a087fb14fe047c4dd887906ce01cc5688067113e113448e87af0bda00d427e404b8056135c30d81d7009614d423c8461064a017427f81d10821012e001839116aa01345598a8103520abc43a87fb0056135c30d875d0f5e26ec43c836711f21134231845f0096179c2ee407386d205f41ca8a5b092d018e4dd88790d45014e5598ab108d501365598aa5009a1fec3a087b51472000c029839110ea1a6c26280d50fa624743ae89d5128e049c03985a90cee16240404053956211aa01ac00310c221e44dd803511da239444c89f7140602ba026cab315022d545528003137a01f41c88063009a1f5430d81a91055013655287fb0e821ed40018053158201f41c888750a6a2acc5aa8a3909ba049c026846308f2117c161807915022a945608aad00fa28e43a087fb024e1ed4001839110ea2acc3e2832b06661624040407980f206fc3f9805d01a2104426784df045e074c36f87af162901e6559845f154a28e43a0846308f211dc54087fb024e1ed4001839110ea2ab42ec83330b120202031c0031502014c5528ac1155a01f41c889bd0a6a2acc3fd87410f6a28e402f8a9b06520c9403181c10eba2a3430d841103361ebc23185dd00d201e2031caa500a62b045568ab306522a6c192805f14721d043fd84dd009a018a03ecab3156211aa03cc0c103a501a655285fd0cd9018e23b846103720312029cab3150229fc5aa8aa50ff61d043da8a39023e000c4dd887900c60b14430805310ea186c3ea891d0cc206a441483670dda007c44f84e103060e5452d849680c72acc558846a80a72a943fd87410f6a000c162887510c221e44dd8a8116aa28e403484dd006a23b447289f9113220a4501891d0f5e17b410f84fc80a301e4003403382da13b2010c8550b75005e0ce84930cbe1b8a002c13109c1000e001846b1565000e0018ab10042005c0018ab308be2abc14b81bb044a2ccc23b847908ca09d434e82870b9e1624558808f08c60dcc04383f3106a11840ea869b000900865568017156611dc23c8465044a2ccc2e78aa508be2a52002caa5155e28e413f887502d618dc19a85fd024e18a40e187d70266270437640039566117c55780330e822a843fe8ab1016e005c0508ab308be2abc0198463002e2ccc558808f044a16241b9883501320fcc55087410ffa0a5c00189c100a600140eb8349014e11540c7824101220e5c32080630cf20cd4243811911061f843dc87c306ce03a429884910926290c55f81d3146e1122002cab1156600cc00b822516660fcc550868d08be2abc23181bb011e16241b988350132014c4e0829704ea15b42b487410ffa11e4230834b00a200141b98589044a06ec02b80a9010a09041b880970ef610c4234808c800b00140a987d71472049a002cab115662a840198017044a2ccc1f98003052e06ec13a856d0ad20dcc2c4845f155e023c23b847908c601f4120823d012e06041448371051a0a2c1e582fb04ba0b3c010800504b502de5568a6508fe268432881f710ea048434c81c68143270406b407d955e08942c48373106a1d043fe8ab10156188c37487d1102e1bbc0fe862900fa28dc585408d8c9a13fa029c45f155e005c1128b3308c6023c2c48373106a0264550868d016d000e599845f155e005c112858906e620d43a087fd052e06ec23b847908c614d418c8a39014213b450e82e900060a5c29040038392000c02985e7038a192c053867880672acc5588017154a1fe455087fd0b120894599845f155e023c23c8463134a0bbc57285d1106a02342f388470f421cfc0e98005019e2a945508017037614d413e80a109fe174c192875708aa180c01940cf938221e40328366816f2abc2e88ae50bce18cc287863b11262732032caaf0bce01941af409d91ce2dbc475409995421a340b98a390bfe20e43d686330eba04b4033408d955a064456b406180b206ca02bc533054101063af87aa807f000401a402d90ae)))) (q (q (ReplayFast.packedGroup 6 0x5e559846308d62ac40038a650016212c3f78003007e271c34d83a100c6041c1294007956611dc0058479155a0de44b58031002e001c55940179566389c6f482eb0056313c50c84a9003e1adc025800319b233844eb85050af6008c4308035053a21a46ea800b002e331450f89c906c616442cb83f114863b3c74f8451042211ac6a58eb113b2047c26080191a4a05441b48ef91bba34e42948e2f1c8e34442da89c30039008e00f80030056012c556800b0046001c5594023938e218401a8a43156622141b388f5061e0cbc198841708c611e431384610c620acc05586e300461bcc02240238046019437e86ef022d007e4b58aa5009600ac0058003009a005e5598861006a290c2aa8a390e821fec556841708c60de434d811f058a130400f8875002e00cc048853e802f271c50d80170b7901360038ab280972ac42358ab2808b1c1408b4035938e0e1a017c9c711d900ae5598003001600bc5328035109612fc235803f08c20ca4558845f08c61fbc02281d7035626ec0258535005621e44628088809721845328387053a2314434843b011101162358ab1110a0c9c4dd836711f20d4c064403595662a9451c802f10961d04532846308be115a017c00b027a2ab2015c58b08f20c5a011ca5b14c222a200ec15d0105001e0118006801721e40018035005e2a7c0268ab30056131448d891d0d36007411782f30c3601143438d4b189e1adc66c8cc5143e3b3c0258451158a1f4c77c8e5f131e02544d3800b156611aa005ceb1001614d40d5869b0402104430886e0803b000c0268045158a06ac29a810f009611440178ab30056352c01a8a9f155a131448e87d312363be434d8c4f19b21adc72f807f003a30ec767868700ce013c559846a809f3ac40298cc50017389c0058a1919c2275c282857b1baa0f0c4e4836313b218f41f88aad1a4a05440ad8ddd009e38bc5058d110219012e559880c808b1a6c01a88790272000c262891d12362acc4de804d023e011443080090056012c14e852d091621d42f685d71152044c4b7404b800600d40178a9f009a1adc66c84c51236247434d807f18762acc0158045035621e409c83b30fa63be472f805b045e0bcc039804b00b62be40268035005e01140d58003098a0144117800910c221e434d89bd023e184409585311586007c54887b100ee281449e8183020901460fc8205000600d40178a9f009a131448d891d0d362acc015805b045e1f4c55681ab008a01cc231800910c221e409c801d137a047c10480770c1e21d40e385d70e7222a40898a5b0f4215bc0af404b8096081420886110dc1012e7588e271bd20bac6278a1919c2275c282869b00ce27241b1800b0af6352c4ec830b0b2e0fc4767845100a21bac025407790f226f4187800910c21a6c08f8ac3003e2a4409b8a0709f60dfa039c1ed04021044308813700c5016e0018035005e2a7c7138de905d6313c50c804d0d6e336467089d70a0a131448d891d0d3601fc61d8ab30056019c4e48363001615ec6a589d90616165c1f880451d9e002443081ab10f204e41d98aad0fa63be44de811f1cbe043c02d8ab308d5016e758805b040a104430883670a6234940a888a1090200dc6ea8ddd0a5238bc72388110b6a20042b8830d07de34440b7405b9d62389c6f482eb189e286466c8ce113ae141434d806713920d8c005857b1a962764185859707e23b3c22880510096063c30881f4805716a401540519d623b3c004886108a221e41758de90016313c50c8ce113ae14142bd8e270d3626f408f8d4b00ce27241b189d90616165c1f8804b0c1e21d42f685d70e3629ac454404b989e286428289c906c62764556869b003a21e471389bd06ce054445080371baa013c6ee8072808b2acc558846a805f000c022804d15660ca4017805b08c100be017869a808b24cc556402f809a00d402280031566012c75889331c4e37a417580c71a9601fc61d83d50d6e336467089d70dca165c1f8880b13b234941c8887901b63b3c43089bb1df211440d582a31cbe025416389a700ce054401b8051053a0d5c1668245098623ec479813f0e86013c017807280a3013400180451566031c6a5803500fe30ec1ea86b719b233844eb880b13b224cc713839110f2036c0338151006e02544d3899b058e012c7588de905d61b942cb83f11a4a3b3c43089bb1df211440d582a3023e397c087849f00a2184402783870a6238bc5218481005e14a2028c003009a06ac151810f093e21e401a8095134e266c0228ab3058e012c7588933018e352c03f86b719b20e4406d886113763be408f8e5f082207d4104818f00ee014443a860e80a3000c43088791376047c00485d70c1e22a408985ed00a101de7138de905d630ec1ea8ce113ae1b942cb83f1101627646928ecf08a20d9c1c385311142227c52184810032058c66282bb02a200bc2948e2f009d01ce2948e2e80cf0aec66280538c36155453b405194d6059a027cae7124a3a7a025cab308d501165588ab308d500d666c804d0d6e000c5408ab3035600d466282790ea201441c8802b1a96013c62789bd143e27240a8880b0dca05a417880450a6a117c025890d133e026c1b08407118a05c2025cab3009a336401a8cc500960144228804f00062a040158d4b04f21adc6278a1f02a21d4440589c902d21b9417880450d0e) (q (ReplayFast.packedGroup 6 0x2ac402a8075154e0004031802d1552004c007807508d62abc558839115422d544d287fd0c960ac40a5868b10ea0a42016c463154e003c009853515522a8455787fd062616bc03a846b156226945aa8a7f14fa0154397802d110a231405787550c8a111439c87a10aee0fca016c00f002601cc5538aa1155211ac0008aaf0ffa0c4c2d78075134a2d5453f8a7d1562015406281d300ee00b44a68951089900b655784631562216455385350fd6129c414834f005a2a2c15a893d05461ec2031c06310f226ec43082b1029a052c3858709148e22a203ac00f1552000c5534073802601cc2d7888880e72aa400985af001e01cc5578aa10a8e01d40438aa7012a26940008ab110c226ec1c3829d0ffa0c4c0cd807c812b2aa400780730a8e01d45538ab1110a035201acab1155e2a843fe8aa70626000401a8462810f003c3468aa080fb047455b4075801e2a84554807300261a3408e83270b5e2abc550872f06f2151c5588589134a09a423186590192179c5b18075154d01de55783130a6a066a03ac5350a2901ce554800f00062a9a02ac6e71541008e3258086801f117c5548aa1134a003c552880900262abc51c87410d0218fc3d68617155a241c558858906e6118c1348628801f003c55580130b5e27ac06e80d908c1003e22f8aa71a9a375461c83d5155e2a84554800f0e5e344404c83c3019602b41b189d90c7a004c1b9858904d216bc555847708f211ac55884631d3e1a04572872d189e26940d886b70e5629341438e5f0c6a179c3198ecf0f4228e439f8cc501560bb471380f307e2056c6ee80b10e9a01cc40080b71c5e19f466c81da803702c4067400f954e35346ea8c3907aa006c68880990786032c056836313b218f400983730b1209a42d78aa115522abc2358ab108c60fdc2288eb11d9e003c72f8e3b1d3e1a0457289a50d6e1cac14386350bce18cc3d08a390e7e33140e982ed01e63774365886300ee056c713802d123e100a00dcaa11552004c2d7846b15623ac4767800f1cbe1a04572872d189e35346ea8c3907aa2ab47128a95198a051417680230a0a0d8c029859113b218f41f8801b154e353435b815080372abc5568a65109638942288e3b1d3e37540ad807700aa113a007caaf15522a843408ae5134a2aac0d880130b5e26244c1898b070619542378ab10036031c2c4800f08c611dc134807d0fe209bc0c6829b0c6a179c31987a1118a1cfc14e849b00ea027c534404380862aaa01ac86115421ff408e89c7004e00d41b3829d110a02540cd81d281a303bc080808a804f2a84479835f08da28fa009caa1004e004c03f8aa900062a9a009c5a71112004a04ac0f5155e2a84495867f0cb2205440b89b3111e26ac445818a802721e40098aa71552009c04a8aa1155e1cbc068890701aa286c39f84630f4215dc1f940d59542000406a88f913760d9a06acaa100022abc06a8aa10ffa192c4d2868d07221a2c15888750325035655781d306fe250401640d188de2ac204acaa9004e000c553402788be2a8401389a510f20ed2021c7c7053e09ba013caaf15562aa455085ad004e02ec55381bd01ca039c4874027955606c42d6800f08ee2934553401388be02545578aa914ca004c5118aa10ffa26b4328802708d62ac43468125121a0e44409887512b60832013c003154d004e04a8aa900262a942714013955616a404a8aa1135a1a0455483b315422aac0d8868108be2abc2c489ad0036004c1c1846b001e11dc5728ab10fe2009c0c68a69084e18241cd85e70086208204acaa1012a269434083b2818b031455040cf8e9a38bc03980b71001027e207809e818f15a42bf8310813f0a3c4f08abc812b2ab433b8aaf0b4e0de42a38ab1154e14d41938aa91542031c23c80cf01d606ec2d888c508c611dc52687f1023a000c0f489a50cb218cc2f38835015e15fc41e809f012a1172067caa70b4e2a840638aad0cee2abc1bc8547156214d41938aa915561ff408e8313118a118c064409f95422a945158645013d032655089a50b12196441a8632818f1a7c33f867a818b17ec33486391049030e30b81d281832a8432283b8817719d455240b787ee1b0a058c3f70b4902b6550872d189e30e468c801d154d02ae22c88870611029e55587c7076d028661c8c4f011e200a04fc3bb1541026e2d98aea8133032c0294095885a103c206409381c222aa047cc390e3a2a82039cab11d6201ca046c0ad1c5d022e0e98b010cbe1a7c3f383bc811304bc1a8407b9bd201ea043c6ef1289021629787488107142c566407d8b4215b423e4007800e01f203cc07902890206763849c80fb2aac112883080e7242c2288072800b04a400240738b7e01ca022c58711fe1cc2003c007155e011203cc6ad0e6d007611886ad003901de2cf868f0e9a048a039c0511d8e0be4255804e80cf3a94033406f9bd20bac2cb40678f223aea032ce471cb1016e72285aa80a712a42bd40519df21592027cef90acd00ce2468032809b118c45b404b8a2212e2022c45f1565010605d87fe801b0364006403f8d120102018c4d7155500ae11a8023828a128a00fc685020500760da89d6802f0fc42d2400b9baa01ba003c00b000e169c55940078006001c00e84630016005c4258a65064e14d44ed88c508ae1ce404d801f1582143c552401f888a022200ec45f1565) (ReplayFast.packedGroup 6 0x37a455784511d3e01947138c4f0e5a09b401b8a2900fa01fc0ed8d4d000200bc692832d1a6e34e43a185c3008a24140cb804914c2232203fcde900fd01f600189bb061e0072033c00b08f2004418f8e5f110a30e41ea8d11019633140a28749154a06c42358eb108ee000c4dd801d10c237a455784511d3e0194713806115522a844728aa70d6e00046a680a700b2276462782ed0e5a024c66c80371452076c04389b700f900465508225154a06c4005851b08f211dc2358003137600744308aaf00c22aa4317887300ce2a9c0408903002200042308333137e18ac0eb800d1102059404888750e720cd42c4847c81032aa45528aa7154206c4005851b0c5e11ac69280810002000c4dd801d10c20e1a040cde9187233140a28aa5154e1adc1ea8d1101961d2466c82bb036e2a843968c4f04da28a40328e27006e026402e81b108d63ac423c8477003a2abc2288e9f00c2353452682bd1cbe01fe04389b700fb02dc031807c80ef000c4dd801d10c221e4122406d80c626c405b807c80d7000c4dd801d10c22a84122806b0c8a220a026c003003a2a84046848f0cba0132033caa100b62a9a032c0650b522aca032cab31552138c55089a1154a06c4005851b000624342ca84ff0aa501865598aa100062aa422f872f155d016e14387fd04e1010e61c8c4f00ea0fd2001c003156500b6005851b035618ba014c1bb13d1000e22f8aa900522a9c0018225155500a65508aa71552000c55585a90d0200b41b98029155e1d0400e858908c620d451c819909da286c23687ac805b00a4554801d152a2ab2014caa5154e2aa40018aab0b52002c2878aa9154e000c55585a9003a06ec22f8aaf19b2344461c8cc5028a34943378d4d154a014c29c805b08c60f5406587230e9227641788de9145201b41fb84511d3e09c41438aa10d0238ec2358eb108ee11e40218a4d189e397c39680890e9a01fc2df80771002242c0168e27010e390439486b51d8a0204014804f05f100b6550801d00162684328802d0c120494459811a80b738ec5548aa70006353461c83d51a22032c66281450e461d244ec82f11c4a00dc02d8aab0b522a945508aad03762abc6f4801d08a23a7c69286b708d63ac423b8479008629346278e5f0e5a02243a680870b7e390403280611002019c35a8ec5010200a406982f880872aac11284f50085007e5548aa110122ab400f89a10ca2045204ac0790a5d024e0a1884880db38ec1fb806c811b1a34322891d09a10096012800a811334945528cc50d6e0af2035c06b11ce04a40444069954a2a844d28069018501b6175806c80ff37a44db807e80c338ec3948adf1c9a393c1f3856112ea10e403040879bd20232042c0f901a101fe175817680c70fdc031407d90020c6c2df805100fa1e22016c02d154101f64858073009d01ee13681db1bbe093203cc3d500f22a9a014cec7005101ce7638a8480df377c36540519d9e014202dc3f100b501b64b6859e80c7166c2d2406185b601ea020c5ad0125005605f8040801b0054006405580323364223873300aa2a9a02ec30b00dd0166391806e80ab27b4356802a804f1ebc4dd88831319009645388a10a25007e5568a65122a0e2a00ecab1156611aa00dc883003d006600e8aa680230374030400f954220242ff89a50181002e550806300aa002c540807f0b4e2aca005cab308be3b3c00882eb1bd2003c55982251a96375461c83d51a2202641e18597004e01b45538cd900f205ec457896d15422aa402a806300e6089c5578e9f0e7e286c02e8e2708d6006400084630f42092c5308a5b0f4e002c00d80251cbe08a4115862710c221e44dd8367070e0e5402c86f280e72acc558846a804f2a9c550805500e62aa4000802680b32a9c0d5829d02f211dc23084b500b225e2013c879004d01ce559846a804f0044031807310c22a8455480550ffa19fc013407395662ac42354063955201540018aa680bb29942424055801e2aac1128ab280a72a9c66c806280232acc22f805500222aa40298a2315421ff432889ad001e089c557868d024a29940d340559552014c0018aa680a7003c555822515650046559845f002201f45558aaf004b2a8455285ff15521ff44d28055018228aa008caa100fa2aac0438ab30022169c2d7807e80232acc00787c515662a9c0d5845f1d3e2abc03e8d4b1baa30e41ea8cd900f2141402983c30d6e14d47678e27001e11ac27f8477004a017c69280850546176420889d91a220ad405c81d1039a18f411982bb0022037c1f88d37138637740ad8e5f06ea282c00d402595662a9c0d5845f155e11ac5588451155214d40cd8477001e155c2318aa100fa2aac75884ff118a3a7c6a58dd518720f5466c80790a0a014c1e1868d1d9e389c556811d15ca1d0c0bd8d250f4e2b142ec863d1bba056c688805d07e201cc2088375039a282c3f9802507fe11ca043c07d15522aac0018aa680fb2acc112800e80ef38ec1fb868e80eb30e45508c4f0e5a12ba039ccd9154e2a8439680a080c71adc0a7401b955a389c00d4027804e00ba02aca39107a1262016c6510d25003e0078ab2804719141a8401380462a82007c45f155200b4557873f08c6004c2358ab114361e842bb8aa1001e1cbc2d783f2801f2aa40078003154d00b633b8aa9001e2a844d28aaf00262d5453f8a7d08d6))) (q (q (ReplayFast.packedGroup 6 0x2a8414e882304c5006e001890d1c4e2aac553845f1d3e352c66c800f1bd230e45508c4f0e5a02244db808700c602dc182800d803a117c55784511d3e002c00480031376218423580011d6216fc028800d009e01cc48588011cbe208c4c3862a80272aac55380090356002c28d80031376007443080010026075c00888790c55004e0048aa70016146c5558001003a117c5578aa10ffa06ac00189bb10c2008448d801b0c361e544ea803b002600c40c78985045e18ac008822b069100865538aab0002003c00e8009000626ec4308387154e000c0058aa1053a208c1314019954e0024005800315420a7441182628013001400440019542000448340099566117c557800915550056550846b0001003e00780051555004e05e80e3128d003e007800b15661a1c553400f9566117c5578009954a2a8405d875d154a000c00e800f0011004627f832108c1003617c809b05c9001e0038aa6801300540664007800e2aca002c0050b522aca002cab312120034112847908ee2a9c01480110376001429a805f00160c6427f806115422abc5528a39155220241548299081200243e3867b08c617240c7864101061a04020800300462ae411d87e50ebe1b3c013400d9a2234940088cc300c22aa40058aa5055211ac7588463000a0c641ae801d155e114474f80031542313c03a89bd0d0200645538cd9037614d451c8013154e06ec0058aaf00222a9451c801915421a0400189bd00c22aa4154847908ee11ac231841306f22934000800d006602441c240139cbe004c6a68001001a13b42bb89de802730e41ea8d11019605143a480990cde187c1858aa10e5a00f41788aa9101201947138061003a0fd40378a110336004c3a18a9d00f601b200ccaa10d022b945544011800a002c3438aa6801b000c00e8aa1120a286c5804009954a17e4336400580220184005800509ee002423b8479014e0d2c1908333001a02441c2400995420014340800b063e397c442801108d6000c4dd801d1bd201947138c3907aa344404c80cb1552313c3968019154e33643a4802119860094000800906ce3494059803d00ba00dc514807d009234dc69c8743008a065c42a40258042330c00e800b000a33640478c3907aa34440658c4f15421cb400c874900aa1a04030831f1cbe2aa400882a9101211ac7588463044a37a455784511d3e01947138d4d00b227640b08037145201fc0ed8ceb0d760fcc2bb881f147201a2010c01d0016001400189bb10c22a9c14b84790696075c55084f70d0213cc18f888515520044404846b08c62abc01088e50a62290c01282610de600fc0e581fb031e19043d784d3004e259c2f987e314fa267401c892b100e0a42012c005110a000c4dd801d15422aa4235801109ee13cc005886100420d9c553829708f20184190833306960aa42318225155e0f241388085008e072c0fd818f004a007400280031376221418740258bce129c2c78835048213b424888330ede13ec0454021954e18440008411039609c2002caa915422abc012800510ee02ea002caa9044a11e40058011055200945538aa10d02008423b80a700560a74462846b000200143178083099a018455482a908c600745578023143613b42bb89de8047002c28b829700c22aa41548aa11012118c112801d0152015c1b983f30b1209042bb8097016a012c0cc8255083a0b640e982ab0cf100165508809000626ec00e88610bf2049c00284e10eba23b40968023110500ae554846b1542000400e8011155e000c14b82a9044a26ec430809d137e2394440887500562a8440485f900d604c43ae853a805700bc30d816509fa063c34b402195421a04010829d118a00ac554801100c20aa42358463003a2abc01a8a1b09da15dc4ef4035806a000a015caa915420044030801d155e00945538cd91872313c6618d110e5a00ac17683d5019605143a4846b1d6211e423b8de908a23a7c0328e271a9a293402c89d902c2397c01b8a2900fe3494021404995421cb46278eb1003a2abc2288e9f00ca389c0308d111552000c61c807f065a1aec01a4021954e0a5c550868115520044154846b08c6089400189bb003a21845578077009200043798009005e0274472888313fe2c040cb88ff11fa0082024cde9154200945538c391552330c557801d08d63a7c008806101661cb466c8c4f1a4a00f451480651c4e00dc1ea8d110132032c0a2874900ba3ac423c847708a2353452680431cbe01fa017c003003a218455485890099009623c847708d6089400189bb003a2184554800b1542146c0d8862f154e00944818001070d0096553800b0362007428d862f154211ac00189bb10c22aa40128001070d00965548aaf08c611ac00881b1003a002c28d862f154e0a5c0128c3907aa344404c80cb19b201e43a486b7011e06dc02e8eb108f211dc6f484511d3e019471380611a9a293413880931cbe072c01b8a2900fe012416b89971a4a00ba024c003137600744308386805f1d0c259402595421a04572401188d611e423b8225000626ec00e80611552002c5508aa50d020044442832106960ccc553805b005e240c0068001012200941b3402f98720f546888099019633140a2874915522a9400e8067154e1adc66c82bb036e017400881b11542290c030800b063e397c442851b08d63ac4231800310c2) (ReplayFast.packedGroup 3 0x66a58c3919b2025403c8d110e9227640078de900122a9c35b8013198a0aec0498a291a4a014c02c80030042243471380370036003c6a58c3919b2025403c874913b2002455386b70126000c4868e27006e246c02c801d1556117c55789bb10c22a84235800100462aac55380010546000c4868e2708be3a7c5578aa10ffa352c00481ab0016146c00789bb003a218414e802d14860044411849f021e221411580a31cbe01c41b380170e9a003436180870b12253434b83750482129c69c85c30f72067a011c8e5137e05944c2887507a205641ee4021801e2a9c00e8003155626ec4308001070e002455380030016)) (q (ReplayFast.packedGroup 2 0x2aaa000cab3000600040028aaa8007117c5574001800600045568aa1121a26844dd87150016259c0008aad000624340058aa70012000400f4009954a029443440019542000434680051555000655980010b4e026c0018aa113761d4a000cab3000a00745558aa7001e000c4dd88610002247400a8019070d) (ReplayFast.packedGroup 0 0xaa9000e2a84000868d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000004040008000000000000808008000000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000004040008000000000000808008000000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000004040008000000000000808008000000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 87, 99, 107, 159, 174, 182, 205, 207, 219, 234, 242] 0x404000800a000004040008000000000000808008000000090000000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)
