import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15787e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe619431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a2644a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61dc39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21e434865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12222408809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c23827) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233448851)) (.fork (leaf 0xf21dc39867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc4782f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3582f) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b634c6589b)) (.fork (leaf 0x10f18d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xda19426845)) (.fork (leaf 0x17e2dc53837) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2b45588d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c48821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5d03a)) (.fork (leaf 0x1622bc56891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x11718f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b9)) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61bc35863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee35c69857)) (.fork (leaf 0x18624c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc59893) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1ee1dc39857) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1e634c59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb215c2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13225c4a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e234467891)) (.fork (leaf 0x1ea1d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x10e1a1) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2e45b897) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba3646a895)) (.fork (leaf 0x104a07) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3446788f)) (.fork (leaf 0xf61d439833) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a228448889) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d454839) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18ff1862e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619c31823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2744a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61cc29833) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x10413f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023e470881)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a23344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2dc53837) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca19422825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea394718c5)) (.fork (leaf 0x16e27c4b817) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xce595242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c64859)) (.fork (leaf 0x19623c45883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422744d895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35469855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7506a)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1111a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224447889) (leaf 0x134838))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc54839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x63e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61bc3582b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be35c4b857)) (.fork (leaf 0x19224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc59893) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x87)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11018f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(finish h)⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde1a433847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b633c6584b)) (.fork (leaf 0xfa1b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c62ac51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be3746d89b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc59897) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021f43a83d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61d439833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13625c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be33c6384f)) (.fork (leaf 0xf61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1131c5)) (.fork (leaf 0x1d21a432829) (leaf 0x11f88e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23a472869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c69897)) (.fork (leaf 0x2022043c841) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x15222414809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x118a2f)) (.fork (leaf 0x1ce1a433827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f478881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2dc4b837) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x112a23)) (.fork (leaf 0x1622b45288d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23646b899)) (.fork (leaf 0x13623c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c32829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e434839) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x72064)) (.fork (leaf 0x1622bc56831) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de344678c7)) (.fork (leaf 0x1021c434851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14224447889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45b839) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bd)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda1a432845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce394718c3)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b4558a5) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e31c61847)) (.fork (leaf 0xde1ac3182b) (leaf 0x120890))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1be35c63897)) (.fork (leaf 0x13224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59833) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x85)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x104139) (leaf 0x1d239462865)) (.fork (leaf 0x1722644b889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d432835) (leaf 0x129822))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1181ef)) (.fork (leaf 0x1c629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2744888d) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x720dc1a833)) (.fork (leaf 0x1722dc53897) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba35462855)) (.fork (leaf 0x1021f43d86d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c456891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625449883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b5)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31843) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762b45582b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61b43584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ae34c63897)) (.fork (leaf 0x18622c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023c470881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ca38c62865)) (.fork (leaf 0x10d197) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc32835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646b859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xee1d439863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224446889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc4c839) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61ac3182b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19226444809) (leaf 0x130830))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c634c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x4f01e)) (.fork (leaf 0x1622bc568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11318f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee1a433847) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ca31452865)) (.fork (leaf 0x1722844c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d432855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc35867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20230440841)) (.fork (leaf 0x17e2dc53897) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3d877) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x14620c11803)) (.fork (leaf 0x10e1b1) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe619431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e61dc39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x10e1c5)) (.fork (leaf 0x1d21a432849) (leaf 0x11f80e))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459893) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ce1a433847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023fc60881)) (.fork (leaf 0x1de2c45782f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2d45689d)) (.fork (leaf 0xda19422825) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x121892))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722d452835) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e434859) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x6604c)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be344678c7)) (.fork (leaf 0x1021c436831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bb)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x120810))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ae34c4b857)) (.fork (leaf 0x18628c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d239c53867)) (.fork (leaf 0x1762744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e234467851)) (.fork (leaf 0xf21d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1161ef)) (.fork (leaf 0x14e29451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021f43d875) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c456831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x12e25449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722d44c839) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c61ac33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846f8d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1b43582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239464869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x14622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ca38c628a5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc32855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e334658c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xced96242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646b899)) (.fork (leaf 0x19626c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xea1941a825)) (.fork (leaf 0x17a2d452835) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a31461845)) (.fork (leaf 0xe21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x79072)) (.fork (leaf 0x1822c4568a9) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de37c688cf)) (.fork (leaf 0xf61dc3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1171a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224446889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45b899) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x104147) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4c821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15226444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ce38c53867)) (.fork (leaf 0x17627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11218f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xda1ac32863)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xde1a433827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22644a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233464851)) (.fork (leaf 0xea1942a835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba344668c5)) (.fork (leaf 0x1da1b43584d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c62cc51883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x15a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2cc53897) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12620c09803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6588f)) (.fork (leaf 0xf61dc39833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x16625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619c31843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x116a2b)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0xde1b435863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3646b857)) (.fork (leaf 0x20220438841) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x19222424809)) (.fork (leaf 0x1762d4598a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e478881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2c45688d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d234464889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c678af)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646b859)) (.fork (leaf 0x15623c45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1422741081d)) (.fork (leaf 0x1722d44a835) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69853)) (.fork (leaf 0x1021e42c839) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x73066)) (.fork (leaf 0x1822c4578a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021c434831) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16224447889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bf)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda1a432825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce394718a3)) (.fork (leaf 0x10e195) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45588d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c63857)) (.fork (leaf 0x15224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1541a815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a631c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635c698c3)) (.fork (leaf 0xee19c2b837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10d18f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da39452865)) (.fork (leaf 0x1422644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d42a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1da1b435865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629c51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b448831) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2ec5989b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b7)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ae34c63857)) (.fork (leaf 0x14624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635469893)) (.fork (leaf 0xee1cc2b837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c460881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x114197) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2f45688d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b435865) (leaf 0x122814))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10d1ef)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca31461845)) (.fork (leaf 0xf21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b454831) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622a453889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16228448889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b839) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca1a432825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128820))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d232463889)) (.fork (leaf 0xf61ac2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1922a444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee15c1b817)) (.fork (leaf 0x1ea2d459835) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a859) (leaf 0x12c828))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5702e)) (.fork (leaf 0x1822c4578ad) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c658c7)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x11518f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22844c889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d432835) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2c45788f) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x123816))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6589b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba15426845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xf21a432829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1141f5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x109628b8b6a88432d6c4f08672883b0fc4253441996ca10b421a80ab08c6094220bcb5f02de132415843ad857a0eb220acaf115a90fde1d483a504a10fb60d58b5e87d700245518b0d167d0fa65788af306b10f9e5108a23049d0f46492891f04a50f0e5898b6a87830fcc28f43bf8cee2d6a1dbc99f076d0ee64ec89d116ed0ede4d08252876319ec5ad43ad857609321d0c123024a09421c9c513071f0d0c1a0824c87170cfc19e824c8597250c165438986260c641284387a012406215cc2b91c990df615c8e4a86f70ae4724436f8572391a1b5c2b91c890a061408d6a86cf0a046b443658502359a1a9c2811ac90d361408d62850b0a146ae4349850a356a1a2c2851ab10c9e1428d56864b0a146aa429b85363502191c29b1a7d0c8614d8d3c863f0a6c69d431d853634e2187c00b1a610ab61568cd8861b0ab466b430b855a3352182c2ad19a50a7e14f8cb6854b0a9465342f5854a3292153c2a719310a2e1538c9685073224141828b18f50bae1418c7685d32d5443f42db96b2175216ccb550b7d0a665ab829882b32d4c0ac427b84f621f45b242d5938a308c4e442d196ce2c4c44d8a5c859f2564165c9f313850b264398a6f11510b1e12c860b129e17fa08cc11916b90b1672f889d1cc10ae672080011c850ac60d38b5e855f09644b382a9810e01fa151c2f9007a0c02150ccaf012632c214dcd3504b634da142cd511aa605c63718b5f02e21b945b342819abe097c6b0427f9a42347c6798ba719e9002e66f800b05560ab468d827f19923364675800b055a0a7c68d827f1a3a34046818cf319ea339c66b82af198d09fe6858d09197e2e74660400b85620ae41568cdb055633341548cbd054a32b41518281050a0a6c150827f0016405c80a8c3c8017002c625427f84fe3162150c2a118c50a6e14d8c70850b0a14640428185023242151c2a3193d0ae66778cde85630ab4155829f1a0a341c6798cf519be33ac66c8ccb055f32dc6578b9519610a0e1418c6504aa319a141c28318d10ab6667825d19a10aae14f82a919750a7e15582ad053e0a2c1418c8b191a321463c8c7b18ea31a40bb8c66855b0a9c64d42ab854a32a2154c2a9054e0a8c64e42a9854a32aa153cc9300063252152cca104b2328a151c281053e323a140c285050231fa142c29b050a31ba14dc2a105363182150c2a1054640548098c3a8547002c62442a184fe315a14fc281051631f2140c285050231b2142c29b050a317a14dc29b053e404c8088c38853f002c623429b84fe3152145c281050631aa140c28505023172142c285051640448078c368517002c622428584fe314a141c28118b60a0c142900d201630ca142c00b18810a0e13f8c4e85030a04141900f201a30d2141c00b18850a06628827f96ae3132005cb53187d00260048be5001509f60048be3001509a60048be10015098e0048bdf001509860048bd70015001e0048bbd001500160028b87000d097e0028b85000d09760028b83000d000e0028b81000d00060008b7f0005096e0008b7d000509660008b7b000509560008b790005094e5ac8b5516e509465ab8b5316e1093e5aa8b5916dd09365a98b5716d9092e0058b470011092659e800a848f2cec0054241966a002a11acb2b001508ce593800a84432ae4005421f9146001a10dc89f000d085642e8002841f216c001420d90ae000a105c855000508264298002840f214400142059096002a101c847001507a637f800683cb1bf400341d58df2001a0e2c6f5000d06963798006834718e400341a18c6e001a0cec635000d066e3198006833318c400341958bfa000a0c9c5fb000506462f98002830f17bc00341858bd6001a0c1c5e9000d06062f3800682ff1794003417d8bc6001a0bdc5a9000505e62d3800282ef16840014175800e167c0024173800e1674002416d800e166c0024167800e16640024161800e165c002415b800e1654002414b8006164c00041498006164400041478006163c00041458006163400041438006162c000413f8006162400041398ae60022089c565001104462b18008821f157c004410d89ce0022081c4e50011040626e800881f7136c00440eb87da0022074c3eb0011039e158800481cb0abc00240e1855a001206fc2ab0009036e154800481af0a9c00240d5854a0012069c2a30009033e150800481930a7c00240c384b60002060c259000102e61298008816f094400440b5849e0022059c24b001102c60c28004815f060c00240ad83020012055c17f000902a60be8004814f05ec002408182f2001203ec177000901ee0ba800480f305cc00240778292000203ac145000101ce0a1800080df02e4002406d816e0012035c0b5000901a6059800480cf02c40024065815e0012031c0ad00090186055800480bf02a4002405d814e001202bc07b0001015603b800080a301d4000404d80de0012024c06d0009011e0358004807b01a4002403980ce001201ac065000900ce031800480630184002402f80be0012016c05d000900ae0198000805300b4000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2daa33dc68f16b919e612c85fe8cef1a4c5ae46718d162d72334c69116b9160e4048b6088df1a345ae446990062d82190c7ff16c100260048582861711a42378b74854f0c841858d291a56348468f827f0cd20c2c694827f1a3e348469586991a16343c67c82a719bd19a65ad812b1a12343c67c82a719bd0c2e18586690ce20c2c66f82a719f6338418285f505420bd4145861705d631cc5c58c748ce30c2c67a8cf919be0a9a334ccf319f2337c153466796c2200460588048ccb2d8440c857c8cc70e6c1fb8661874e0e8c0dd81bf16e90b0e4ed82d485830b04161824c8bbf2dac58a87930bbd197e4e18c211391190e5b48643094d19766ce87651b3d196e1fe824c8237046c5ae46178c2e321a259c4b31fb919662598fda86170c2c68a42a1854232ca2fac5f5198508060fe8bab04010c6e759831b1d69195e6f487df1bd5195678089a31e05194e6f487e51bd5194612283e10d12045a327c9e10aea2714459824e8c9b389c1228e248c9737dc6f48bbb1bd5192675989271d69191e5ad80ef174203b2322c8131001190e45c89c289972aa42658b668c830a5422d463f86022e2417e463d80ea01cc158463b84ee0d622e8c05b0ba22d7231ccb69081218de26484a08c6b27bc4e143d387a610e416a41af835e2d7a319c245105a20bc5af8b5d09ae0164158463182d620b45af462f96ca2bcc13b842c8c5b2dac23c8b7715c62b5a250c4a9179612821dcc3b9139103de5b282770a7610b2079cb5b01ee2e24079462b96ca09dc295842c848b2d84315824510722d7a315c83d16b918a6313868a89bb13745b5462396be1b842c745ad96ca0fe425a842c861f09542d642ab8db21f643e7429f929e252c127429b96ba04645cd811e850b0e9c1d18b748503271c61289c28017188c3148281050a0a946a7829b0016337c14f8ce7061e09fc67e400b861e09fc1558d011a32002c69946298bf635e2311cd7b1b110c8e2fd8d76854b0c8c311830b1a320a941558d028c4734bc1858d131a12342c6968d211752347a185c2a519fe337c153c28319c50a96141829f19d10a0e18586230c520a941538617050518a61508cb48c4717d466246178c2e2d7464185d11909185e641805b1909185671980071c69184673680051cdd183e73d88b91cf918063008b5d1e7a0f8479d46019e76281479e45fd8bfa2d947d68a9b1f5d17f67d684b71f5d12ce2598fd90a623f5a259c4b316c90c367fc827d1ff50ab6800800920050aae14f8ced055a17d41558cc8853f0c342fe82a1053d17f62fa8cc68bf735b45b0870d1add0b1673082c516ce0a5c72f45f98872093c45a89c28bef012c1f642319bd208c46f5446196d6118421c8ad28beb32fc0528cc08be7347c69086ad0d4e094a2f8cead1d823b0c7598eb51d4e2f3c74f41ab8b5e19ca0d3cb6b15b22b6c4b1846080f72d7c0d3807b035517be129825d04a117b614782c104c917ae2d9873a8bd318343d745e794fe299a2f2cf9108da3e4a2f1cb65148a306452345e186660ca412845df96d62b4c6138ad88bbb14c45b245198a322daa2edc39501a60e6a2eac70d16c114c6577853116d5066e5ae868d0336174e34b82528b8f071c0e4824c8b7f0c041518b65086a10b407280ab04a116f625884b916e916de33c8b5a8b57206407945a98742094402080f88b4f072403f405b8ba6016c5af446388c6119412845a588261044126419b96ba1a340cd868a8b470e2417d45a18a560fe428f459f94822d922cec21904a1166e40c881d16b60f3404880ee8b3308ec40045978d521aac5bb459594e229b45358a6f04a61a8c3528b768b273e445398f928b2326cc4db825283ff07ec5c881fe896f12dc5b4458f8e9e2d7a2c6cb67051a118c22ac45b175a1152269c33709a5162e4f789f916ed12562a784948b1325944e145878c1219ca2c2c7750ee22dda2c0c7730ef22dda2bfc07b04a110e64b284388afb2d84384879b100115e63c8878f0aef22c4127457592c622c44e2456996c220642b4457392ca27122b2c4c70ac915c65b0882f0f2620122b7c819100115a65b08705106a200a2b3cda31b6d08766f4821d1bd5159614a83108ac72d9c36f85448ac32fb4349411d823a2d722afcb610e0a20222aecb69080a156e264852688f32c1423c45518c02110a2a3cb5f03622eb41f6454596ce2c541f3854194c2307453245358d861af2299cb6909422f6c252452789422da2291cfc104c63f0a273c9e109cd148678083ab1e05145e08f8b5c8a230cdc28b40a5814a18a45ae45039dae3ba227ccf4904c23d2a271cfe309c513c6202851289df0fe428a44eb96ce224c10584da89cf22b422644e596c22012245c48b1fd9138e2458fea89c329b45358b7689bf2c345808b7689bb14745db851289b7298c5b341c58e6a071439944d38a56145a0eac1e503aa1cc2266c52f03961462262c52f0a31130e5af84d107d912fe7c884671f2512ce7eb853d1fb112560e5851e89173f9c1348fe889031e743cd824e88f70f9c569445d92c2117223ccb1116ed11863cc8797049d117e456843a88bb257c12741b183622d7a226c9fb138d112e3a78c070ea1112644e8b66888b2d6c40c8420888725943cc85fe887f115c5e48458887725644f989cc8873258c127442b8f262daa213c2690ad1055e0ab86cf16c9) (ReplayFast.packedGroup 6 0x285450b824e8ef7204c2ea85828ef318743ed87d5180a1f423b3ca150ecd1dd60da81bb07ed1dce5378a7104a51dc62ea856e8edb0ffc1f8840516ca2bb433f476b90d218123b4c2450d5514c6298867e8ecf21b4302465b89462ec425543fb87f6196a3b1cb1516cd1d7e13586a48ebb0a4c352475996d614bc0e785188a2714bc0448358899b13345b541d196d6153c28981d303a209323abc26f0d491d56207840d04991d4e04883588a7b14ac28f445588aa2d9a298c5310a7a2d923a8c03f031600da3a7ca1b143a093a3a6c5211e1d1d265b0870510261a323a1cb610e220c823a0c4b5056e129a39fcedd1ded1cf676e8ef08dc73ae476746dd858a3a8a36dce8f1d4518567478ea88c1f185430746d79bde3812358cdef1c1519362f78dd88c8b37146ec46179b8a377a2ecc5d91b6d18466bf8d96863b0c746c8436b9afe3642193c2f50c9a3aea17ac2c50c223a92162c2c505ea0c9c1b58e56858b0b1474842f58bfa0bd43718e1c8bfb17ec36e8e068bf717d436d8df08beb17bc36b8dda8bdf17bc30b8dc68bdf17642fe8db88bb30d342fd8da4869b0c741a68d9285530964009838b05510c76192831d1b01158e5b0818d0c890cce199892d126a0ca42f74551828e050c2b1452384b2186c2a843e5956222121c3cb330bb10d9e59886b0853b0f9414e428385060d9a150c2831a1e0a842fa8d26864b0a0c19283871a2112ce29184b28dcf148c37346018c021b9a397cf8f1f3d1cb67c68f9e8e573e3c7ce47299f1a3e72392cf651ef51c8e7b28f788e3f3c9c1bd471d9dfe3c52386cefd1e291c0e77f8f128e033bf478946ff9dae3baa37eceaf1d891bee7588ec48df33abc76346f79d623b1a37ac3651d350ae670882b88de7384c15c46f19bce37ea377cde51bf51bb66f38dfc8dd736fc6e8400b801636ba1b3cd0f06490a0e1b3828319c90d9e6708cfa855b3fc415643499fde0ab2191cff11fe90bae7f78ff4854b0a946cc400b854a002c6cd42a785d6360a152c6eb06460d9c1a482a7054a3532375c2eb1b0d1ba61758d84855b3fcc156448b9fca122a259cfd509651b9e7e984b28cb33f4432c46e59f9e1962291cfab0a4518067d485228b773e942dd437d9f460df21bdcf3906f50dbe79b836e89f33cd427c86011e8513e627c8f508c9b3a84308c2c51d190d9672e836486a7396c1a943459cb20d12307ce55064d0b161b5860f0c22394c1628e628c231844738460f8c1e39fa15cce2305710c7e710831e860b387c18246159c360bd21b5c6e306d6185470c864d1c51185630a8e368dc7380c36ecded0db7375c36bcdc30c2f36d42fecda10bf7363c1a6c31d1af90c9669282a0863b17d42fd834d064a351c691831c8bf717ec6b845f59a1a0e1e6708cf6851731d4145430d98e60a2a156c387055a0c347ff42ad855a401a1c3c3870bea0c347fe45f5855a4012291c5231f7e17f47da45238a463f222ddc5bb1f7a17f47d945bb8a463f1a1bec37d1f7617f47d8437d8a463f121bdc37b0c023d1a1bdc4f91ea90dbe1b786011e890dbe27c8f5286cb0d941b782c51cd50dbe3088e7886cb183c743435386a60d941628e6886cb184473b43538c1e3a121a2c34506a60b1473343538c2239d21a2c60f1d050c9e1938345058a39921a2c6111ce50c9e3078e8085730ae4193864d1c610c9e30a8e3e863f0df418f864d1c5d0c7e30a8e3c860b0dec182864d1c590c1630a8e3a85eb0dbc17a864d1c550bd630a8e3885d70bac1b282a71a960d12175c5fb1ae90a861508353064e0c7c6a442a18bf635ca145c3050bea0a8417a828b05d6185a205c5bb00862d6a1ffc40b16ce0ffc50c8b648b4f3edc2658fb887c328141f08b5c87272dac2a5839282d3096404e85a6829b096c0c481690299179e5b3888d0bcd181600088b51126217a2ffc2590c0a17fa03fc259010a01fa21acaed16ca2bcc13b84348c832d9c2a586408bdb00042f645eb8ec217aa36ac259017a027403f462f8ffe2d822cbcaed0c5d134e2698b6a8a6b096c29a459594d629b42cb859484cb000413683f504c9161e5ad85868da709642ff444384b2110a15fc2bf059d0b2600282c8894312845b4439d87362f241ce42c78f120b1a08fcb5d008e00c408f46d1873e2e6c1cc467596b619d45f883b08177097405d451b8a362daa289c51316d5147628e8b6a88a311445b346cf8eae2d7a364c00110bd1b161318aba8d7f290c5b246bd94be2d9a35dca6716cd1ae65308b668d6f001445446b594ba2d9a2bdca6516cd09f613e857a8ce719cc5ad46b38cea2d6a355c80516c11aa64008b6087d727e41f546a580020992216c42d16c90fbe12d814c84c309841f746a384be1c02350c25900fd03b60768b5a81df03bc5ad40f181e22d6a07ac0f516b500de12a8036835b06b45af42b3800a0aca34fc43516c910c62188b64885f10bc5b2443388662d92229c45316cd116e22d8b6688b311645b3445788ae2d9a274c26309d106a60d48b5e80e3000c03844a989522da2251c4a316d1129e2538b68894b12945b4425784b61af2003c00704ad12ae2558b688d3b29145b2469b948e2d9234bca4916c91a4e13e8b388d232b645b5468f95a62daa346c80716c11a2e51f8b648d0b2b6c5b5468395ae2daa33fcad516d5045e08b8b5c822b04545ae45158a2a))) (q (q (ReplayFast.packedGroup 6 0x1dd44168b5e923b091441681ae922b284c56e4913903a2064076804116b524165b0824511e71e4c3d448df80e624145b0878b0ec60fdc5b088130f1623cc2578b6511bd24160fd81f9016e12c414248ff96c22b4421c870b0d51237e5768b610f161d8c409825b0f52199c35488ff16be1c2c509803908722b7246dc8df16c11d8e5b0815f11be2d7a01cc16b0ec500ce0198489091e0d2c1a78b610a0e1434431803916c2024c0488444807302445ad88db00721e4c5b0403991322d741fb866716be012c471804d007222f247fcb5f048a2d9c31888af035e114401880d304a123e602588f5847e0ac2479c28511d615c45ae48eb96c21ea4333824516be06ec2fb403396c200cc431809301222d6c2dc8420888b2d6c2dc84448e8720b43a148e994262c4c56e48e78cce1aac12281b091bf20b43a442f7806206ba019c5070a1a237c473849f092e0d2c1a785070a1a23a45b08033007200b440c879311c500ce5b082f7009a00cc431879311c523a646d83f691cf02445ad48e58146045a471c4e50cce09141f648df86960d3c18082a301c2094446d809116b5236e5b0879316c2206435486670baa2d7c0a7815f07dd23661ae8361011209ac126445d9626117456e48d79d3e3af475f86491d161b6a34acb150d1d174e34a85d291ab2bb41f488d384ee2d92468c277096a0be2237cb5d08de2fcc33448cf915a27844e340a983f202a40fe48cd824e04a45ba48c9866a0a4c3af48c5896a2d943668a9b0e65230e54d84a5056d13be5b5852b09dd23065b284b501ed11ee5b58b1508f51d665b588c108261d642d248c196d614bc28d851d039a0e2a3acc38b0eb122fe13f832510b2342245ec2f717960bfa435c86b06ad21be04888a30a7621ae5e88358909f0cdc403c52f06b102e64fd89c2816702e405983ec9003097c129430d90020c34427480196ca0c347c5872f1116200238fc30d10d621bc7618ed51d7a201a374c30d1001183e435871e86fb0c341be44f990d613e22d3c5a70dd10b16404860e8517169c404828b058a3aa21a2c809068917ee2d3828b0bf6382a1a9c80906a51bd640486f4854f169c15342a58b4e0a9217ac5a710120a2c17a46dd8516169c40486dc8c9b169c145864c8beb169c14585f4864f0a2c2d38809064e3b3a18ec28b0b4e0c722fec5a7051617f2455c28b0b4e17ec70245d98b4e0a2c2ec434d8b4e0a2c1a643258b4e0a2c192427f8b4e0a2c13f45ef8b4e0a2c2f78dde8dd7002c3754601861a1802259c30d09651b9e18686e68b770c342dd472590de1c92391c86f0e450dbe435836e86f721ac794837a8fe721bc7b0476190de3d8a2f5c5eb0b661d8445547f18fe61fc412948bb96ce094c3b9888d09b511265548526852f0a5c22448af899205ac158473b8e7622ae5ff8734835306a45d881b086673acc1998eb491532da4268818b0a4d229e6f4822f1bd5229618c804105fd228e048853b06ad22865b58793162e1a3a44fcd210d32347a421ced90a42210a44ec7731426150244ccb610f262d842b8882f18121ffa445cf991f36164c7bf8f84911316bc443c8230e6522167c8885b1f25220e14585a7069a159c2ec865d1b19220617d8315862a0c5c5ba487f93ae271243ecb5b01e22e4407a487b861a3e2c426872f0dce16ec43cc48b0dca138c4324283905e1e44141447794e611dc5b34863903202445ad400b8b4e35ec431800a90df2da47ab83ff1eb1169e6a181571a890c362d38b6885170a2c205830c90d73cb479583ce90cb3fdc1564863854e0a92430c6210cf117262e4878490bf2d9c14a885d898e114242dca8d1516094a146c28d074a1b4242ccd210256347a10dc21b0af5215e1e789ca83372d7412985c5033521565ae86950c3a19ea369c6210da512de25b8b6485230a44352444b88962d7a10dc21b0d69214e2288459051a02bc12848079da63b9c77c880690a3021c36a484f9f161cbc400884d9f323e6c25f8f7d1f09212e6ce81c11b3d21265b3816508ca10fa423cde90fd237aa422c65d1b1a0daa421cee105433bd478542838c421f2a13fc28304fe0a82420ce931d4d20f66ce876f1b3d0ece78083b31e0520ee7b88f848d9f2d7c31186e10d9d20e66e08dc88fdb37a43f68dea8b233c042c88f02906f0a4c2284821812e02ea367c1810d9d201e38e874d0e3e3c8c391836f100d1f5e3eb882088ab11545b348338b9e2d723f0c7d90fc105066908d1f027704ec0a0825088ab0a4c22a44d589aa0022412c88b133920863ee8b76903f3be478748099c9e09e472841858e66061439c48078e523d8c40088059eea200e7c48f98877b0ef412848018c0216ec24586e505d6138c1a447fd8fb6094a3fdcdc91bb9196e32d8b6883d3181c33c41a583d206943e947f98a5e1452086c10d16e9177640c87d48a7f14fc2ee47f7926624bc5bb46cb96ca1dcc36547f5899612923f5c9d513ca13823f3c4cb09a224423f2c86f0c091f8e127870f061d1f8636c87d28fbf204c3eac705101514c629585308f9309d41d283608f7f1e743c6878509011eae43a868a8f530c8460486aa8e232d7c55386228e1f1c44387824e8f4b196c5af87a38e26128a2a0c54116cd1e862ae8b5e8f1b1c2c384824e8f0b16c4187478182d60fba29ac7090a691b2e5b286970d3621cc36582528efb) (ReplayFast.packedGroup 6 0x23341e483d904c111765758914807301dc0198b6109e6141c27e850d0a161e4c01c4399879e19ca09ecbbf06b900e601c8b6502a600e409e42f789a21d0209ecb6504ee16b201ccb6116b61d8c479825b05ee0fbc09e8819007223fc56e413d95820b545b08763027a1ea43348b6685ef2d845ad876300e6206433386ab048a0e645608aeb029e117417b8b670cd20b5222ec25108ba0b521cccb5b11e60e644158b6116b6206435582450cce01cc3b1825b05ee2d9c47f82cc9057053c1284669905220c43f5445d879e0d8413842f796be132417b88ae87732d9c264845087332d8440c86ab0cce2d7c354807304b6001423a88f914e20e645b0881901920ee412d88fe87330e640bc843908ba2b741cf86d1048e0f845ae882b13910e661668959073e1b443348398905720ac3f54669814a0f845ae85d30cd123e65b384c908b111d623a8a7316cd23ce5b08b5b159e23cc3b180731032054c33386ab16ca2d7c1228a1316ce13244578459035e11d4055803104a123ce5ad8acf11e62d9413b85ac91e71d8c509813d16cd235608a8ba1022d1e060c48780912b0f3c4eb835c80ef01dc567850709fa225446a8b61105a1ea246ac0751426054c5b2407596be01cc03a8b6116ce132422c84510156035412887a9048a0bdc31e489580ee2b3c5b0889503122d7c41687a8912b01dc27985070a1a04f45b38a1316ca09dc2d64721962e2b722d1c2970da109ee45a86c9112222543684077806613cc285827b00ee168c03b8b5b00662d8427985070a1a142c4798b6116b6206447c8ac30f521aa40a98b6515d62b9456f81570d3a2a3c39088d506ba024c33983b113aa08144188b7691f3054c16948f3903223cc0c485d516be20b423448f396c220641f7813d02e200e42a045a396b6096c21c827907730b5416183cf06c100e6565803880ef23e403b83b904f2054c16943b991f209ec12d843916c2141c28683b903122d7c3c9882d0f510ee65b0813d059a2d9a067c8b5017101de47c825b04f610e40198b6109e6141c27e850d0a1601dc47c825b04f610e40198b6109e6142c479815702a62d94169869b10da2a3c54a848115ba1ea441483b880ef24742d18077027a0b345b3407780ee127c06783cf05a9247612d84390932275c16a449986c22e4c1ad40cf87de123c24c83010546094406782cd08a1168e5b084f30a0e13f428687930b462b7448e8813029e1aa42ea83ee923b053c0ff8b1500fa02c422c849907dd23e613d803309e6141c286850b15862af45b088f90f5224745758b6502a606241f7813d02e2150248ec82d16bd23e612d83d301220d7213dc03309e6142c13d8ac3123a09ec55e8ac30a0e14345758b6116ca054c3d488f9031220b45af491d922a2d6c0a2813f0add24561e6809106b915be5b0878d0add23e61f7813d02e2150213dc145027e00cc5b0850b09e609ec3c98b6084f71e34354827a91e70f341b04589828a04fc2c48b608773091c4a68b0508f227bc1dc427b90322d6c431827a91bf20bc3e548d5879e2efc339809306b51efe1e789c484f70f341b1835d04f609dc169c2d316c91dae051839a8ec72d840c48b5f1032199a3a4c0a316b900e633380388e871d0c5b0403980722d7a2d1c07300fa1d8c0ff458990261e34354443591f22d7a169c6bf17fe1a5a166c793162a2b720a8c003075e094209ec3ef16c218c44794101856e168a07dc14f042e07fa059c16b08a1016e0018252806702cc24c88df00662d8427985070a1a142c0a880b311be00cc00e801b092e096c5b0856b0ada016c24c856b0ada13cc28380fb04b62d8440c88ff000604043828b5f120a012c45784c1050a0b5416183cf10d609e416682d282032d8440c87930d5103ee44c8b5c80b72d6c1e68041027a1c14330828501f612f4080892106062d9c456827716ca284c2c48b5d0742191c48980710b3223fc02d876b0f7d04f65ad8041079a2d7c2608285027a08dc0764151924a1d245b0892504b624743338b5f09922d9c1fb893902be0fbc47f80ab02a22c5421a891516c91d265ad83cd04b60fdc49c88d5127a24fc3a4495196ca09dc2df494589820a124a0caed15b924fe5b0881311fd24f65b281510c551d263a48b5f09922d9c58a8914924b1e2c49c83f6923b20645b045f9859e27cc2e4c8b70bf11626456870513f617242c485f88cc32d6c09e823701d90b4e3ba81b0859b2d9c3828b5f02e201cc01c862b113a284c29186050f1902ce46f803304b62d842b5856d09e6141c28689251172127c48e83f70166206447f80b905aa0b0c5ae83cf10d60b4c1668661005e011c3c988e28cc32d8440c893d127e1c143308b5e927f2d843c986a8927b2d8440c807100962d7c3c9866681672d8412d8b5b079a0104059812511322d72059c91301da23fc05c8b5d127a1c145af890500960fb405981bf050924f65b087930d511d265b0882d0e9124ee5af81ad171a06ba48ec91d1273053c1f7807d03f524765b0878b0ec60fbc053891d0f5124de4f089c49267054c216492f96b601041e680f4924f1754253492596c2129c0c4807516be1c4c41687930e921a3440e81f8805b00b414d4923847607e2490c32f079a010417d48df80662d842b5856d09e6141c27e850d091e122446f89230f2624843d4492387460e9c2de4921923a)) (q (ReplayFast.packedGroup 6 0x1bd470686fd063e140c3f987011d56264476087291daa278c37442c58ec20b12520c761063d1bce3b086f2947f1d8415c42f58ec20bd236ec7610db90c9e3b08326947b09441fb827106bd28ee25a8b68895b0fec25a84ac861b3df45b384f91f120c343978f710dd23da42c98f988c832d9c14a86410102114251cc38f084922ce5b48405094d15e645985788e432564390439f873e018c1ca4a378a9615643484a3596b627a42dc86728a6713442994a2f86760b5220acb6b129a1052516cb6b12b21a3a03fc1cf0686027c03f4a2b96ca055423284329453195477648399bee192c32b8838944f2dac3c98b110d0524d629d81f888ef11d423b825087ff0ffc5b445e3897612d42f147399b3a1ddc6cf468b9d6624d475a4529843a37ca0f2c4bb096a1a2a0c2c18503ca1ce213ec52904f9289645b85cd12211af65b386b5185a1af250fc9d7115a273250dc77f11b5280e7c88f931502280a50cc143027e17e242ec00504a5131e5b3885d098e116e040845a94232d942d684b5141f02ac34f4a0d96c21e4c4fa47ef81161fba42ec85d16cd0ee65b3816f077126265ad81231311282e36f825694130cec34747dd96121f743e747619c2e08ec70a42a58ec20a945038d94854b0a946d54a079b3a367c6c68bb31b152816765833b1d91280e7c8805b1f2527fe5b286cd10ee27f634589f7985a167a3d5cb6515f61f6c3ec87730f56094a3d1c7a316c1061e0c38252816f07e405b81fa93eb2d84416871306410a1e14386a493e312d413682f88ff32dac1c587f893db00e415449eb8c1219e2032c06500d6017405d49e39dca3e6477c8f891e1e266c4154507853e141a433c867053e1b224e9c4391385273e4bf8f0b1e1a1954776873c8d0b16cc0c0873a837f253434241b7836e06fc1fb49459bd208ac6f5489d86be2e5c1b0468595d61a12378cb6b0a5a146a376c6f10dda37a46f58de1177637520d0c6b3034219ca342cb6b0cfe304c34248818b622372404c4cf12891c962de88808a6f0a145ba853706b51c8e5b284e116ee2bd435f460f8c1e1c921bdc37b0e490d161bd8722860b0c141a24761854a36b2392c7610e4913e63b08f7686cb13e47838f2086a70d4c40483651d39209e1a98e988fe70d4c74b44f989f21fca1b7cf2506dd08ee11d882716b5214e4298b6681eb2d6c092803901e913ae44e8b668417082c44984eb180a1aea4ccc3cf13310bde17b8b688ea714ec3a948af831222ba3f2ca150fc9270638285d50f411e963d28b68937f2dac5758a1315a91d063a08b688ea30af43a843f587ea0a4c3ab42a9801a0aa2400c53f15f90a4620682908f030aec20388c88c7724b42f08935100112167c88f930bca18ea02dc48500b510262048780835306a45af47a98f522d823b3c94b0ecd0ba613c82e88c23169c30849bd8c4a110a4dcc9db1391264e3c18992936f2bc434149b5962e1a0a4d9c407081209324d8c78b0cfd26b65b585a50a2926ae2d786b29353169435249a795d62daa2eec82d0f2617724d2c40516cd26664ed899893472da41d6899f896a128a4cdcf2306dd26665ad803f01e9251e4a38b6a932b1004201824c9327182c319411b96ba046c5c6811c9323183c391498f878a2dd24c6c59316cd262e196833116e9017602e806103f926265ad808b01e5261e45a88b712a52616785897f8fe63c7c27c497d903224e24b5c9530641259e5428f928b0336742c08d9e8b6f36740e18d9e825b04b434c8b5c870b0e14776406b80d201bc0fe406580ca01ac0fe43bf96b60efc5f385b692bf20bc405495d89922d9a4a9c7910f1e093a49fc97512f2167a0f2c1e504a51fbe010801f003216743f7488b8042007c6908d1f028204b45ad889f16b921965b28f671ee23e2c39786010916219427186e5111616ea49ec82f16b920765b0881d127311a460886a886633acc1988eb4865b3ad4759832c85bf3acc16f49259d662f3c75a437f86fe3bb2408cb610e0a20b43464577916615da28dcb6b0a2a2f5428d46a796c220a440886aa8ce32d744fd8670825704ac3538b5a9243181c3c18632923b038412848bf9baa195c6ee8df2910f16e4443445796ce132422b8bc911f120865ad8cf5117d20162dd876110091fbe1d088208b3b085c2ce43c9862a0f2222cc52f0a3d035622880d508b1194e4ab895b049d18ce4ad86250cf118c63188632867b37a46f586530fde2dda148c33d04d60ad41484915807e0be2185c12702520c2c1d0464b9bf2192c6ea8ddc91ff0cdc2a785a090472d6c41185c890ff253443f47078b9a1c1c40bc5af061d1fc642387ed04a518ee2398b748b932d6c4f085b90d65141e4ed89c489070f3c4f088bc88cf37a43f88dea85fb17244e142fb85fa2efc17d445d891e12241f64101896a040201ec03d009203b203bc3cf13b618ea03ac09f0d4100e605e80bf049900ce28380330071016e233848316ce094453f805a80732d9425a862b02a62d92019c50b09fa141c279803300ee00e440b845d16c21e4c03a882d0f51117622e8b61185a0b344a683cd01220d72479c3cf139120ae3b08f74902f142c2798033007201dc5b0850d0a0e205c22e878116ce30b4166894d079a02441ae481796be205c3c98b60902f2d8441687a88ec70a543684669902e2a4c34943d984e209421e4c4b10b7a) (ReplayFast.packedGroup 6 0x1b7c29a43f5866a0fd20acc15702b129de0378ab48a5314a455d45c196ba23342e08b7488ff1b7c23f48ab94ee3e4a23fc62711bd05a61d08118812b02240b44083812a020a162c8ab058911f623f847d04a12dfe04780ba812f2d74096809696fb1dfc40546b79be61ac22fdc3b70ee61adc12943058bf60c125bdc61f13392de64cd8b259efa2d9c5b28f670b262c92401c7291005223e2b3861689c720ac7b88f891f0a3e647ca85bb09c51ade44788750d6d0a86150836e95e73afc5794b73905e2d4a5b8c2450d1904e632b8df2821f04e40878b74873f0a541cf46599a4204cc68f44e389660df424586590646138c1564507828e141a09bcd1f026b04d409b47e18ef21f8412946d78dae0b1246ac8d516b92c3e5878b5c965b2d9c537888d0d752356051823f11a922ee0ba816702e622ea43dcf8910f61cbc7b88f690b262cb23ffc82f0ffd2dbe27c8f888817102c33942db8ba20b6a36bcb410dad272e7598eb50d16272a492c5430849016e540805a91af2bcc49288d696db3a9c5a74b63957608746f94b598a1a13cc0fc4b0396062d7238fca3f0dea1c7a43ec8cd10f92d5e7068a4096ab3e4423b8f9296a71dfc40a86aa923b013448e4b519b4e2b623ecc3430fb1144629785108f07182c3c14b4f9d7a2bca5a6c08b0711089e11387ce8bff186c2ff4b4b96ba150c1c688cd02352d264eb82d4968f07340e7824c968b0f844e647838f062182159c31305651f6604f83948da71e4436946a38fb21a8a5a1c5671b950a6614b82989683159c32246778c3a19da59fc65909c52cf674a8ea696773bd459ccebd15e63b8259bc22b000a1fc238fceed1bc220e47068a410fe637746f986fb1d56382476083050cf63a4c37f8ea70e3d2aee6e58aba966b00142f94b2f90563f345974abb9baa22fc6ee8aba96673bd44c246a19c120c12041c0830d412cc677c871d0e9a26444cd872910562cbe7c48b2d9f322cae2dd8878826f04dc5ba4b29851e1a92593c5430a4a14621cfc39f071117f62fe82c4964b1ca4415880390061ba256acf9115aa3e4a591cee31dea14847854b1d80a602fc3a84b1b849e172c18745c1847a04621c3c3870b8117b62f6824c9633027c1264b0f814623521eac03f006d09f611c83d504f924ce5b2852d12651b8e36e86e306352c3636d86e2961723545ae4b0996c21e4c4084b0782a60fba57eceb30fee3ad20cdcafd033510c62188b6496031e445804b03919a0a6a2c8cc050b21066e2c8819a960318944f548558b9a0c3a1d7cf01075e3c0a2c8c16702e62be20cdc855033505467808f03076605442c84afd82c205b457c46d38c121b4a33bc17302da174c33b8bed10a908ae6f4822b1bd52be65b387730d76150444686d904a52aae36c854084bb0974129404580760112554c6dd0dc529de53b8a7d16ed281614b86a4939724b4129492b928627cc4e547d78fb61f643eb892b04a517b61c785ec8dcb1b9427148838a7e2bac216430d95560c3215cca0515560ae2432caab10c921ee555887a8e3f2814555871e8ec32aa466f88828dd32aac37446e3940a1b8a145caa919be1d8414545fb99be2aa42fd46ff940a1bfa281ca050a051b7666f8aa90db9193666f8aa90c9917d666f8aa90be90c7666f831c8bfb337c55485fc9157337c55488aa8bb3337c55485d8869b337c1a6427f99be09fa2b3caa90acd17be5548cdf0bdd1bae55486ea80172aa40058dbf1ba5122e555848a89c72aac2714af3940a3b4a577caa91b792b665548dba8cf7281476a45618ac219ea022c045006d1ff65b5851d17721452193c7d90ff9025e04b811685eb2aa45028cdf05ea1b8c556832690f32aac373887895af08746ea4ad588ee097442d4ad38a7e02444354ac596d613740e6838e957737d46e086448773155c1dc4ab99552337c6bd85d8956f089c5ba46b18d620c124d8cb6b15da26c249ac153126928263418c2f14112ad607380b104a12ace01780470a8d2ac6036804912390f6e1ed8008955f2dac4a689b6955b249474f4aab95562d9c7ef8b211fc12aae7ef85591fc11dd66f1864a8a63091435541b78eea06dc142422f8a562dac29f853118621a0a115c22f04560942554cdb11b661e563ca8b6088631a7c5d58430954b04cc08b4a9f8b3a080254ccf0b14892a564158f88952722d445b824e95232dac1fc8b6b0a9e134a48ac3cd122929e61e68a78951b2d9413b85ac950b1b5c162410184a201040804a7f96ca09dc295869e94f709dc1804a7980820c0a383c8b70e0d29d65b28a6f05a529b61fb833706c529ae1e6886e94d3337c5ae8d0b10b20d32410c4bb094905360a9814c864b337c19288208a53372c6ee852894cf1fcc7554805933620123c4c54f066e14bc2128bdd09991e1e3c38789049d29961fc86f094c70e2411283148eab05540fd4325864a09fc44f8d0a8657206423440b396ce1d5414a80b2826304c4195826090df09dc4374443814a110a530cb6504a209d420c4a5f875202641ce4a5d96c220543334a5396c21e2c33345e19d66178475a4a5181460e5a526c3051be6382231dceb30c763ad2525c3cf05a9292619a824c948f0cdc4f14a4592fe3dc21cbc39517a20e5a521c84312fd278e1fb828d07360c7e04c825080d30d640348360860b1d8418242b98ec21bb46f182b91bee)))) (q (q (ReplayFast.packedGroup 6 0x21164bf8b3b1e151a4e57386928e8f2dc408a472593ee0792325c9fb15260a02027c2510712013c1884525847e105a165ca9305950e463bf882f0ef503061c88819018222e44ed89c50a0e252c3c6856f182211a2060c391103203041fc84d11782249c3548c1108d112b604c8b0a872321145ae8b5b00fe03041fc826d05ee0e360c58ba886ab286c1a8c081015e24ea1a3c1710e8e0ac2183c813124508a60aa83a083eb08b4114825081830d1c060412982c6084a060c2b701822064161894b129e15bc3c68c1108d103061aa831b108a2d741ee8dff1e2e15ac5ee856d1ece2d94685827f0b4e0a940058059095a3f342688b5b19ea216458e807f0f9e375459180c1052a0c1c1268b671efa06240e685931f42129c6bd82ef05ce0bb425881b50ec23a2c6e78dcb0a521bb46f0864b0d42122c5ab8e930fe617c437d867b10fa2e84094884516ba0f74256872506a20982094cb0b07220dcc1c68eed0252109453188b10a4a2d3c5ba8615046e2a14323864503ea370243ec4b105ce2d745ad8b1d00fe030412681cd169621f4292842496470d544228b5d16b601fc58e83dd17ba0164268831105ba09ac1268189094d25b66bd81b48e4b091411e87a90e4a1e54492464196ce152c32047cf96ba016411f8b22800f088c0038314825304a413045af9f4216ea255c16511f10cc61988b9286ab0d5420283ff108a2d7413c84ab170216ba342c535049d16be5b38b650a6a0b0c5b287671032253c14f87cf15261e342d78685061d1f3e4ed8b65053e16bc0d086730ee625b416944ab908a2d741aa8b5b163a01fc2d24355856e12b44228b5d0956030427181cf06a91f363e68c110f9d12ae1ee805909a20c4416e84aa92cf259c7c8487d96b60bb4258887c978720644fd89b91296253c417878d08d12c6e549878d049e16bc58d4065811601925dfc54916e92ef64c387a8908b21144a7894b0f1a20bc4fd8281130e0c822bcc94f12961e3414085790ffd2eee0e5854f084921164228c090e1620bc35580cf12a52ece0e681cf058103be11d881901dd21164fd8281130e1ffa1aac355068e14523c3c8130f0e1aa213ec4b904f906d63088b51108a2b62003c1b5000d28e60e5852d029a28e2314c82f0c5128e62a78a38895b2534256840507f22d9c5c48b64895b253425682c316b505a65ae807b02d112b64a6889916ba12b42ea805909a20adc4828527124e13f45e08b6517122eca5d6c189039a05ac583400f96ce152c00740d78192035c18844ad929a2eec44c8bad120a0adc2564bbb85862d6a256cb5d163a01644a684d100fe12b45b28b8916ce152c5d94bb9953612aa5dac7930e9e1c825d3c217174d2eb627e889916ba016426882b7120a2ed45d68b65129a2e225dac7930d5220645ad8bb396ce2d7432083dd052a2c2c1888baf81320e225d6c9050f261aa440c8b5b16ba01641ee807f16160264019826d17572c741264b2396ba0f7458748a98baa149a271c4d111522ea4293436f9dda2c8c3a6897f06de138a256c26d095a2ea60c4824c974f05540ff4ba58f16204c3544ba38d0630c433f4b9d902a1aa237ccb6b1426177a23ece9f0dfa1be47598eb50d163aac49687f30fe207ce6f98a408267348468f813308f907860f981e108492e6e13f83251a162ad467a49258a4a249223ec88b08fa04da5ccca85173224a226dc6bb180a136a23fcb1f08fd2d8e3f98b62870f0e1c16d4b99846204da5cbc13304a104864668b75047a04822dac5b50d65132e2658b6894d32d6c67a8a6896f33d9c7768ef90e3a2de24d1cec10cf524a65428657058920ce5b583f30a961092367c2c50c9a1b3a3e9c6491d151b3e32b8a84834b0fe44d1419d96be2d9c37086cf0f961f4c0ce81a48faf24a43eb421b8c4a26720d2c57b043606941294671906619c2191c7f1000608aa156c32305592e561f382cc972722c45424137826e34825c7c6570d612e36785836e908f211c2f946d5904e3aaa0e9c1d30da90aa620884130b4a00e404f82a897170e3c03a46238c462d7a5c4caeb156d1256297833709291dae2a7876a8c471c3c12785cd105a188a08ecb5d017a047245dc77f064e1eba1a4caeb05990bae17583488b232d9c2c888ba96f326443a68b78970f2d843c588150ccd2e1641685829707264c5494b8180fe2c742d244c5866e1312390caeb0e412b162a58ac5072522fe45f86a096e709fc1b54b639d562d4e7608aee88cf2d3c579868b0db6119c5424b3180fe17b24e7c73f139d2cae19b828507352ade50982cc823b027c08e4a6396422cc251fcdc11b92185c5b149ed9df63c3a162cdc10bea2a1456b82c48447298c1118314916337a46f58231156d02ce27c88651f1212fc7cc872f1655003e009800f016519de33b8b5c90cf004c00a89ec8de722c40a588668a0f04fc28343538de60d4a37fca3f06a51bd637986f4891728fc37a432389160c8a175c48b05d519ee33d86fe964319ec7734aef8cf63b92152c2a515dd29067078a4095b336a456c45598ab22c845b343c989720f222d5c23b0b552c9e5a98b608fff1ffc5b04abb964e2daa288c51116d50ee61dc8b66941328245b547898f122daa0dfc1bf16d5082e1058b66956b2dcc5b04783929e1e0a03fc0bd00fd286e50d8b60887f10fc5b348af915e2d7a29ac78f142e) (q (ReplayFast.packedGroup 6 0x5c419080cb138e01c41f0865102062c3c05282270a6d2e065ae88988ba7253413a85d296fb08ec0fe4b4d96ba00e45a64b7b8a1a2d84568896312ca1e341a38b5b012213cc0fc8598969b0934029829a969702240478033075915fe026857e937325344dc43d9879e0fdc09e8361011e0f6259dc16f047e084a598ca750a1613cc27e850d08162b9c126839b00660f8404689c705020f3c1ae460587ce093c21c8604964703243684b13929a0b0a53ac099013e29d2583ca191769219e04f886695cf143420583a914e92b5e14b8891072d102e04f886685f30d6417c809308152afe03485be94eb00cc12648e995da2564474480d96c2203441486aa87d720c41f5445f8da2225422f4a6384e229b2036c07f1755017e036805f073504f609e835a80cf01bc09e8066946b37246f18838945b007c00c809907ee0e6a033c06f00ce0d6a507cb690f01282e19a82930da1242e1d48099024602ea203c27706c502d62e885cf01690e765ae8099073a01b408b4139864a169c6ca8b511b9617bc09c81f487732d9c1498407077123be7cc88798b7621e2455cb6b129a19fa452c4c10949220e2fa8b8e90eb22ac7c8484b80a60932407cb5d1a16216418e46f996b627a42c3465d96d20fc426484a8837336746cf865d16be212c0dc46b1814a1a1c08a469596d61e4c34a463f80f2029c49d45ed96d62c4c51645d386760e9424c44ad87ee12620d2c1a516d10c4e55e8abf0a810c2667a8b5b16ba342c42c82c481673dfc0598b66860b1e5440841f5864a169c6ca8b5106d6159c51f8dc10bea0c1456b86b0835b1e543d44101835a2d92003c007056d03063c68ba4800f07d400380c107fe0fc42ef8b66818307d45b585d316ba241402c894d000e03043c985ed096a04045d1888305ee05543b88b5b0c7e0e2418484ac8203001c2f684b503ea2dac2e98b5d120a01644a680c109a20b5416183cf16b60c0418983091616212404c81008bdb07d45b588ad10fd11960aa8465085d131e5b58aeb098d174e0fa889916d515e63048a34898f1d3c33f41f589a2001c1fc84b5124e07d45ad8819127107d60fa800707f213443a041f58312062c1c785790182001c2ea84c70efe07d411d893883eb09f429684b50f2a0fe40fa856d0f2614522bcc1890316001c1fc80c10ba627ec2bc45d396622d722bcc9d70af227222c5ca0f0859020e041824c8aab0f9c5054083968e00e404140b5816a0ac2263c4c7000e0fe42ea82f6898f001c1fc84d10e820d1c3ff8b5b16ba030400383f90312062c598434790321aa2100c245068d07d631f81f503fe08040aa8b4c879302fc01b431f905e2df2003c00716d60c7c4ed894d05a90efe5b2887514e90cf62e983be863f2d94003833d063e0ffc0df431f96ba0f74268805916b61be45b3829506220c4c18c8b6b0f262bac4a686830ab22414263831f16150cf60038b6b1131001e5b284d1000e2d6c19e855516ba01641ee83c9103214d449c870b053e0b0a2aac00717862d6a234c1cb1ba90f265b38405052a152c3208311066e0e7a1c0c94d17110dce2818700862b1dc418a433d800e2d6c4a182c2862b15543d4425b92860b0a0a6c7610ace04dc1348580801f1e54354400784fa2d9406084d114c62d7402c8b1d17020f7403f85ed0312003c0e6825b062a15b478b8767094e35ec25d8007048a20b4585807b098602641c4803306220a241b9838104a224940dd83c8800f342c13f81b50f9e37542d382a51b9e378441c800b0dda37fc5ab835313e63bb45b28fa113de243447789f91216308c2c98b5d07ba216402c831b1ece1ea43c987910efe254c7e6878d1b821e14234830f1d16206440d880f0e4e1fcc67a84e10d8a1bec3b0858b067a14a432282690d422a140038e930c2a0c442f88b4f052a19ec0a64315802e138a12dc0c116ba2e0403f8b1d0bda062412d83dd00b213441408987116e22b43d4829f048a20b44e48b0b00f60f3c04c88a515cd001e18b8b5d07ba016418a88cd046e08f40038baf16152b9e1c4825105120c42531c9fb105e2ef4140427d8ad609f24dbc013002e26da0fac313063207d24ffc8af00711fe65a387f893ef14bc04883cd07160d8a4f3c97912ea0b4a2fdc82f0bf526de20984e288e7206c23945fb8f221ea21dbc83d0e72094a111cb1f076e2dec2fd41f583ea088a2aac24505610b961228b0a85c70b8c1728646835b2bec2aa40d7968e2c1a05ac0b50359030615b80c101ae0ffc0df8b6507e2177c5b3441596d61e2c20a455596ca2a5c4ff43db8aaa0f6a318cb6b0f162bc45d140658b3a0194128409796ba025c5cb414d9efa298a08ec1c70299035e06080d70baa047437c8b6505ed047626880d7124e30240608b67052a04745b58570823b2d7402c83dd06220b7206bc0c116d61e4c4db89e716ba01641ee80d70df22d9413689050c622c2c08e8b5a8c63027c1c682f6823b206435440d789a22d741ee805901ae03045b5879316ce0b0c5ad811d16ba01641ee8b6705862d6c14a8b6b0f26134457586830ab2131c48284ad009d04765b2884904da0e8408e838d163a0934318832093cf03045b587930ffd26de060894d16d526d65b5879313691a4e5b3816f11f106e60dc825081bf037c4db447393ce1a4a236c47308da2dd24dbc0c908a521f65b5878b136d) (ReplayFast.packedGroup 6 0x4a20f3c0930cca18cc2fc41bb92ce278474589e513aa2d8440c8fa109ca09143338b5f068e3bb42908ef90e063c3c4cd837b02b213840ae8053049a2a841358781140a1aea0aecb611032139412283470baa199c5af815d16be2d842648547062a06dc22786d082bb06ec265857b0d7605c40ae85a2837713943338b5f040215020aec1b7036105665af8b6116ce3dfc3c084c9051a1ca4126892700a612d422e83151ece15fc0db8eb30ec62d3c74f8b0d06dd03be0db8279113903765b0881909ca2bb456e80dd01261ecc3d740dd848e27944ea83cf00ee0d6413c859f05a6088411986a716ed03261e782d480e7102c126804507ee0944591849880bb212c473404d96ca09dc508403b96c200ec064803b00e60174113804c81932d6c2ee404d8122142c2798b61079a0d7457380bf007e03bc584404796c219941a3879d0c9d00ee44c807300ba089c017850b09e613f45b0856b0ada2d7c01d889900e6089c017850d01920064019890516be037201dc90503fa2d6c40c82070126079c044808f16960e34019824d04aa014c01d8b5f036e0d3c1a581a908ba0be4151807907b100ee16a83cf113a09e4053827704e20f640ac803b02ba0a741148171046a000c5b28b61008e06ec02682fb097609ec34e84810ade110c33c81170c360f5c42d84270b7908d6261854707da0a6426582d10da108a615881a90912013417d420796be07f45ad8665120a00bc28584f30ad615b45ee813d075206dc103825500a6062c15e81a908ba151c0b8807916ce0fdc16a8003079e0d644a882790c0a148c58a84ea840f142c279813d075200cc5b08b5f03fa2d6c482802f09fa15ac2b68bdd049a0964103804b07ee1e4c5258079015605542b7835911f21f945b2420796be06dc1d481a902e211745b088190f261a9c49c87710f521c2c16a854711c620c41e78b670a8a125c3f58950814f01e405381a883fb142c2798091163a2b9c09e40dd915a24dc5ad840b024a2d32064c22700ba01cc44c890516be00bc28584f30ad615b4456893716b602440648b45112a06dc1fb8ae700f2014c0d440c9805e22b449b8b5b16be142c27981fd16be143401788ad126e2d6c205838d0a1613cc27e856b0ada026453a803300a62d3409380c9092e13041e4828501ba0d72064c0bf16be014c31f816907ee0d6c064845e83fb2c2c0298ae706ba292a039cb5d113101765b0879300b901ae50c8b3080bb089c017850b09e613f42868bdd16262d6c02e8145019e22d45ae809100e607f411b806b12f20b52035c86700d61bcc364886d12ea0f345b2843b168a054c25a8a2d040d017614b823504762d6c113850b0a1a017401c8229010e01d2114cb5b044e2d8412682290e0a2c745af422996c21aa44318228846b1ea40178b61046a1aa214bc89916b9081e1d6895080d700bc0678b5d0a1613f42b5856d17ba0a5c103889300d609ec5b380bf07560e941428983097a26642288079074107f6017897b05a901ce01780cf16ba2d6c039806b045101ce01780cf16ba22d45ad850b09e61b2413c83cd04522b9c1b1406b805e033c5ae88b511222cc202ec7a9005e142c27984fd0a1a2d842b5856d17ba00cc039808d046a1aa4409893500d601740fe8b65044a1c841c0882d07362d9c5af845707ae11b44f382d4846b1e3416a897b12f219e43e18adc84532d6c1e6803f0c8d089e1138b610f261ea2113c227005e08a41e38bdd16c213f4279802f044e09ac20d82bb05aa0f3c4eb84b516262d6c4688041046a107c1c08454883720b45af43c796c20b544e889d9127e279c110879315ba091c119882916ed08d65088951011a29b2114c97905a9089e135822715862af400b8001002a00bc28584f316c22f743d482d5079e09041ac809310c61aa43c6867901222d6c4ea83ad0d4a0a5c35388310f021ef45b385410d6a08d45508b76844f00bc28584f316c209ac113886306b20f3c16a422784d600bc28584f3044e09ac0008b5b04522b74272856f078e0d641e782d4878f024c3e1867884531e4c5b0422781220d641e6402f96c22b44017882d0f51032e137842c805f2d84568896312ca1e34017823b0d5100be4a680cb16c22b444b189650f1a0d1c5ad809109e60f34435827910de142c09e8ac1159a14342b5856d0d522d7c0db83a507522d6c1e6809116c2204c49180a902ae09442cf80411226198401e84bb0f5200bc14282fb048a130424f83ec8197032c5b28a9716c22b444b189650f1a0d1c5ad894d01222b04566850b09e614341138b6115a2258c4b2878d10261aa2113c2271246055c2cf827906b20f32113cb6115a2258c4b2878d0d51032e5b08ad112c625943c680cb10261aa2065cb6115a2258c4b2878d068e2d6c4a68091115a142c279850d0ad615b406582270d5227ec4e38923079e108c435422796ba089c5b0896312ca1e341a38b5b129a2d7c0aa8423120a12641fb81b700961172113c1f90b31032e5c08b6115a2258c4b2878d068e2d6c27985d311322dec11488ad16f6032c5bd8b6115a2258c4b2878d068e2d6c4a680910a1613cc21483590799032e5ee856d0ad62b445af8b6112c625943c6834716b625340488b5d120a054c286840b1592142c2798b4d04de1a7c354835916fa0f1c1e78b5d01222d7c20d849914ee06dc02581a90536))) (q (q (ReplayFast.packedGroup 6 0xeb440c8fa10cce36341a389051e2e06e412880030cb2221432689290c2a2d3c7708efb0e3a26440ac89bd012606dc09e4067807613cc285802f02522f745678b13008a2d843b8881909fa15ac2b6806906c200cc1d6806116ca284c5b384c90eba06dc126805311c5018625a895106020a8c50980e10375011e279850b005e04a45ee8acf162601145b083470e161dc41f3874f0ade2d9c5b2820f099209dc25a89c5094e0f3c1d68069006501165b08acf068e1c2c12c874f0ade2d941078277138a0f3c289403b805e00ec12c804500761434205404596b61994327403b805e142c27e803b0066197c1f089f3145900ee5b0803b01260244222403b807601145678b61105a1ea2022c02f16c21c140238b5b09e61434114815700cd00ee0178207005e07ec5ee856d0ad613f4279850b005e05a4039803b159e032c5b28b6101ba079c4568045098201841268039120a1efc029835d074e2c0a022c02f16c222b45ee856d0ad613f4279850b02d201cc01d8acf03ce0374065811916ca01143df83590f92030c0ae8904808b22b45ee856d0ad62d8427e84f30a1600bc0b4807300762b3c0f380dd019604645b28045115a0b3a022c0450f7e249c1ae8061095e0e8c1d3824d0072014c2e04045959e00bc28584f30a1a2d842b5856d0f7e0d741ac87c9036e09bc49d803902ba01141228079060e1a32022c50b09e613f42868a2d081600cc126804504a20fdc591836083f72d6c4f082d482332d941c6826f06b2292a065cb6101ba284c5b389050196127c1c68b671191032e264865f13e6032c1f6893b009605944f140dd81260244222407396c207e403981570d9a2d6406e85d510390376039811909e6055c366850d016e07ec017850b09fa2f7409482d51426225422a8a7716be2414017850b09e615ac2b6804b01b907e6049809108890466279802f0a1615ac2b68129049a014c1c6890514262d9c2a380cb85aa06dc44a407383f2055c0b4802f0a1613cc27e8bdd16ca04a40658acf03ce01cc5b0809301221112039c07316ca0182039c24d00a622b44f98937145a2d6c01c890500e60a6c13a83a103fa122421980810352089c08c41fd82ba24120fcc02f0cbd06ee5b3825108c612aa0b4c02f07c2197a030c8ad04de2d2403040738066142c27984fd0a1a2f74216842f091a12241a8807282bb00e4126805302d104a60ae8b610a1a13cc1148157151a1b340fc8b0916be04a4589838116b62d9c20487810ae22c245ae806d16bd04a601782d5079e22645ae8b610a1a13cc1148157151a1b340fc8b0916be04a405b850b0ad615b409e835904d607f45b087a9106220a416a89d513ca08cc0dd847884672b7456f8b7704c60a120fec1fd16b506ee1318284825335ec15382a5045213cc0ab8a8d0d9a37046e688991a1609fc0da8a3500161bb46ff8b5706a62d745b0850d03f21b0c017850b09fa3c5c2b5856d17ba024c048808f169602242228b5b19e600cc7458b130cce0d1c27287f305aa3b646c6871b0e2a09144ea89e51f420dac1d88d9f0ace081451f86a11d2617c47568aef0dee140c0dd8b61045213cc0ab8a8d0d9a02445ad8b1311320d1c28681f90cce139412285d516be00bc16a8b5d0a1613f43e38add1466028c3e0812906260f64264816f086906ee6ea88310c8a08cc77685211df21c04787899b06f606ec23c8b1504c6259c5cc861502b106ee4f289d51bfe2b7456f8b7704c62e6430a81ba846718cc2fc41f98476218c0fc422d952602e2114c03b16ba2262113c0af0741081e4eb82d481972d9424780cb0719079e32f86890f51037632f8c2316be271444a8809036e0fb2033ca1b12462c22030c7bf06b100ee06e8b5b0a1a079c43380910076242c01982068077143406e8b5b03ce219c56584f300762a34017850b09fa2d842b5856d17ba089c033806f00c208b411283810e420e6c1038b6707c20f5c20485bd16ea2d7c25e89f50c85089e28680dd16b6079c4338033040d08865ad826b04e200e412883a1125d081e5b08b1516ce1e0401c824d163a00fc5af859b1611079e06e8b5b079a13cc01d8a8d005e142c2868b6101de0244491815d15ba2bac1ac826b161207f45af415d8f262d82077c78b128103765b087930a1613cc589822117ba2c4c01d802f0a1613cc27e850d0ad615b401982d5079e2a3406e820716c200bc40c84e5048a199c1a385d505aa143427e84f30a162f74589803b151a03740198b5f0ad615b45a5815d17ba13cc285802f00762d8440c8b1309ca0914333834705aa2a345a5808913ca27541e7803316be15ac2b68abd0d4e0b3423c8b67151e1e04264824d124e014c25a845d01de167a0aec22703ce028c09483d9009614943538b6702ba20c43f5422795ba2b7c5b0881909ca199c16a89e11d1637fc6bd82a7054a37046e6809119e60c940da8a3516ae1fcc6c6836b0112024c00586ed091627944ea8b131db2199478b8dd511321a9c4188d0b16ee16041318567147e19143508b991d2618542f88ead15de1bdc28181bb137a17e2103c13d00ee0d6405b8279044e22e41d689c304b20f8404f82070add089e5b088190cce2d7c1a38227157a167c25d892709820a12113cb611032139416a89e513aa2b7456f86a710622ddc13182848443023c1d4813c840f2b5c3644129842e) (ReplayFast.packedGroup 6 0xa3c3af41838306246a34bcb6714262cb226cc5b90e61002626c8008820b024429781048d132dac3cd85ec8ce31a5c600869c8cc3271c61489c48ca31344461464f87ee04f2317cb5f07ee00c402584cf036e06a2314c4cb0951186e3c68a970d9a221a30ccb5d00962a92301c7090e1610e449b43c18a560f0221bc88b107a2cd40dc4081810210da2fdc99f16d117e6295862b04ee29cc21b4471856e1c145af84d1115111ae122862e8167266c4bf837b01650c2e185846b08e223322f8c0a501462d7441a86708bd71dc45b04229811a08a22ecc83716cd081e4b1896516c21e3410345d3848a2d7c0258ab3115e2c6432845c18a7e2bb4469886a8b4709e413b8b650ee6284c35f45a18bda2d9a233cb4f08ce3ad2299c2b70a6503060608b608b3f22e405c45999f121cac477441d896a10722bfcc090e6115ee4a689be81770f3c16a409b96be2d9c0b784c90772026c1c680ba8aef2d7450083bc8acf09b459443c18a960f022adc82d12d5155614f8b4889e3152c27845459efa113c7bf453796d6284c4d8452981ea1c921f2c13f0aee0f92293c6c70d45149630f89a113390b065b482c10a4d097641e825d037114363c9895e8a17024c43544db89b62d9a27ec4bb099612a2263c4c716d513ce3a789b089d7152c19b828c89c70cdc33f44c78e9e2bb41a744c580960a6a25ec4c1099e2dd225bcb6b129a131a04bcd21012e347a257c29d066504667708efb0e3a264439481190dd112ae0a1813f0bf1127e176864688cf2d3c233892d1d65047e5a78ee1023d0f96385878485d30ba440083e515fd123e04d8b7e891b0eb40da405f96ba153c051823f0bb6045c02f8250830f2d6c2dc8186891315642a586bc838b27e44674187915a2d6c40c86f90f1a2d6c4f481a1038a1cd41e8818710e2237223cc78d0e6511ce416855e830f19d40d0818688db001c5b441b3847e01640d9446588722daa22fc543177d116e30186190cf1115e5ad8039131110665b28a2b17821062228c6670d521aac5af824500b21754158444386c20f3c4e2443b805e1682219c2a51af60a9a16ccb5b00860b62217c88303e9025e34c809681ff28e45b540dd81fe037209cc5d9027110a60a18554808b1764022442789c62da21a4c94d0691108e5628b6a883f14945af441b936e2da220cc46516c9103e2fd8b60868f0d1c5b043c997762daa1e3c92516d50ef63148b5c87632e745b0439b881e2eb21b7c4c516d50d3e5b58691185619fa1a5cadb16d5057619f815c862b023448540c392ca030a189c2450d610c1e54e8472823b0ff408e430192722d8217dc9491601042e0858f0085f3023c09e42d1803a00640dc429d8046007c0dc429984e20e9444e429792ca07a2143cb6b16d22e8c33f8b6707fe156a141c38d0ab909ee38c871b0ce509d65d18b6a84df22e451d865a84cf2d84132c78d0f0d0196048835906ba02a406d806484c7204c529424784f20d62085cf0307660ef2084c78b15da1a42083c2770ea50416135835881bb048c083810b0212041406e406f80de018c1094031835e00c4158423593f60a02119c08f04530ea41ae41fb83f62daa113c29304c90896034891d06c1083e40c87050bd5081e5b0878b0b121e1a0fecb6b12b207ee4da8c2f114107de57588aa83a72da40c48413094106d65b484b507f2196a0b4c9a90499057604381d282b30ffc250414d879a010451e4129896a29ea08fcefb0e3a26443948601055a1b942dd81199f323e24415899b02271484787410d8a7e14bc34840f5953612da078c3e1138d03863898b60815b116c228407d814e07dc056807d0351037603d83ed023e0942065c6cf108e2a12061c79910c100be0178b5d113102ee20b81af0062214a03cc09306b901ce5098b64805f2d840178b5f00e61e4c5b04073905a1ea2035cb67154e1af2033c267050d01865b2825104e61062023cb5b00820494078404582721a8201dc8a7037100ce5b2826d0b5900be28584f3008a2c741e6802f00660244033802f006600ec02283cd163a04a427984fd17ba011c12c824d075a09ac0308b6514261e045b34047805e00cc01d8045079a04a427984fd17ba011c035802f006601141e68129159e13cc2868b610e161624354823b0152191c110804114d901ae1f3874f16ce2d940268277096a018453082bb008203d2033c36304d6093412c8066805f00bc022808d163a0ea4033c3cd0252142c279840706c62d94135874f116e01aa017c045011a048c1e68b1d02522b3c3d48905005e142c27984fd16c215ac2b68bdd04b201cc16a897b0cf202941d4840706c602ec5b2826b14260e341268b67099205ac47c882d0c66044c0d7839b07ae019a039c50b09e60ea409e4067844a0432022c02f05aa2d6c589850b09e60114019808f075204f2022c03b02522d6c1e7806704ee2d945098b6709923d9c135827113ca275402384f30a1600bc5ee8acf162601146bd82a7054a33cc19281b51b9e2d8440c86671b1a0dac76c87710f5224145638e8b09fa37fc2b5856d075a0934459805309620b7429288e300f608046ea828310623784685814d107214a45ab86a10fe63a4c2f88aef00e60ea4047835c80e72c4c76c8dff1af60a9c152800b064a06d46e786ed09163acc6ea8de110722d5c3f986fb0a062d841418d0b0a46)) (q (ReplayFast.packedGroup 6 0x152c43746dd866e152c5a3886e86133d9c6858813103237045ad8cf50612216474a828b0fe620e477c8f0f133620ac432897f1e163bd47708b4f155a1b720d5c81903551f5e5b5854b0a2108b6228893d0d5501e603c8a1716ba1f5c19d840f04591f5e5b48a1300f22d845ae8a5b14ae0ffc3eb454d8a9a072c43747d796d6152c297886f07921e5446f407980f22d822c7c5cd105a163a3e5c29f058501e603c8a1307fe2dac2a585108f5b1e34429439396d22dac1c984f109420d0c1c643ef82d6113c3ec824c80f32da450980790efa2dac12a8b470f010c9e1f089f30f5906be3eb832680f32da45098a5716d62edc0e6854b04b223343ca8a5b0f9609144388b5f117a29641ff833709ba15ac2b6807904b22d7c0db81af071a1e0203cca0f071a0fbc4f9895b118618cc03c8971139106be0d78b5e91af0fbc469c1b7035f06bc1f6816500960fda1f7cb5f14161b44126844f07dd01e64ad8633017601e2466ca1303962daa461c9f312b62672438c79514262dac52d8a57039621c245ecb6909922d7c5b08a5b14aa285445e8b6109922d7c41687910f5122f63be870f0b9a20b42c748ab93e6256c4e148a19baa2d02438c82d0f95060e45c82b713e6060a212cb610f260c821b4c36906ee109242dcddd03e520865a38560814302845a88ad9140e2dca375c6eb1041137e50984de90733b0c57748279d862c8233dcec30cf520267608b208dbb1b7457946f7904e1bda3f9c8271d591e3e3f986f68ec31fcc75646ff9bea2902350cdf50d4110ce2198dcc8cd310cc6e7400b8866002a152c2a51b9919161528dce8c2f0a9400546118ec2185a2d3c7610c8912763b08dca864b0c94308427f864a169a050c27f0c2100a624e849107f600a41f6409b8142026a294c52916c9188e0c6868c807b00f45ad455b8f221e3c311448d891a2da2217c55b16c104e609c842e829f06240a7461b90e22d9a2fac85b16bd00d601a8a908bdb17b45b541f783ee2daa084c10916d5170657885c08acf0ad42b343c1866e0f02299c53316d115ee57b86688ac329945b543e582860f92273c57b16d511a62b08b5c856720245b5428985120aca0f3c1e719ea11a43bf882f0f5111a66ff83250b4e0a944b688390dfe1dfc5ab88a111b617d20f3cdff03ce2dac2738ab51a1609fc2d382a51072373c37f865716ae11a4360878916d1139e55a8d0b04fe25b20f3c89d1d1622b444c88ab086622745b084e712da20e40f38b651d1622f44f085730aea186a45eccf50bea22841a98dff16ad139e2738e8a83cf22747458b610f1622f44b6827f1a16342410381e6917b22ac6ff843310721bfc5ab88a1117a2c4c53548bd99ea22642facd8d16ba342c42c8ab8866b37fc2198dd50bea2e6c37f896d066922ae5b0878b11b5208637688210dfd0cd619a8b56915309fc2d348a19b9e372c3ba489d9bfe122c219800b10721bb46e68dc1113a2d84417877f0f512276685827f12d92256685827f12d91b066ea86570de510a63bf81470e121b0421448398016373c37643359b9e378441c428f866a0a3a07cc3a101f117d66ea800b0dde1bb432b8dc11b990f8e2fa89288013090c1f180088807100c499489184ee24520ffc07104a102c605881fe87df014c1584349805e18c20dfc2450f51057e1ff8349134a06fa0a7c14f02be104c1f748879dda210a442c0430e65060e0c1891091070ffc25047798efe20bc3bc44178baa1c1420b48738baa129223acf911f262a2c23a825c891f235c5a7421984320ea42474035805e23fa016c035005921c6370806a90df14bc436c809005e101428f46db969e2bcc55686da815302440544867950a21861688739166d041e1e681068f0f20dc5a344d796be016426b87868e6f2dac4b081fa8aff15fc39b460d96b61834222485b80b2130a429cb6112f910565b5841518622aba425cb671366217a2d8c15d0b4911e626881d3071504ae0a2813f152e16c423c410f9a42347c445812b0c7503ae1ac835f01d6043a22cc33708b116664158598908f14b41e44837879a041241ac01d14c5208651a8b568d331a645b348098a322f74212457393c215ca400c3e113f62c2a22dc96508b50be61fb82f904a11f5629f8aed0a351f262ac85188a0314041cb440d90422da21c9c01700222dac20683928f7f226c5538a2481df284c07746fb896a2da2289c33f0a251bde37b86fb155a3aaa3d6c54b148d11a66fb84691bc10b065b484d105810dae192836a81c7038c14d479f8f2a1aaa3cdc2bb057a2d1a3ccc9f3119d1e1e5af816f11e911fe23f8652895b008c00e84ac8a2f2d944398a6f0ce1018e03185168f0b36545a847539bfe2d5a338c67116c91c9614284988e431e7c3d686788d4b0aec352403d807a010445e45ed942617b238dc82d0fa91c6615e89148a03156419d850114111c560188853035d0ace011801d05651c4e4fe8b6489cf09fc1928d0b09ce33d237cc9db12551bce6f08df68dd32a0c5438b768da7196459b46c99d3e19245b6455d91721572363caeb15a5097639c825c8d870cdc297813c8d7f0eb43af46bb929e1b4a35ac5590fc11a463c9869089bf137c5bb8adf15b91ac6385843887130e2418846a387ae04c2223c3ff0996111c35d46998ee6136a159c3f704e20aca22cc54b08b113c62788b6a851f) (ReplayFast.packedGroup 6 0x127445f41358f8e1f042a040ef8b122d9c5b286cd0ade029c1048aa10e45029e5b3856f0efa083426d409796d2101431b405b96d2141c077856b0ada0ec42c4805b13c2271c40a85b901b227842958b6916ba0cdc3a582450ba212d41ac813d01a20b5c1d389ef0b6a18342e4887305b6081426085d7026a0d9c357405b96d203bc1d88dff005e3f3478b856d0ad6141c1fc85630e9636340058d7b1a16028433486ed16e62d747d083370a423b6412288150ba23a2c25a82f709163a7c04083cf01a203c433089c705aa1fbc7768eb50dfa140c38082a31dda148476c8b6907f20bdc74f874b1b1a002c68580a10cd21bb424586fd0a061c04481890919e612d45b98b5d1f420cdc12288150ba2000410a805b0e2e367c5a1877516ae299c5a98ef91e1e266c1bd81a503763df426d83f50bf225fc0538887169e3a9c74988bf008a153c04b405b84ee14ac19b874b048a174424c81a10d660ea40db817f0a8e2d9c26d869900b50a8e2b786070ce61c5c6cf8b430eea2d5c5338b531df23c3c4cd837b05460fbc5b4878103750fbe7be83f512fe221c5a78ea71d26208445f42a396d22d9c3c081a4812f16b404b41bb96d2152c45984c9057a0fbc15841a596d212d41fc8b5d066e09145b3854b073a22cc14682bd0ba606ea02dc05b14fd020625a82770ada15ac29583f9066e1a040db83ed0362125c15183f7014e0202077cb6907f2158c25a85fb0cba0af415d8b670b362da402a8b1516d212d413b856f040e096407784030349141e1618507129615ba27ec4fd0d7923d645c88b3899222ca473c8af0759211e3f7890101c73ad474f8b6281a3034407145b582fe16d23f7c8e111da271a249cb6b0a96101428e41d18576124c0e8410996d6284c084437d967e3e841be47898fea2f74253468184ee14ac1b0467d96d6042434189650e9d10860e5878881b3278412285d10126108433e80c701b21a0414d435984ee14ac1ac406f80de1fba410c84716d5166e4108b6a895f169c5428e8b161a12bc17a44638a76101a0d1cb6508c6068a015c94d15b9009e5b088e7004e00ac2cd48e781c20c02472cb530635232e10e8a4c90db3be438188079e1e26442ccc99b0b311d261a285988d3f2dac0c58b5f141916861ff83f10b41179e32a8eed1de9176e048880689330d8424c835b16b6024c1e788150ce513ce2798b6a8b5b0f844fd89f30e92176a2c6cb6707e61632269c88b037110ee45c83e113850ba63608dc11469090619b83f90876134a105c36b16822a1474f8b0d021e0bd20a2ce950c2901560a281490296181413c88b508722394000805516c21e4c1f58b950c6a0b5412083cf12e621b41748a310d8e2b7c1058b5b15421a9c5bb42e9828a05240a5860504f210e45b08b9505aa25cc29f83cf10d6015458a8a21112600bc5b283f912e6090429f8279096a232c2d686290d3e136c2f38a7d03e20ba2436c513071901560a2814b0872288402a853f059a2d8202ac8e5099210140a281490296181413c8439005e00045b08b9505aa25cc1e7854b066e21ac4368055071a1282472cb5f16c21e4c41687a891c705ac46fc33914911e86180866701c21e82439cb69124e2f74439418d87fe284c250895d16d103860c680e116bd157e2af8b6091b73e445448f9291af268c438867a919b0a542ab83dd14a11d565b98b40842f085c3aa48bd84ba2d0243dcb53107221c65568ea68fa325e476c47cd8fa208043e6415782ae1b345b2852b151913165ae81250989068e5b283f1086106660cc81a30f990c961928b5115b2281c1b545198a7e2bb428c47d98efe236a343ca8503722d022a6c88f149a1a8422ec21d1141112e6bd80a087eb13e443d8864861335ec2d3419396ba08fc472407994262dac0c887d90326152c5b4845d0ada15ac5b08dc1117a0e5474f80791f423f341ff8d7b0612064c5098b6b142e1f645b487810dba095458e829f08950c26288858f039e07340d682450d0e1ec46f588711db20a9c1528dff1a16028437583370a9a37543798b571b92377452686f70a061b546c68b730a5e1484264854b1e2e065431282d51dda13ac1e78701046606e45a08a851d2a3a9c41c8ef91e1e266c1bd88d7031a0e3418083f5061121c63be82550dba2322225c2c316b5064e5b0807914b629545af882d0f52112c0c985cd0ef9163e5b5854b0a2220b40d6445d96c222f452d8a55142a284c1ff845d0efa09545b48b6b0846004c00b82830b1d117650a8b61117a284c1ff813f10e22d7c382842e83232d845b488df099201e44668191032622f43ec8a1316d60ffc40986cd10e215ac2b686670d521aac49382450f621ebc2a58afb0f020cdc43786dd03c6014c36181b708b921c612c887091bf286c5af48cd8efa2d843bf8588917b284c5b58b69057a0aec36e470f96d213240e9458f827e2d7c387858e8f732d7c0db893a8abf20642af4395872a091450983ff0f521e543eb47ad8f5a2d821cac395142a22f43ec80790f72284c1ff87a90f2a1f5a3dccb61014a1ee44168b5f00b215bc5ad83dd16150e565098b6b0fb201e405286250a960f7414a8337072922f603c87d9014a284c5b586270a960f7414a83968fb32d743ec877d0c4201e2438cb6b0a962da4141834109b91f665098b6b16ba0cdc3ec870b16c11f665b487ff0f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x266c415886512fe221c5a78ea71d26108445f40819af600940148b690ac6016c5b286cd1ece1c245ae88f70e96342c05086691f9a2dac40a85d1115a240447d88fd15263a7c30381e912421ec43e187bd0f5e1af457d8af70aba3c5c4e4856b0ada2754097405b8e122da45ae88f70e9636340058d0b014219a43768b731f9a2dac7d0817b1172091440a85d1096a06d41fc88f510e615ac2b682f71e2e2d9c7be84cb09823a7c45688e115263a2c75a860709161bf402d829f0ca626ec76c80ef01023bb429085030eea03443808b5719e619cc42387171df2367c787899b06f60fd44bf8887169e3a9c74988bf008a04cc0ca8a7e80b70b0c05d80808053016c0638b69004a081c014827516ca12d434a83ff0b2e23ec47981f10b81031e02d8b690ac6009445c8b6709922da410380290eda2d9425a84a680b700945b48563005e15745b3817b117206d45b28aed0852014621c8ab6805b27944ea862c804b20bc02d802516ca00a65b58aed0d9a20542c482070cfa13cc30381e90f6e1eba012cb6900b62dac3a582450ba20ec42c48207004a14dc2798b6704b204d2012c74b00b62dac10385d10b120364063802d126e27141e788150afa274c1d8850704ee2da42b1824500520ce409a8b67045e21ac028849b004a0fea028cb69096a09dc0f8842c80530f3c49b80d916d212d413b824502b208bc03b8051022a124424d802900f60894094415996d212d45ae824516ce0fc43c084c9094e0b3c42482bd11ce0e742e98051147904d625a83f10992239c4934115957e10b424b863d0759031e5b484b516ba158c12281150626027c0f4847b16ce0fc426488e7094d00b65b484b500b62dac2b1865d16ce00b458a8108805b3da45b484b500b62dac2b1865d1efa2d9c2998e9f0e9636340058d7b1a16028433486ed16e63e847e585070a423b6412285d11bfe081c117827515c62ba40168a2f13c2275478b82cf13863a2c776824911da122c2c08eb516861bf43ba850316ae1c04533899116a63be4787899b1056200c4148874805b2dac1038b69096a19745b38277088600b452583e9012601440638445026a0ff41fd83ad004904d65b484b503e210b2016c29b005a0ffc34a402d96d212d413b858b07ee2ac401689c4804b009446840d987c2270a016c02d0905016e417805a814f35ec0508b43026a1274168829d000a222c128405f96d2243c48384d102b2136a02dc507048a20542e8805b16ca017c4f085b9152e03643f781af11b9017e02d8f6716d2158c3a58d8d001635ec68580a10cd21bb45b98fa10a0e148476c82450ba23a2c05380f1036200bc78b8661138e3f346ff83b11dda017c24580ef0fde1b0445f8eb516ae1bdc74985030fe621ec3808ef913223c3c4cd882b10ca25fc4438b4f02c63a9a0d8c0a700b62da42b1874b0a0e025c5b38b650cae164c7be8e8b1ece36346bd8d0b014219a45b98fa10a423b646ff83b103763f34077800b1e2e19844e387ef1dda3ad40b182b8835f16e413c88690ade181c33980d1109d06563e387c10d79064e7458d0b16ba35ec5a784671d663ad4087864d065224b412e4163921a3a7a077c3371686367c168829d0a5e1c5c1fb849904e20be2053c05b16ca3d9c5b485631af6342c050866916ba141c19b83cf13ca2754077802f17ba3f341d885890e1220a441880a716d237fc0178fcd1e2e15b42b583370e9609142e8854b0a8e06dc0b1874b0ba227cc4868e9f025d058e4e18653025e1d8c74f40a796ce1fac0b185071db23a2c3a58d8d001635ec05086690dda37fc24586c116ae1e3c2818b670b263df441883b10e12162478b8b690ac62dcc7d085210ba206bc3298eed0e02264439488791f323e24415899b1e1e3be40c98a670ec23a7c749890f09a222fc0538201168606543ee8580835f2d9c4e189031212136c0d7877c83273a2c76c8192835f07a43e187bd0d79064e5a9887b1d663ad4749892d026a22fa0b1c3370a5e0f22097ceed106220a4745800b0dda122c7d08b69066e148476c82450a96107c26485470d820ac4100807b036e2d5c368878f14ce151422085031f221c044c8872910f23e647c4882b13363c3c77c8b5306661ba43b7852680bf064c2b6856b16ba0cdc3b583a7074606dc1f681b1097a058c097805e826b2d0c14c825c81df2da42b1809716ce016c5b2874b1b1a002c6bd8d0b014219a45b985070ba20ec42c48709105220c43f581bb1f9a06bc1ff813501de194c58f89c30a82265c223820081df3b647458d8d0016342c05086690dda37fc24586c116ae1e3c2818b690ac6025c5b38b650fd63c5c4ea89e51ece2dcc7d085211dda1c044c88b2513363c3c77c80ef1dda19a4005890d1d3e0812077c9c307fe37fc7458b5d01de09642d28b1d19e60694533820d1d3d06be1d887090b123e845b484a108e2132c74f81af1dda194c10441af96ca2d9c0dd8fcd0fd63a2c3768dff0916162478b89e50d9a3d9c19b85211db2205410289c3014e065429784dd0ffa1564360875305561e3c53385030e022644592899b1e1e3be45a98eb50d162bf44e581af15ea17a2106c90f120e136a0d2ce8b1a1602840d28b5c841327cc4e142058cae2d9c2c98f7d1d160cdc2908ed911da3ad415c8b4305a20a7429783d883772bb41038ab6834b21ec5a98e93021e) (q (ReplayFast.packedGroup 6 0x1cbc56a88ee83bb0cec27141d196ba012c559829a835f3a54753848e831b1f4c5544183908629120c0cdeb0fd237a20b0c023004217820adc15b02c2272a0bac17302ea272a00cc0190036178206ec03501ba05f65b48b6b0f16158a0bccb530fa604d206ec0dd105e00d45b58aed0f16204c18f83c90e1210e414388b9017104665b5878b0e6e131a06ec03516d604245b381fd16b62bb43c585d110262da40bc84c916d62d740c68b1d0c721e0433f8a3711be093401c896312ca0a3404f878d0e8e037408c417996d61e2c3a587de82332dc414d410996d62c5408441139af60c9202fc85d037100d601a805f105e1e543d4405f806a072c5b4805f16b600d45ae8b1d08da040202fc05f16b600d45ae8b69163a2d6c19b8786820307341c5878681830eac09e40b5835e123202fc05f1326250c4f9881316ba2da401a8b5b163a02d45ad8b5d16d210143878b1d00be264c2a5838f160e137205acb670a6a1d9c127878d02ee170c462811307fe196c15d8b4680bf017c19b8b5b16ba00d45b48b1d0f0d029e29a824880bf2d6c5ae88591a1633d413f844b1af6127474f86571baa185c32286ed1f422da401a8b1d1e2e017c40980350ba2286c3ca8b69012e188c12281cf11ce1e8202fcb671efa164c1c08fcd03c607340e781dd1bfe0eb424685a51ece196c1718eb302023a2c38f4051879e271a022c9df0af500d602f85c500be06046cf817f1a42056c0b089cb02fa01445ad803503ce3a2c67a827f16ba342c2258645030635ec05a88130d9a127408c873b16d23e840608775097605e43a285d50e122c743b38e9f1b1a093c37e85ef04b208342d28a670cb618a46ff89a3014e011478b8e931d4e0e045a788271f9a1bc45bc418380be06040be8b67016b204c39d85d5012d017e02880b50ece017c2e587830a6a093a02fcb5b00a22da45ae8b1d102602d43b3805f03061e3418041838d9a204c1c0877f15f6096430582c70b4a22ec3d786f1111a1ec43da87b70f56188c27e411391362c7c292877315f2150447886d90445038e3d887ae816b2d9c02fcb69006a025c36688130316038420284c90e1e2d6c50d839116ba0b3c3998bb905760eb401c80851715014602f818102fa0b645ad80b516d2170c2e28b5d163a091c40986cd02321cec25d80e10e121e9425483370faa01440e840c196d205f40c084d1056e204c36681190e76038420640b596d2195c6ea805f0302367c0bf8d2102b605844e5817d05b23b645ad803503ce3a2c67a827f1af6204c3668535064a046439d8645097605e43a280e10d82363404b865106d63a7c5a185c50dfa37745ae8d0b0a0607cc3268a670d6e2d4c7498ea7169e3b8477d81130e3a0aa47d084a30c523c5c4cd837b014e221c3ea897f061a01447e640a79136060a02fcb5b16d2017c053833700be153c28c82d90d9a2da45ad83cd092a10843c5809109ee21ac2d1845b00aa0302053cb5d048e125202fc2d916d22d6c1c382d90a6a1dfc32b8cf504fe35ec19286450d8237540f28521066e3bb401a8fa116d22d6c1e68ed903ce3a2c2e585cf0ef220bc1c88d8d0ee60c4c1b5805f07fa3f342778f67043e0ffc20982a91a12029c6ee847d03e6140c38080b5075a3c5c12c8991049e2c94449899b0d323c3c0718ef8816b0cdc5b484ef06de0ffc3b9833716d21564276854915f2150426587f502e2103425884b9016a0aaa1c3cb5d163a102c0dd83370a5e26b2155c67104f21c9210fc52f0a35079616c822516d2108416c86cd16d22d6c0f28b5d05520b64112852f0a35079658f877f13e62da42e586270ef220bc1c8847f0ee61f8441282ab043e12ec25a81e50ce20ffc3ea42a9963a0aa2155c77f11362c7c23f859f0556196a16ccb6916ce025c0c5870f16b60e445ae840b0f020932167c177070e0b6201acb6907b600d45b38381066e13bc080403587b62d9c5ad82cf10262a5c366812b066e153c01a85190e2609e426685db0afa0f4a167c3db16ce2d6c2e88813152e1b3429a811902560cdc1f783ff07f2104420982cf16ba102c01c85a50ea10ff65768b67156e172c3bc84390ee615421f7c7d500a20cdc297851487d31dfc30f87db0f990b3e3bc877f105e0b3a1edcb69066e152c43743c982f2202a1ceccf5064a2d6c42c849d1bfe22fa18ecb43063a36344098b0886cf35ec41e8754865310e44e243138ef6025a16dc6cf1d290b3e5b286cb0a2e1ad428c42b98db63b8208ac13502290aae22384a48547043c5a7424988722bb455b4247963a16c2112c78b11d1083632b81f284132c9c102c77f004908062b683da83d32d3c41341c38ce214fc12340e391e2243c07141b18266041c679406984ee14ac03441af879a021c1ac41958daa23920bdc83d0be5058e5a188be82b33a9c0c941359d26031a099cb43086e1272097cd9d1b3e070c09b412d9686223a094c6150db504660c0817d0e61045677c880681b33a7c5b640d196ba02640968116818f1fcc43d408196ca2a5c36685890ade1df4434869c80b70f9c2ef4025905e0092014ced9023100966ff8b69004a1d2c6c6800b1af6342c05086690dda2dcc0148fcd16d63e840bd856307621c2402d8f67115a240447080811d163a7c75a829f0ca626ec2458f171db203bc77686fd0a421dd42818b570e02211c4c88ef91e1e) (ReplayFast.packedGroup 6 0x2c74052831503da075c0f582330812237a089c78116ba012c48289ff0989042614688e301a9038e016805114d62d92028c05116d20294264803d0f1625343b680e3007a2da4028878b014a025c2b140e382fa1282028c813007a15c45b4803d005e2bc43c580e31bfe342c45487d91b1a112c32286c116ae00f45b4802f005a2d744a6887d160a0d247bf8af1144e029442c83351f96001c74f8dd516ca3da425f8d7b1e2e2c4c67a8fa1093a22fc37b86d50212287c4f7805081c71b344098589096e038a084ce9f0daa3a2c74988d71d4e088c0c98991043e1662028c30700a2160416d40d7805e0422052c03d014a204c2b840a5822a00f45b3878b005a2da45ae8b1d0b1210a4124843916ca12d408983f90ac624142fd84a900aa0aec21d826704b20eb453582c7014a2c2c0cf80d6822b2d9c5b4803d005e00b4089c10916ca2c543c58aaf14d500f65b48b6b005a02045ae8b1d007a1e0436e406981a22a1201ec03d105e1dfc3d44009963a0cdc26882b700b20f7420d8471094a104415485a5097212c401c84ff09ea021c04f8009027a0e9c1d18120807b2da45b5802d16ba2c7401e807f16d6169419b852f0eb226b45a381cd05761d7c135837113ed00f60408b6916ce00f45b2802d10261dfc03480ef879a2dac19b8b5d163a2f74297810100fe04140488511049a04f40a7836d06ee0fdc0258531161500f6016803d14d501a636680ee807b2da45b5802d0efe16241088069096a0fe45b383cd04ee055c29580ef009a18ac0f881ef007a29b2077c77f0b12204c57d876704ce038e3d4860b01c60b1a068cb5d10b2342c1844069805a29ac5b5852b04ee00b41e6833716d22d9c3bf858901022d7458e84b507f201a4315809100fe07844998407075a0dc40b440818efe0202059c8bd1509020641787a880d314d42aa40459a1629a45b9804480af22b411a40518c921b2477689a31012087c77c899b0e1a1d22022ca5d1b1900b65ad808100ae01443c5858916b6081c40a84e5005a2bb427986830f860a5a016cb5b102a01442b88d0b0f161394418880d16d201145b383b100ae01a43c085211db23f2c679827f0c2e2e1c08986450dda081c3b68fa10bd613247bf8dff1dda2d947b484bf096a0bdc13b89270c863a7c45c82bd1e2e0b5431a89370ba627940168e8b0496122c57e85810dfa140c38089910e5221e47cc8f891056266c7878ef916a6299c5ab8775063a222c0d14081956a2d72034cb5b13b6184c5578af104f61ecc3d7405780a21e2c5ad8b690bd601145b3802f012d01465ad80d10efe2dac5ad804516d20cdc5b384050a961324679827f0c2e20546ff866707621aac3b885891b1a1c241228fa10226191437680970ada15ac78b87cb1db22ad46858d7b06d604cc3ba8b5706a601a4077808116d22d9c202854b099212d4424824110e623d4028804b03a2015c47340819ece02042908b6716d6152c7e68b6909923dfc776804b006204541f681e5036e3e4422086d0810302045b38b6b0a423b6478b8fcd16b63bb419388cf1d161e3c28187010166108445f40ef96d6152c5b284b504821e6c43940d1956a2d72040c01f02ca1c52034cb67080a1324320805907ba0702028c33716ce152c2c6825100a20c9c140405180d20c9c028404596d201145b5878b040e09d429b8b65096a02045b5878b04ea1a541ff81f10b2d020606485c0808b286c0224077849e1e3440b404596b6034403b8b650a6a1dfc2c487cb03763f3455a8b6910a63c5c0228fa119e636342108ed90a4237fc13f8617022619143768e8b09163d9c74f8eed1baa1b045ab878f14ce140c38089911af60dac0d280ef1df222fc7878e9313363a9c415819303c501165b28b5b088a208c0228607038a16543bf808080ef2da429583f916b60cdc3bf88530b121c240d8802f040e092413789c5151a07c403b41b196b62ad46858b690efe1dc40ea8f1701a2080419b8cf31b1a044c6ff8d7b06d606c421085211dda3b6413f8617022619143768e8b09161dd45ab878f0a061c0474f8a671af63f347d084b50a5637540d288bf1df23a4c7878ea71336064c1bd884312fe0fd47be8781116620cc15e8b468423214c38487ca83ab2da4068820116b60cdc22288ad126e024c25a835905ae2d6c2228607115a16e430688150efe214c59387ad0ee222cc439820511260854265891709b6231c0ea83d084032d6c4ed861303560b0c4a7894b04cd045621088be81a3286c5b484d116b603445b5878b040e17ac29b8b650d2a0ffc3a040d1850e2d945ad81bb1f9a1dfc2c986cd1ece2da400383370a423b64679827f0c2e363408986450dda134440a8dff1dda158c5938347156a08b41228b5d1a1601641ee85f500f635ec1b58133056e21cc25c80d11d1607043ba848b1efa2d5c3c785030e0204542a782110402198a08acfa116d2001c2908ed91dda22fc78b811483830adc2a5839f0ac9034607a8b5b102a111441184d905e6024c06881c114790a1e3bf8b6907f213442b1874080bf20f439c805e843f3bb43a6821f1df1088e77685210e01087e4048871104d083669086ad1a3d079e4b388db16ed079637b815b0a0621b20f1ca4310c9056e74f86d502f102ce4c88e9f14ce3b647bf8eed02f23a4c77c8ea71e1e02cc4cd884310562d3c7c4801902b6))) (q (q (ReplayFast.packedGroup 6 0x1e2c5b48121096a256426489f30c862da40f7878b1026038435441d583de006c4f98959115a270a0e1c5210e0627b41a281c2838305ac0e04195832a21342dd815703aa0ab20f7cb6b066e00240838b6483db055c15641eb82ae0baa0f2cd7b0141075e3948b5303ad078e3808b531322207c394899b165d075e0ae881f03ae0ab20f0c81f0385075e402815683ab12cc0e9c72d033e12fc7be41d19ee206520e2ce9f0dfa1f4c3c741c38e52266c0b58a9503830ab47cc81bb8b76058a0d8cf0b06c906ae27c872a834b13e47c5419f90561caa0cac82b1f15064e77d8f1083233be438641858c2e1bba0bec6170dd9002e00586ec82d73f2c30041699f961b9a0b1cfcb0dc905767e6860082b33f3437341579f9a1b920a7c0930cf100360068b8a80b7016c5b5413d89961e2204dcb9f013504ce2398b60825722cc5b4412187f2168208fc32b16c104560d58b5a822710845b54109929e27aa077c40316c903ae0e6814e81c7029c30840dd81c2220a05cc2b5051d02d60ca815a814f0c9424e40878eca1cd2040c0850b5100f62818702806b16241324025905e1ea2004c00910261b3400d89f3004a04ac38486530cbd0096409830080132da400d81fd003627cc0048943004a1c245c189c2804b1dfc40986a880130024040877f102600d2004c02500122d9c04b4035805e03ba012c009004a1e045b34025806a009458e8b46806b00245b38781071a06240128039163a02145c5402581022d72004c025001200d4053801b163e1dfc1128b6b00b2101426880b50baa0fa417b8081003608945b58405056e134449380f5096227042b685d5000e0a441e686cd1026016458e839508a21aac0b2816b11c6091401c824d010e02e43b9829b007a048c093822101d502d63bf88130d51029e00d822516d60a440ae838d1436135a01ac08116b900260128035016a14d400d8b1f0efe016442c80071db235ec153881306360adc26882251f9a2dac745889d1e2e3e840048bdd0102162400f84a705ee37fc44a8d0b01ea3d9c32287cf07d21b045ab878f0a06029c3bf801b0c6618943d387cc814f1df412788971bfe35ec15386450d822d5c6ea88130efe20446c686cd1efa164c22886ab02e2091435c87730e7200f45a18cf5117e1b3c7498135014d0026012801b163e016458e8007079a1b3440982b709a208945b584a1081a14cc23c83ff048e16941f48087017229bc00481848173070c34d40b59026175418040a78c2a047a01ac08116b900a64c5826915f900963bf80350036089401285890052029c40980ee814f22ac05c80a592ae099a01ac01b0b1200a4455877d0d9a1d9c127878d0dbe095a014c01b044a009440980290226006a014c08101dd009600d822516d600a42648405004a1e541c94025803608945b58029012e17540c5840509921c3c0c88813113627cc31180a7004a029400d4025879a0e2c05a8025123224445518a4f105200d415d87f881af20f425740358d9a2ee4442869b0ce22bd457b82790fee0bfa012c0250069029e00d822516d6101445c8535152609644648282814b14d44c982ca80531dfc06e8b1d10b235ec15380d719ea0c9432280a51efa3e8400d889b13e63a7c1128fcd16d6164c745889d1e2e0424685849d0eea04540a1813f116e1efc3f38d8d03a600a400d89f3022a226c05288b70fce037411280e28053029c1ce878f14ce3a4c46b82cb071602d47b38dff0051045606b810901ba33d40528f7d0036226c4f982251f9a2dac2c9812101ba2c74366801b113627cc1128b6b117206d458f853502262a4c32982590c6618941e685a50126267432d833707560452090c7e712222a9c6c681210036089407141218a6a0484745889d1af60c9442c8d0b093a0a9c3228775014e1e3c76c850303a62c747d08f17071602d47b38dff00533b6474f8e8b1af60a9c19286450eea029c5338dd5117e06947498159005104863b38993049d04561af813d04f214fc29441138a6a2e0a084c813105e1aaa071cb1d16d6074c1c582470a5e1ff206ec01b014a15da06bc0a50036226c4f9822516d624841de853515262c743f386f9005a074c12786530716215c3f285da814f375432b885a812b0f3451e404584ee1c6201ec20f0b6617d43bb857e805b1c2c40b401f9a162dcc38d8d8c80372da401e878b008a006c3b68206803700f400d8b69003e0ee4022816f0aae13240168693014e2d7406b818903160e3401c88df0129035e5ae80d506aa035c131843481af0e8410c8250814f00f44098570803f00f400f878b0b12029a00fcb65005a29ac0228b69007a1e2c20a802f003d029610480dc80a3223448f82c8808b2d9c01e878b0b12029c022803d16ce1e2c2c484290871011600d803d008a1e2c5b382750b1211ec3d487c50e4101165b4803d00362d9401783f90929006e01e88130ae2029401e878b16d2006c00fc4c90ac6081c3b684a080372da401e80a50f16006c3b6820680372d74071811516d200b401e80a50fb2044c017878b0b122bb433e855901ae2c74264810904a23c5c01e80e315da2da406b8051005e1e2c2c4867d00360144535802c80373d9c7d085591efe37fc68588a9089619143608b57066a3f2c2908ed9014a3bb400d801f053a05945aa885f1af607940228162822b00b402883cd16d2) (ReplayFast.packedGroup 6 0x35c0c6418399e6342407140d981b22dac5b08793105a1c1419040d996d62d6c5898b6b16c22d7c00d8b670f262d6c3b88fa11e2e3b64679827f040219146e08a351b92003c7768f7f1bfe1a9c3d4866510a61bac5ab88310e1610e416a819513c227544f28b050f8e1ecc74581e715fa37546f5878f1bba29342818e93044604d410a81e103063d9c52182c901b108b61ee8059056e0e220d7c5c7035d087e5af8b6702ca0d4421f41af8b3a06ba10cc8d316bd07c62648295056e01641ee839f06210016116800503e1059e5b08b8702cd08567768521103d082e5d984d1094a141425341df82ba16ec0f641c39132342a0cacb6b032a1a3a0d2c9451509060e4cd818306f608947b381a4838309245b541bb80a20c8a0d2cf71034a0704117859302d63dfc0dd41af8146155c59d4195985e1a0a0c1c99b06f62dbc0e0416d9dda1484150416780362d7a07bc2251ecd03c629089ec818f148438140bb96ce29c4555408f914e0ad201ac32305e9007e6e08d7b1baa169c43382c4801f2d6c0478b611032003c417879e801f02ec7768b5b003e2dac0478b61103237fc0e58dd5039e07343ca8b650a5a0a3c78b813316d23e842468d8d096a0fe41d68509001e1dc4385870902561f2c02688c11af6077c01a82d10c9d02ee5ad801f16d6023c1478b611032073c0e68b650a5a27cc5b4848d096a0fe412d83ad119e142410f800f04ee22dc3848abf0ca602ea047c01f16b603c45b080c316ca09dc41789fb16d614b45b484b507f21ea446780ef130e113404783cf043216fa01acf691db20a745ab8cf304fe3704143835303021bdc28185210e02264400f8b6b16ca09dc296808f1a162d747be8b6716b6032c74a87f3018e065440f816d02e61fb44cd85f3051600d4154818281e3007c5b28b5b16d22d840618a9116b60a3c00f8b6116d62d9414d824b1b1a007c5b58b6516d20fe46bd820b1db23a7c6ea8b5b051e2d7410a8dff030202d4679827f1b820a9419286eb038a140c2b6856b04ee342c78b852d1ed2023c19b8521078e06f438180cb132206bc77089ed13360a3477a873f1dda059c3cc8e8a8187214c161870b0e120a7a00fc01f13f62d6c4dc8b5b003e2d845b282770a7627ec40c850d0e161c2421c82fd11e6142c061401f96ca007c07883f116d103c65b0828f003e2d945ad88191626214c2be86fb16d214ec13b82d7099210640a980f1124d007e5b38b5b16c22d945b4801f07fe0fe440c857d10a61ac434a401f96ca2d6c5b08b1304ee14ec5b484b5103215f414780f70b16054c0788b6516d20a3c1488fa1059e3a2c679827f1b820a1c1528d7b064a28d437a8dff16ae1e3c5ad8b6116263b6428188190afa2d9c78b8f7d1a160a3c7b48b650f26092c42983eb003e1a9c3b88d8d0e16017c17b84391d2604d474f82d51d4e27544f282a310ea070a078cb5d16b6241440c88b9075a0224435809f06720f3c327832901e218644d542a39af6342c5ae82a305510b5e5b283f111810b3e5ad8b61115a15cc4f085750f1a214a02fccf300bd06ce1eb8b2a82f7252c3d6405f81c6222c6e08cf31af60c946e4854d02f605cc02f408780b213240b7823f09ae105c04381b2845b35ec6798b5b06ce08b20bdcdc119e635ec1928dc916b6038c0bd854c859720bc33b41f599e60dac6e083251b9237740fa429d9a1633cc14e42c996d20fc417b42c7881e1eb20ebcb65096a068a071cdc11af60c946e480e3069a0b1a0decd9d1b3e16dc0eb81bd131e1a0214dc81905362da2163ca4d114e37042a68a4d056b1fb402f42ab8f261ffa154cb4f091e05840ba825d0589023e19b808f07520d6a14ec27f1b820a940f28a3483eb2d040fa41e39db214840f1420b9b82342c0508dc91baa3774679827f054a28d45ae8b5b03e61bfc10585a685370adc25a84d110e60c020c0cdc11a1602846e48ddd16ba33cc0c08a4d0d42001411586590b4d0a5e19b82f8830302846e48cf316b6377452686a1030208b2148c02f03690a3e5b08b5f04962d6a146cf691f4200d478b8a9883eb342c5ae8cf316b61adc10581f4850f0a940be4283828e1e5c23d427996b615e2134cdc107660ebc134868681973704679836b1682032c5ad4269830225140a84265853e17fa131ce9f16ae299c0bc8b53149a0604199425783e6117437f42118f021b72106c1af1dc1082e10686d282cf33cc1b58dd51b822d0474f8b5b041606043f689cb161a032e06581670421092e38288528493284c34a424796ce284c5538b5d107e2c540cd4241850a0f1435141c1835607020c6ce9f031a0bd2117c19f0e5a164c7bf422d8be6169a112c4bf131908865ad8b5f16c21c14429421f96ca09dc25a80ef07f214ec3308337079e2afc10cc513075908562b08b6483873b840e142119b822a1436983e283773e141568f9b03750786776852103c1083e18c8a7884132d74685885901c5078638081e083af36746cf85b7037206f40eb420796d212c445242019af60c920f8cb4109a60c220f7c3df09a9075e1da83bb16e9065631d8a0303ad00d67b4819516c9002600d8009128627cc4c9877f138622d401a41e1932207820eac52b080d0236122868c801307bc00d800903aa07c44ac8b650f1608bc13b83cd16d2048425a82bf12a2023443541f180122d945b3801b03de)) (q (ReplayFast.packedGroup 6 0x1ee43618089135a014c158823d08be00de1eb83c506c20bb416e803701fa098209ec07700d62da402e8b61010e2d940bf8dff19e609fc00d8dc1054a28d45ab81131baa1fec103836f0a923c5c2028f7d07fe148419b8ed90b263d9c776813d094a1644268812b06e62644394815d05d6055c1108a951336207c0ad8a4d0fe2000c0bb417f96d2021c5b0853516b610141ff829b0f260fac1a386a70e1610e416682d515ca2b7c4ea87eb09be2a3c55084db1126093c2918af90b0a0a2a02ec06b010e01dc14d83370a5e2d945b48b5b08b2146c509805d179601545b085350f2617ac314856f04b2148c1d68af901d6000c0cd405d810e2d94297851b1426116414d8b6916b62d843c983eb00aa067403b852f0a362da4043806b03062d845ad87930bd6015432d84b910320cdc28f854902e205fc2b787a904b225943de814f0d860dc40db875f00b906762a0856f0d4e25943f582d48337193c1ec809305aa045421c417f82e201dc297851b16d2021c035818316c22d6c3c985eb00aa196c25c89050bba03ac31786c30ade1ea44b287bd029d04c619b852f16d212c42de828507ae0f140988299048d05de11588b1078a0a62035c08705360cdc2978b6516d22d6c5af8b610bba1c1408984930a360ffc5af882d0dc22a9c035819d1126156a084c81f1e2e07aa03bcb5b13b62d945b480870ece066c5b082c707fe104420984050a6a20640bf829b00ee0964304894f0f2217fc08483ad0ee62be41c68541027a1ef42f1827b0b0501de0438b650ece14d40bf8b5b1032276c03b824f02ee04540d0898104c9017e7768cf304fe37041528d7b064a28d40958b571a160dac02f815b03e2021c5b285931ece207c1a2872902ba0bac0ab8221152a3c5c4cd42c990321c1c4a98132858f2d840438b65070214bc28d426596ca0efc05d825282ff2d6c40c89db0b66161c33a817f00ed088e4a98265049d066e5b28b5b16c2021c3b38b5f154e156c416855e83072da41638b5d16b62d8440c8571022614bc28d83ff1bfe33cc13f889f1a12079432282230036370451a8b57066e124c37585211db22d94776818b0336097c6c681830dee0dcc00f8f7d0a42021c5b285931ece3bb410f8b53103e0d14394815d05d6055c1108a951e2e266a163cb5d16ca2d84125c0870ece2d6c29a86bb1635091e46c80eb052d088e5ae8b5b0ad22d7a0cdcb5d107e2d6c04389fb154e091c3e4819a8363088c0d8824a858b14ac19b8b5b000616cc32783f701260e6434042b993360ad654a822084970bac41d824a855305b415442ab842a07ae4c8899b03d503de07b8f68801710cc00541eb952a067c0f542a9952a07aa14fc1e9065a0a7a096c12d0547232c45086a08543058400c822a853f07a419882428537156458a836e81e33bb429081e30636079a06cc81f01e2195406c40059b1a33cc6bd836b0009097e0b080191396097c17c41e39d3e078c0f382918fa62102121ce9f167a090a053c27f03ca19146bd80a683672c340d94145828a0ae2147c4010682159a146cb5b067907860f08a2903e9083674f820c851724c4362424b9f2a0df20f6c22102b207b20f5c22102b207aa121c1e90fa6077a06cced91671021e0438b5d049603645b087050485036612580d916d200bc0438b5d16ce2d7c04b828381c2090a12dc3370925092e0438b5d16d22d844178b6701b210140d687d684930d04113413982720f8c74a828a84870aac5b0414396d6050c14141ef8486154c0f742419f3616ba0b4cf9902d105667cc815884473e6425942219f3216ba10fce950fe505767d0815c82d73e840b54191934606420fac67b032107c6281819083cf268c38041e38cf61c020f0c67b0e05029e053877483bf1b6c41341c58db63b8a0d9cb4f1dc5063611d86a8804b1b8c0c64013804a2d82006c0130019062e1658b5c825f0d4c0e2412b96ae1bac0e24087844203645b4808716ce2d6c04b80e110a5021e04380d9005e2da2094c653018d021e0438b5b0233092c5b04087810e2d7c5ad8b2716c2304400d83b1124216243848653018f27cc54989c2810f2d7c5b38b6909920364202812f16d203645b08b5b10a61c2c38485d5103233cc13f8b5f1b1a08043228dc1146a37fc5ab86eb1e2e003c5b384c9080a3e847bf87cb1db235ec1b581190f3227cc3298e8b05aa270c321878f13ca275445a8987152612ec37d8503058e1ea435386331ece342c41881e70cd619bc02f8d211d2604d406389910e52077c7cc8a95133603c477082a902523a9c00f80871d3d04665b380d916d22d7c5b08b5b10a61754384870b1af61f2c76c881919e609fc6c682010c8a370451a8dff16ae1bac78b856b0ada14bc00784c9080a3e847bf8eed09d6152c19b87810dba1f5c089821f057a1e546ea81f105f204ac0128e9f038a0b4400c88eb0df607d428181191ece1b540f1412f89421c3c0c5842282333e447c9812f0232026423b412f8a9617940d98484823317941208484819737546bd8cf3019604bc00f40d981b2046400781fd16c101de549807681af3a7c06b411996b62dac5b085dd16d62d843c580d916ce2d7c08c8b6516d213241f884b516d22d6c2f582bf094d04665b58b5b16c21e2c06c8b6715da2da41a784c907fe0afc2b184a709761b340f0870b02310786444811881af) (ReplayFast.packedGroup 6 0x2dc5ad8b69004a01dc0d6824509f6017c42985d502320cdc028856b0ada021c26487810dba086402986d1089e0ac205bcf7d016e087c0bc8037041a051402c84c31d1606dc0fc86c281731e540098b5c816f032c1188a8480ef017c02e85211dda3b645b480251bfe33cc13f8b6100a2006c6e082a516b600bc08981191b1a08043758a3516ae37543fd8d7b06d601ac37b837310a6175419b8087001e164c78b856b0ada2f743eb83c71efa01dc17b8f6713221ca40ae82ad02ae088454a899b103e05e409a821f1d16032c4f088ad089a342a03bcb69004a00bc5ee805d0fae3df419b83c700be14847768ed91bfe33cc13f8b6100a2006c6e082a516b6044c08c8d8d04021bac51a8b571baa1fec6bd836b00d61bdc1b9852f010e003c2c98f170ad615b474f815b103e00dc4cd837b041a1ca4065815d1a160ab44fd801302ae233c4c382211d16113454a8841079e3d9c59c8233037a0a8436b405f80ba14847768ed916d200946ff8cf304fe2d84028801b1b820a945ad802f022604646c682010dd628d45ab8dd50ff635ec1b5806b0dee0dcc19b852f010e003c2c98f1717ba2d74684818b113e27ec417825f003e233c0d6821f1d161f5c5a981451efa00da02ecb6100a2006c007808716b6214c29a870b0f9500de77a8193133600da028cb5b02322d7a01bc37b130a06ac5b781ec804b2da401284b507f2021c5ad803700ba158402f8b69004a00dc043856116c2006c028405f866e0f0429e855916c21e4c00d88190bd6003c3148a130d2e02ec02a81b50f5a096429183ad04a603ac162405d839e073424640518702003a01bcb69004a12d41fc8b5b16be00dc3ca81cf039a0eb45b087a310322e1201bcb69004a2d7c5ad85610bba2d82012c05d0a423b64679827f006e2d84028801b1b820a945ad81cb1baa37fc5b481cf0f2a021c5b285931ece3bb440c81331b1a080417486eb0ff62d5c0128411080a143c1c68f7d1e2e35ec1b5806b0dee0dcc4c8872902ba0bac0ab8221152a266c40f815b026a082c74581f905e6017a035ca4d10c204b202fc2ef109d009601b805116d207340e783ad00be2da401b81cd039e0eb40288b5b0396196c25c84b11af637fc679827f16c2006c6e082a50f2a20640998d8d04020ba45ab805d0a420cdc76c8dd5010e2d942c98f671dda2c5450985eb1132112404b82c10942342c0c085911efa02ec74f815b0256066c26785f303e2207c291801f068a2be41db820d0e52000c77a816d02ee2a5401282210e7a06c202fc05f00ba14847768ed9006e37fc679827f16c2014400d8dc1054a072c5ad8795103204cc6c682010dd60ba45ab83371baa1fec5b481cd039e0eb432d84b1097235ec1b58bb70a3a15240358a4d025a0b440bb406b8dee0dcc12d8f7d010e2d942c98f6702b6042202fc0b9084d017601b8b610396021c5b2838119e609fc028801b1b820a1c5ad8dd51bfe2da40e78bb70b263d9c77687670a42096c7be80070a6a206412582c91d3e2d74685829d1b1a2d5c097805d0b4a095478b824f04f23a2c5338d7b0302210407889910e520574175815704422a544cd881f048607a4087801e80bb33cc13f803716c2014400d8dc1050e072c6ea8b6504960a745b480071bfe2d5c0978b5b010e1d9c1648d8d1a162d7474f8381176e096c7be8337039a073c1d685931ece196c28e8d7b096203d425c85430a9206040c3813701961b547458243167a03c410a83450e520574175815704422a540b681c501ae0a84586405196b600dc5b0879516be20b42af403780d6021c03b85211db22d942c98f671dda33cc13f8b6900ba104c2028b611efa006c6e082a5006e0adc1d68f1704b202246ff86c307560e941008a3502562d5c1b989910e52066c089815d1baa0bac3fd815704422a544cd881f02b629344a2832304c60144745403799e609fc0358b6900ba10440c18b6100363704152808716ca10147be80770536148476c85931ece3bb478b817f02260dbc6ea8dff02e236341008a350dd62d5c01b8bb1071a35ec044836b0d860ea41d28371037204b45a086f706e62644394815d05d6055c1108a951336207c0ad8179045a069410f403780ee01ac5b4805d16c2021c5b2817f1bfe33cc13f801b1b820a9414d840502e236341008a3516ae3c5c7be8521066e14bc76c85931ece3bb401b84b9079612946bd8299046613441b581b91d3e04ac09680b506e60aaa01bc06b010e2d945b4805d03062d841038077053610140bf817106de152419b8abb003614bc07e813d090e02dc029805f00f608f422f8285006d017e5b2808700ee0a6c5b4805d080a01ac5b0817f02e236346798d7b06d60ffc2a08a6f14e637fc13f801b1b820a941008a3516ae1bac0898dd51e2e3df405d85211db2164c7b38eed0666017c00182d10ee61fc40968b4103321bdc542844506e6087c745899116a6051439482150551017e5b2808700ee0a6c5b4805d080a01ac5b0817f02e236346ff801b1efa0ffc05d8521066e14bc76c83d90c9e0a5c0498289051a017a05bcb69090e14bc2d28131011208f405b86c30c7e06dc2fb83f6827b33cc100813c83372d6c5b480870f2601542b74171810e2d6c30d8893059103f6035808716ca2da402e8183040e01dc0bf836f0a920cdc2978cf302e21b84100813d090e)))) (q (q (ReplayFast.packedGroup 6 0x1a220c5c2bb13e1055e0ab82ac82c72d7c0048dc10865055e0b1802b02ad01ee03d8b6a826304c45b5400b80162daa047c08f16d503de01580f6821f00ac08740b7816e2daa01bc02b006d0576015815c830f0a0c5b5415980560562089c02b022506160158368830700ac3eb418180560aca0bfc02b09e105f6015856082f312ac5b5415f87d62daa092c60516d5048e0158510820b28345b541018056146a07ec90516d503e6015875881df22645b540dd8056137206dc96316d502ee15f8b6a815b2b845b5409792ca2daa04ac94d16d5022e5098b6a8107288c5b5405196d61e744aa8274804b1cfc4e780bb171a00940e88f7d03a612fc028402b80562da2040c24d01060202033c03901f10156091812500c100ae0158b6116ba1e4c009402f81b60d72015cb61005600bc02a879302fe024403f83370a5e2c741e681050d861694126810104520a64075851f012a0e84009890506da0ddc025811680ab00ac19b817f0a5e2d843c98b5b010e0014007805507d627cc50c817d12b20294353824f13921fac2a8402b80ce0cdc015406796262d6a015c3cd02fe01fc5b08793001600bc589802b02fe01fc5b0809100ce05fc01783f904de21fa033cb1d0266118c25a827716ce0ea41c080fd01de0eb2015cb6507022bac0af8b670056152c26481ef163a09f4387809701ba09341d6881d08aa019c3ae82930bb2196c18582dd02f20bb40568197031e022c0ff417f96be2d843c9882d0f5104c65b08793105a0c82016c131005905f60178b5b010e0154255809716c212042f5417985ce127a023c989008d04161a0810480fb174403e417786e20d8a09bc48116d5011e5b28047083204da0bac89916d5017e6e0805e82e3342c0f2416d81220f345364167871620da0b2c74f034d036e06d85da828b25645b54137896a018209ac13516a60a8435b40af815e2daa097cb6b12ca1e74347412b96a620e45568290823f28d409540af80161a4204ccb6b0f26002c4a6819480f701ec5af870500f62d7c416842480f7002403d8b6880130024016407b89a202645ae80590f2601ec268809916ba016404880af0a5e047a057c09109a202645ae80590f2604bc005853f0a760434039868316ca0ffc50e8b67087205943a1843f015e24140d4407b96b617ac2ee890500f504be2688059023f1e4c482811f105a1ea208fc07d00f617540c640738a7601cc08640998f26004a01dc2a5146a1bcc01d8784811f0f3413882990d8e0772034cdc103e6023c12b400b962a021c005816d162e002c2908ed91bfe2c54043814516be00246e08d8d0866059c51a8b571826004c5ae88590dd6342c78b811f1dda3dfc2ac80990c9222b40978cf501c61bdc1b9813700d233d4043800916ce2164466801e80d3056c10a899b06f601a45358f6681332c5c00585211db205145af8b1516ce2da42648dff010e00246e08d8d08662d840b38a3516ae304c0098b5d10b21bac6858f17023e3bb47bf8b11160a15647458a6b01321e3c7b38e9f06e6264453380691032214c272870b0e121a9c3e387b31baa37ac3fd8a4d108210e402982d513ca2bf20b6cb6514d504de5b38b6909923dfc10f8053167a3a7c04c412f96c2180c42940699b8233d46bd80e3026d002e5b48dff162a021c0a28b5f001237042198b6102ce28d45ab8c1300262d7442c8d0b1e2e002c08f8b171dda3dfc5888b05162625340038cf51d3e04bc07186d516921ea416a8e8b105201a44ec884104862bf40fa8b0d038a02ec4cd837b0196009204cc087163a2d9c14a83dd072e026404f822d02ca212a034c0091b821f1c3d98dd51bd601a20b3c44b038505860c2817d0cae3704152414596c21c145b0882d18260c8209ec15b056d04de0ad881f1336009454a89850e5a3bd40b5820d055a0f8c0b18475044104ce1cd80f50499047e5b08c13023e20b43d4411f96be2c545b3808716d2101401784591826004c5ae80b1963a1e045a340ab815602c2007c02d001d03065b3855701aa17640d7400980122d82052c087000a2c7c44d895b0f2218940a780c1118500b650d8b5f16b6001401688b5116e2484133402d96c200144f98b5b138622ac01689570f1a081408f402d96c200144f98b5b138622ac01680a481ef3d9c5b28e9f02b6207c4cd884116723bd44c281d1045e057407b82ac816b02d45568b5282632d840048a1b16bd043e09a8841103e2ce44cd8ef5130a0dec5b781ab02ba043a028c16b00a104664f989431399014602882ac821f08840ab82ac8213277416a40fd879a2d9425a80fc80ef01dc5b440fd96ca14ac4a88891132903de0ab82210482164c7bf883a81eb0aec12440d793e622b44eb89431399026604c850114bd032e7768521166502ee4f685e7032502de25583e6816710745b4407787f217ea029c5211dda07a410a899b06f62ce40294005800a2dac0438b5b16c2059c00781c112ca258c3d6406b9d3e1b540f1405f84d2211402ec16102ea0a8405940539dea2614012cb6f0e5a05ac01282ac80a308840b1402582c6006e110824101ee20ea002cb69004a37fc679827f16c2014400d8dc1054a2d6c017805d022604646c68201146a2d5c6ea87fb0dd6214c2ea85211db2021c00785931e2e15ac2b68eed1af60dac03586f706e6017c03b8795035a004c1228d0b000a) (q (ReplayFast.packedGroup 6 0xdc022800516ba2f740c180b080af05a410a899a80a32d84429870b0e121f2a026c11316d1009e002802710b20132013cb5d081e009a026cb611bfe00b40228d0b01c6030c67a4045881e009a01bcb61008a2d9c01b804c80933a7c77680111ece00540b1802d1b823c5c51a811f0ff62d5c5268a67128a0a84290826303ce06ba01bc03704aa2da42d280050a5e024419b83cd01f204040e68b47075a09ac0bb875e808b2da4202854b066e037201bc00500fe00040e78b69068605fc5b3876703362d72008cb61008a00145ad80110a5a0cdc01b4045802229aa01bc0a5025100ce5358004802305ac02b8b6116d201245ae80010022275c43b8a9700a22d9c02683e50fde2202008cb6116d201245ae801516be2c74016827d02c637046ff8d0b0896001c08f8e9f146a2d5c42c80011e2e3a2c53380ff00a237545b38f7d002215b40d480a91dda33d407180d110820a7c0fa821513360dec02280cb1d3e21640168cf501c621046ea8001044a14b400a8d8d1e2e02441e6803702b235ec00f817300660712026c0010ece013202bc04916c22da45ae88b5116e01345b38051802a2d7c58e807f0265013600a8b5f16d2001c00080250d0901264fd8281116a066a022cf7d003500d60f0803c80570de40c0401b96de1cb400d815c802b2d8400a802b16d1009e325814b033500565b38705002a2a9c370882d16d200040d68301006a1734013842e806b000429a8a93154e1c14370882d16d21d6c39387e3004f224c244852f066e060200ac13f029210ba008c17d036a073c0e683ac80032d945b483f9001e024429684b5079a013413b8001056e083c536400196ca2da41fc88c102a609dc25a84310a5a013400783cd004e0244000801500220af401f80450606015c0728066802b2da40138b6507f223040a98277096a10c4296804d001e0f340488001071607540738035002a02040d84035801e0f340488b6516d20fe44608153004e09dc296804d096a000412683ad01ea05b45b3804114f2012405480ec8067370412e8034804f2d940078337020d000600780010f2a004c5ae823b060a2d7c0ec8b6916ca14b40198b1d168d00366e081e900ba077a000c00f00022d945b480cd001a06c405e80bf07f22e4429688c102a600e41c583ad0eae06041b881d4801b2d94535800e80032d940078b6116d212d41fc800d04da10c4296802703021a9421e8b67002e000414780250f1a2072013c341001b2d940078b6907f214b425a8b91046e08e403b800d13f60a0445a819a801b003c5b08b6900a22d9c5ae8b91001a009c0078b5d16d22d941fc8b91001a12d458e824d02a618aa013cb5f0e0a20b438885d1004e2d941fc84b502a618aa013c24d075a009c1ea4077820e0f34460827714fe0cfc0a98357049a0eb40888027007e0c0c074810316ea15b403b40a996c200940bd82c28107020c01280b681070f0c4a3834b02f2020c0978125152625cc08c40798a5e02a202fc96912f21a0a028cb6507e6060a012cb6900a2044c0124051805a370409f81470f9633d413f82a503622d6c42c81bd1a16079451a85551d1622744a782d513a2276478b8e9f1baa1e443fd847d00a205240a3813f0aaa3a2c3e58b5b005a33d40d88859037a342c1118791004a253c16a89d113b2032412c8f171bfe1ea4416883110522d7c6c68875163a04cc0718f7d006e051c063405196ca3d9c2c98dff0f522d5c41688311052299c6c684e1101e0344071805f00a21f444ba80f1003e0b4c4c8824300f208540d540519d3e299c09a805080bf253c4f9889b034901467b38f171d3e210453381e1132200b477682151336067c0ab805f041a032a01bceed1d3e21040168dc119ea09fc1528b5b10b2079451a8b5714ce14b444e8dd50ff611f42908337012203c4203801f0752090c31d81b3006d00960168dc1027e051c3e58cf504fe0a945ad81bd1a16079451a894f05aa27640a485551d163c5c74f805116d204dc4d380ad12de25dc3e88dff0f522d947b48f030cf22d5c08f8a67004a052409f8051026e253c16a89770cf21f143d440259baa057c319882d10521ec43fd8eed16be2bf46f58a4d00d60344095884113222a1459c8b0d004906f60a4819a83632d7411a88b5033506be4c8881f0357266c0b441a996c214d406341a7858633d46bd8b5b1bfe00b46e08a4d0412033e067819a82af3d9c0e8822102ad066e5b08235116e066a063cb6113e6250c16a889b1386031c4c381a58c6625c40cc412996c2214c384870b025105a67be8b6716ca3d9c2c9816882cf3bb40ad821503e2059a0c8c99b0c1e069206ccf69048603640c881a681b33a7c1218b3d01b1069e4c8899b034b3da45b28b671efe12fc0b4403d9db2148401e40ef9af603bc53441a187c227ec46a419d9bfe2932033c06716b904ee09d866d01d905ae0b580048337254c0094199963e086a0b5cb6116b6276c08c800f010e0bec29a8a9282cf26440b341698e5205a2087ca4d021d059e394816682d30ad40ae412b83d204ac4208ed9000e3a7a0b3c2b902b905660118834802f004400b816682af055c0ac816882bb055c0ae816a810300e4040402b880a00ac2c7405580aa003a0c9c4d104590596005816516d503fe1fc802b01fd063e005846080e714bc0398b6a81b3036410a40838106) (ReplayFast.packedGroup 6 0x84c08680730be20ffc04d402588d630243b44023801e02645b2400f804600b4084800f00062da41f8802d16d20b0c001807f16ba002c04c80470a7e0052011ca6b0009003e002800916d2047400183f1096a003c264801100460f340024023804600fc0218041018a2a7c0e483ad124e29ac5b483f1000a2da4016807f16ba05bc26480c1004a024c02d805715260c3c2e881a0804700145b4811d14d600b416a89d7031600e40678b5c8033155c001400f800a004c3e7400396ce000c015800f0a7e02b2007c005001e2d9c0018077079a024400c833b006e0124114814d0f1a0634009801a803b0d1c323401b96ba15bc323401996ce0254001400f96ce000c03b802b001e01fc5ae400f800a00245b48b1d001e14fc056400f800a0f34048886b010609ac07d800e800700145b3801100122da45b2853b003a00b4033802303622c7400c8ba70172001425a8b6102aa14ec043842d07f604840e480bd013a000c019806d174d006600280091b8200b45b48007058633d413f82a516ce06c411f80a31e2e3bb474f8dff1ed23df410e80810032012c6bd81a710020c9450f8a35023e3a2c5ab884114ce00d40958991042a266c54a801b0e5a05741108f911f262a040a889851dea2ce43e882d4817309b42e34081800a167418a825080472da400e8007000100760028a6b16c900460028b69003a023c5b484c902de008404080050aae0f34008401d96ce02dc0408b65096a047413980b9000a00740408b65016e023c033853f00462da40d8809107ee2c7446f8406817300cc451812101ce10c205bc3cd0009023e00283cd016d020600280770056023a008c00501aa037c1ff8081002214fc048835701ce034c2294021804200745b2827303ad02de19d802d053100c60df8030810f00ac0408087006502c607388a2810709ac2e3400f800a093446f8850800b2d840078079000900d60f4803480030004041405f8002017a057c00101dd01ee000807a815b0004057409980020262055c00102c902a6000813080170004005408f8002023a029c00100a502960008186812f00040ca409580020702049c0010285022e000869e81130004005405b8002016a043c0010bd9020600081f680ff00040ba4079800207f203bc00109cd01c600081fa80db00043184067800209d202ec0010209015e00082fd16d5014600080fc809f00040c7404d80021192024c00101b5011600080ba807700040a240378002025a017c001085500b6000809480570004045402780021a3a00ac0010d050046000867e800700041578b6a8003009c19b80030a5e2da400081cf01120042000c00300022d8400a85350056194c12a8027066e14bc5b485a5005a000c015895b16c2255c3c68863060100b6361837506f206040e686bf168d00ae0008b61002a14d4001802d000600ac0138b610f2218940a786c2805b27cc54989c280572d8400080150a6a000c1d589f31136066454989c2802f0244497401596d22d9c0438027002e00ac00a8b5f163a1b72015cb6716c22da42028b5d105e06b40c1401180561b0a001c005079a009c0028b69002a2d7c00b8003080a1b740c18b1d0171000e5b08003005a1e540088d0b13f6261c4e34011804e0014048852f066e0d745b4818106e20db46ff83ab046600bc00a8b5f002200dc26882b7009d00b6016801516be009c2978b69066e001400b809106ba08cc017806d082607340758185024609441b6804b00260b943d4402d80262d72008c0151b1a009c5b4802d022637546e0802f115200ec5ab844b0ff62d9c2908eed1db200447b3816300023c5c08f8373132205a44cd821502b6012452681bb1d15000e00a802716c22da400181cd0f2a00145af801700da2d7441787a8800737fc0008b69005a009c29783370302152c5b385931efa0014048835d06e215241d1802f046606e442781131baa14847768ed9002a058c6c68b5f1b823c5c13e8017036e000c0368d7b01d60a9c2f08251032605341d087850076012c74f811f00e21fec5ab8373065e0b844588e8b021d000e0008b6116d2009c29783370302152c5b385351bfe15640028091046600bc5ae8d09105e27ec01b8251029a000c02280151b1a009c5b4802d022637546e0802f115200ec5ab816308961bac002827d012214bc19b835d06e20db42a583a3074e08cc0dc85211dda3b640088f6716be3c5c11b8d7b097a2dcc09686f706e626440b4899b042a056c09e804e808b04ec234846f0c3a18842e58773049e1df444986b90f76004a01bc0151b1a009c5b4802d022637546e0802f115200ec5ab816308961bac3fd852f066e06042a4800501220d745af827d036e0e8c1d3884f0a423bb476c80111ece3c5c4a280790156293411b86f708be262c2de84bd06e613a44c8831705c23a2c07b402f804e00bc00283370a5e12b4138402f805e0cdc0008b61010e27cc29a8023003a009c29780a515260f64013800116c2021c29a8023003a14bc4e68653022a024c327402f866e009c048852f005e0f32013c027008a2d72013c16b16d200545af8027163a0842013c027000206a45b3402780a233d40268b61002a2d7c5b480071d3e009c6ff802d1b82058c6c680451a16112c51a8b570daa047c0028b5d10b200447b38f17003e2cf412180351322015c5b4801516be))) (q (q (ReplayFast.packedGroup 4 0x29ac0024001800e0002006c005001e3c5c001802f001214ec5b48121007601c425a8dd51b822d9c26480b31456249c6bd81890bd602940a08dff054e33d45ae8d0b14d205c410480e3054a015405386eb00d21bdc006803900ba01446c6801f043e006c008838506fe0e0c2ec8197022d004600c8f011e060ecc08589af0c76004406c400d96ce3c5c00a800d000a005c085400d80320094004800701ae3a7c74586d510820032012c00516ba12d476c8091079a09dc0ad892f0b56228c0d18059011a018a007c005005e14ec5b48121007601c425a8107000e00041618b67099202cc515808b031202945ae8055044e093401c808500ea03cc13b800e8037087c121801b0169008e1b9806b0037001c76c4019903e064401e800700d500561c2837f0235004600284b5063209dc53c4003805e000a007c1d903b610b2001c0050032000c0b78b6909920024007823b172206343b4866701c21c2c0188709009a0044007818d0e161c240268b6901c2000c26481c703920eb40598b650016025a008c089012e0054013801316ca14fc1ff8b5d096a085c0378060801f00140018b69001e1e042e38b1d00fe2d72007c00500460f340048091001e2d9400c800302de00445b480250016025c19d8037009200d400280410026006a01ac59d00ca) (ReplayFast.packedGroup 3 0x2154187822b03e636342e8819d06a622bc37b802308ae093401c81b9013e03cc2fe8b0b1bfe0c041908127043e0f7c09c8203103620c40148052801f08a443581b9003a0bc416f8041029a3a2c6bd822b16aa01ec44e80a10de63a7c37e87fb1bfe15bc05781f30546059a006c02f0025001e0178007000a00bc005800116ca025c024803700120cec04c8b6900e61e3429a818d0056013c04883cd00a200745498005079a08a40488043029a0c3c42a807c800f004c5ae4001800200cc016800b005e017c16a400196d2001c0028b69005e048401d8071096a00841398b670862000405b80b0800f01145b4800d0002)) (q (ReplayFast.packedGroup 2 0x23c19d8f671baa37040c6800d16ba342c45482a51e2e003c5b4800300022d9403c800716ce003478b802f0016025c02480370f1a3dfc04c8ed9011e375429f8539015622dc42980051a1622a40b080091b820a945ae8051163a2164017818d0f0214841e680911dda33d43238171008601046bd8a350ff6) (ReplayFast.packedGroup 1 0x2d840008b5f0e0a02a2000c005000600bc005800116ca025c02480370f1a01e404c80071efe0f3400480911db2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000800800000802000040000000000000004a020000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000800800000802000040000000000000004a020000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000800800000802000040000000000000004a020000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 77, 85, 87, 90, 154, 173, 183, 207, 219, 234, 250] 0x40004000800800000802000040000000000000004a020000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
