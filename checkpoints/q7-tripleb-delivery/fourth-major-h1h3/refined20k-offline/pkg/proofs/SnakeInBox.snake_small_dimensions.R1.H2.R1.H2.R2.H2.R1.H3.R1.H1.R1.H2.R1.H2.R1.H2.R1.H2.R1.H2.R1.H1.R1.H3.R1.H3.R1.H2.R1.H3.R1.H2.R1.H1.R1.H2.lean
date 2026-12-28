import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15e6b5294)) (leaf 0x1722dc4c839)) (.fork (leaf 0xda1a432845) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1b22e44c889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762b4558a3) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1857032aa)) (leaf 0x1a631461883)) (.fork (leaf 0xe21b435865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca31452865)) (.fork (leaf 0x14227c4c821) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa34c62855)) (.fork (leaf 0x15e27c4888f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c456891) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14f86e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433865) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2844e895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c64851)) (.fork (leaf 0x10ea1b) (leaf 0x123816))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d479875)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2644a893) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x72064)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x164ec2582)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b627c4d88b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e31c4784f)) (.fork (leaf 0x1f61ec3983b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622bc5388f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2bd)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c629451883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c698c7)) (.fork (leaf 0x16224446889) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62dc59893) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x152874)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde1b435863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718a3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b6354698c3)) (.fork (leaf 0x15a2444688b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ea1d439835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd619431843) (leaf 0x15222414809)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1616bb574)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432825) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b62744d893) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3446788f)) (.fork (leaf 0x1021e43b839) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f63d479873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x18bf102ae)) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1822844e891) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea35462855)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762d459893) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1736df2a0)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c234466851)) (.fork (leaf 0x11e23445883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d236464889)) (.fork (leaf 0xf21d439865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23a472869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2744a815) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x168eca592)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x17a2844e89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de2c45782f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61d439863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c63897)) (.fork (leaf 0x16625449883) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7)) (.fork (leaf 0x17a2d459895) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e6f55e8)) (leaf 0x2023045f8b9)) (.fork (leaf 0xde1ac2582b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e22c457891) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da344668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722c454889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c698cb)) (.fork (leaf 0x1422644b889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 58 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14b866)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc5582b) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1887092ac)) (leaf 0x1a632c61883)) (.fork (leaf 0x1da1b435865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844f821) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215429845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2d4598a3) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1706d929e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d21a433865) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846e8d9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c2344668c9)) (.fork (leaf 0x19224444809) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e29c4782f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b232462889)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1161a5) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2744c895) (leaf 0x12a824))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x165ec4586)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1a433827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1b62ec4d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c2782f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x108139) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c62ac51883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be3646b897)) (.fork (leaf 0x1a22c448889) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc60881)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x153876)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf61b43582b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239471865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e6354698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c4578a9) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1d432855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3345686d)) (.fork (leaf 0x1d22a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63746d89b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe619431823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1626bd578)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62744d81b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2b5)) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c71867)) (.fork (leaf 0x10e1a1) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14224447889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762dc598a3) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x17e2844f897) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19623c45883) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e3346588b)) (.fork (leaf 0xea1cc32855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1111e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b859)) (.fork (leaf 0x16e2644b893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 50 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(start h 2 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14e8ec)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c66891)) (.fork (leaf 0x18622c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61cc29833) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x5602c)) (.fork (leaf 0x17a2e45a895) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x181efc2a8)) (leaf 0x2023045c8a1)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1c22844f89d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da374668c5)) (.fork (leaf 0xf21dc33837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1722644a889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822e45b839) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15eeb6294)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1b434865) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc33837) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15687c)) (leaf 0x19631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x108153) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e22c456831) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16f6d729e)) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0xd219c32849) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234467891)) (.fork (leaf 0x13224444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d232463889)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ca2b452825) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x7506a)) (.fork (leaf 0x1ea2e45a835) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 54 5 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1656c3584)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee1a433827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x107131) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4d81b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x102a03) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x63e)) (leaf 0x1ca33462845)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c629c51883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c69897)) (.fork (leaf 0x16228448889) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a6ed2a4)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b43582b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce38c51863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635469893)) (.fork (leaf 0x15a2744688b) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da344668cb)) (.fork (leaf 0xf21d432835) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3945686d)) (.fork (leaf 0x1622a453889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(finish h)⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x161ebc576)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b62744d88b) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x18ff1862e)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14227448821) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10d18f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x151872)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e234466851)) (.fork (leaf 0x13623c45883) (leaf 0x124818))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0xf21d439835) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235c64859)) (.fork (leaf 0x10e195) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11620c05803)) (.fork (leaf 0x1722dc53897) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1696cb594)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2744d895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678cd)) (.fork (leaf 0x12622c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61dc39853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13625c49883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x4e01c)) (.fork (leaf 0x16a2cc4a835) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1548f8)) (leaf 0x2023045f8a1)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239462865)) (.fork (leaf 0x14227c4e891) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c457831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1da374688cd)) (.fork (leaf 0xf21dc39867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d22e454889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c6589b)) (.fork (leaf 0x1b22644b889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xea1541a815)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x160eba296)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ca1b432845) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2744d81b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a233c6384f)) (.fork (leaf 0x104177) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2ac4682d) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x15787e)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1c22844e899) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235462855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1508f0)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21a433829) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720d419825) (leaf 0x202384688a1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233464851)) (.fork (leaf 0x19226444809) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23a472869)) (.fork (leaf 0x16e2a4538a3) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2944a835) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1686c929a)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3785f) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1de2c45788f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ae33c648c7)) (.fork (leaf 0x108a0f) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c63897)) (.fork (leaf 0x12e25449883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x5)) (.fork (leaf 0x1111b3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17def42a6)) (leaf 0x10d1bf)) (.fork (leaf 0xf61bc35863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2744888d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc54831) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1d42a835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1121ed)) (.fork (leaf 0x1722a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 52 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 58 6 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x14c8e8)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b627c4d893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b9)) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15629451883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a224447889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10ea1b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e639471863)) (.fork (leaf 0x1be2844f81f) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1962ac45883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d439865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x12b826))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16c6d129c)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c2344678c9)) (.fork (leaf 0x18624c41803) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1e61cc31853) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13a2644a893) (leaf 0x1298a2))) (.fork (.fork (leaf 0x109159) (leaf 0x6a054)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x15e2444788b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822c456891) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2b45588b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1722844c889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722dc54839) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5568)) (leaf 0x1f22e45b839)) (.fork (leaf 0xda1a432825) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1762b45588b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x185703604)) (leaf 0x1c631461883)) (.fork (leaf 0xe21b43582d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844f891) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19e27c4888f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103153) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1622b448831) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14f8ee)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21a433865) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2844e895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234467891)) (.fork (leaf 0x112a23) (leaf 0x123896))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232463889)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x73066)) (.fork (leaf 0x1722d44a835) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 60 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1656c3298)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c6784f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63cc59873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2bf)) (leaf 0x1aa33462845)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15629c51883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1a224446889) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc59833) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1528f4)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c71863)) (.fork (leaf 0x1be27c4b81f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12581a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc56891) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b633c6584b)) (.fork (leaf 0xf21d432855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3946686d)) (.fork (leaf 0x15229c52889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0x16e27c4b893) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd619431823) (leaf 0x19222424809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(start h 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc296)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19422825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1762744d88b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e42c839) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x18c7112ae)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844e891) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x173ee02a0)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e234466891)) (.fork (leaf 0x13623445883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d439855) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc59897) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1696cb29a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1422744d81d) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c668c9)) (.fork (leaf 0x20220438841) (leaf 0x122894))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e2bc558a7) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61d439853) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1a625449883) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x87)) (.fork (leaf 0x16a2cc52895) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x154878)) (leaf 0x2023045f8b1)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4e899) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x15a2744680d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc48831) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a23346288d)) (.fork (leaf 0x1ea1d432835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22c454889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c6989b)) (.fork (leaf 0x1722644b889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a2540e815)) (.fork (leaf 0x1722dc5a839) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b8e6)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda19422825) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a233c6388f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x188f0a2ac)) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1822844e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235462895)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2d459893) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x150870)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023846c8a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344668c9)) (.fork (leaf 0x15226444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2bc5382f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d232462889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2744c895) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10615f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2d452895) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14d8ea)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xce595242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ce324638c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x10a139) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c62cc51883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f460881)) (.fork (leaf 0x10d1b3) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1538f6)) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0xda1ac2582b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da39471865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e635469893)) (.fork (leaf 0x15a2744888d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1d432835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1622a452889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12c828))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x14c868)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17627c4d893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1ec3983b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2b7)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x14e29451883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16224447889) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1762dc59893) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee65ca)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a432849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x15626c45883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1cc32835) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2644b893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x18620c21803)) (.fork (leaf 0x16e29c4b837) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(start h 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16bed029c)) (leaf 0x1822f45689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c66851)) (.fork (leaf 0x14624c41803) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2bc5588f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129822))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x5702e)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15587a)) (leaf 0x202304588a1)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da39452865)) (.fork (leaf 0x14227c4e821) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x11518d) (leaf 0x12689c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x112a23)) (.fork (leaf 0x1622b454831) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1dc39867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b22644a889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd219431845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb656a)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1568fc)) (leaf 0x1c631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14227c48821) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3646a895)) (.fork (leaf 0x15e27c4788b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x16fed829e)) (leaf 0x10e1bd)) (.fork (leaf 0xd219c32829) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x116a2b)) (.fork (leaf 0x13a2544681d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c48851)) (.fork (leaf 0x15224444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a232462889)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c54869)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x79072)) (.fork (leaf 0x17a2d44a835) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x165ec4298)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2bc1f82f))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4d81b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x104a07) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c45788f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x102139) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1a228448889) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec59893) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17aeee2a4)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d2394718c5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635469853)) (.fork (leaf 0x19a2744688b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc56831) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d42a835) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe619431843) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [23, 31, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd296)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2b3)) (leaf 0x19a31461845)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c718a7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1e62d459893) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1518f2)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a433849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce39471863)) (.fork (leaf 0x14227c4b88f) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233448851)) (.fork (leaf 0x15623c45883) (leaf 0x124898))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1d439855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc4b837) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14e86c)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2744d895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x14622c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a29451825) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16625c49883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x4f01e)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1816fb2a8)) (leaf 0x2023045e8a1)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1822844f89d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44680d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21dc39837) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1422644a889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822e45b899) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb296)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1762744d893) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3446788f)) (.fork (leaf 0x10a177) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1da2b45582d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1578fe)) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744c821) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e27c4780f) (leaf 0x12781e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762d4598a3) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x172ede2a0)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c234466891)) (.fork (leaf 0x1922a444809) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d234464889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44e895) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2d452835) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x168eca29a)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744d895) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13625449883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x85)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e6f52a6)) (leaf 0x2023045f8bd)) (.fork (leaf 0xde1ac3184b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c62865)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2b44888d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822c457831) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1942a835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13225c4a889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722dc5a899) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 52 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x164ec2298)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61cc3583b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63cc71873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x16629451883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14224446889) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1121fb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1776e75cc)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a432829) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae35469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 56 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x16ced229c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x18628c41803) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19231c62889)) (.fork (leaf 0x1e61cc31833) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a452825) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16a2644a893) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x6b056)) (.fork (leaf 0x1722d452835) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x184f022aa)) (leaf 0x18e31461883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea39452865)) (.fork (leaf 0x1c22844f899) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1aa34c62895)) (.fork (leaf 0x19e2444788b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c456831) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2b45582b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1b22844c889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f22e45b899) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 60 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x235c11e425783fa2c9a128cb6b0dba1f7211fc977047d093649b8add1201092e5df896f04122db408487e3018e04ba124c66518de199a123c0b9025d09163d0879f0235090e291824191ae086211fc975023508f63058a3513f508ee49a893717a508e65e18b6b15f21f743d0879f03fa046c45a8aa2846b02dc097422f883630e420e422d924e3274492422b91422d0c5424225978607f40c3422392fa1e8430885ba843325bc5158a00842f25ec08d42158bda2efa109c30d05b908461f28187178d083e09781fb115a24b2106cbc1082e107c0208445025504264da8109137508265b687dc840b089c16e4203978e2ce45ac81fe840324a464c892c83ff2f1c5978cad165507f652f8a61023507ee49c8933025d07e62b78939120507de5118a2d17a507d64e289c9025d07ce0908123025507be1f28a5d1781077684a90a48303060477341db83023b920eac1811dc5074e0c08ee0829f053c6fb41d1829e37d20e7c14f1be507360a78df0838f053c6f7416782ce37a20e2c1671bcd06f60b38de48373059c6f141b582ce37820b5c16b1b8d06ce0b58dc4836305ac6e1419f82d637020cdc16b1b7d06660058db6832f05d46af419582ea35720c9c1751ab506460ba8d58831f01e469c416f82de34a20c6c16f1a4d05c60b88d1a82f305c468c41599a1605e40ac8cfc831705e467c418993f232844fe418797862da445d8aa2830b25bc51589f683071d6c6308758806700cc08b411982322eda0c0cedb00023b720bfc7eb0fda1fbc3f8812f02ef253c4a98bd282e70c5436e87de82db34c469980978ba2025c5de416b9b7604dc6de41679bba377c36f41559b9230346e541519bf237ec0d6414f9bd604f46f641079b4e36946bc8c051af503de6c780f71b21002e0058da11b1e36440a6800b02d205d46d081071a9e357c6b8800b02ea01e46d081071b46361c6c48d791af635b46ae817f1a9505366b18c031ac9041e6c88d8f1a822fe46a1400b8302041c0ba8d6102d2354c0b98d3f02de34bc0a8814f02aa059c0b5814d0016428c8508cbe8017002c666414d829a336a0b5c16b19c9059e0b38cf282ab0554681414f829e344a0a8c16d1a41041e0ba816900f205bc0b88d751aee358c6b28d5f1a9e35446a08d431a7634a468d810702b2054467d8cfd19ee33ac03d8ce8820f342c6828d07020e05da0c0c17502d201e46c58d8d1af235ec0be8d711abe35440bfcd391a622fcc699417d9af635e46b18bff1ac905e60bc8ce7026633a20bcc15119d505de32f8bb682eb355409c8d5682d301e40b98d3c80f305d40bb816902b205446868d0f1a0e33ec67e8cf719d601e4674417782e234720bac16f1a5505ce0b9817102da347a0b9c16f1a5905c668a80031a2d05be69181351a4905b60a781691a21053e0aa814f1a0105560b3815519e1059e0b5816719c505ae0b5816d2142427c65e416d8016332a0b5c14d19b105a60a7815919fd053e0aa814f19dd05560b3815519c1059e0b38169213e427465d4169801633220b3c14d19ad05660a7815119d9053e0aa814f19bd05560aa8159213a426c65c41598016331a0aac14d19a905460a78cdd02a2055484c9097196905560058cc282a30534668414f829e054484d9099196d05460058cc4829f334c0a6cbb1199d002e5d68cc08013002462a800a82970024629800a82930024628800a828f0024627800a827f0024621800a800f002461b800a800b00145f18006827b00145f08006827300145ef8006800700145ee8006800300045ed8002826f00045ec8002826b00045eb8002826700045ea8002825f2ecc5d78bce82572ec45d68bcc82372ebc5d98bca822f2eb45d88bc8822b002c5d4800882272c140054111919e001a087c8cd000d043646580068217231400341099186001a082c8c1000d040645f800681ff221c00140fb910a000a07cc87f000503d637a800681c71bcc00340e18de2001a06fc6ef000d03763748006818f1b9c00340c58dc6001a061c6ab000503063548002817f1a9c00140bd8d4a000a05dc69f000502e63008006816f17fc00340b58bfa001a059c5fb000d02c62fc8006815f17dc00340ad8bea001a055c5f3000d02a62f88006814f17bc00340a58b72000a051c5b5000502862d78002813f16a4003409d8b4e001a04dc5a5000d02662d18006811b167400340898b36001a042c599000d020e2cb80068103156c001407f8aae000a03ec555000501ee2a9800280f315440014077800e153c0024075800e15340024073800e152c0024071800e1524002406f800e151c002406d800e1514002406b800614fc0004069800614f40004067800614ec0004065800614e40004063800614dc0004061800614d4000405f8a26002202dc3550009015e19a800080ab0ccc000405386620002028c329000101360cd8004809706640024049832e0012020c195000900f60c98004807306440024037831a001201ac189000900ce0a880008063052c000402f81760012016c069000900ae01a8000805300cc0004027805e0002012c02d0001008e002802b000d00860028029000d007e0028027000d00760028025000d006e0028023000d00660028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa3a201c9f918e62802200c2d5183a0b62084c109177d08be1178bc0800f001c43e43a187422ef21ffc0011119051e0a38b0887fb2a945e143f9955a2f0a1fbcaa317850fd65558bc28297052c29440eb81d62ed21f9c9b7177d0fae4df8bbe87d3265c5de43e793322ef21efc0030b550f7620b8bc082a704dc0a9439f873e2ef21edc13d0ded03960728bb481df03bc5da40e781ce2ed2074c0e9176903b60768bb4807704cc01d43d9883e2f021eac41517810f4e20d8bc087a310645e043cf883a2f020cec13d03390f360a384ae879711ec5e243c988ea2f121e3c47917890f1623b8bc4877b04dc3564327800e0c9a1ddc47d17890ede5448bc0876b2a2c5e043b1951a2f021d7c9bb177d0eb64da8bbe87572cac5e343a9965e2f1a004c009174d0e9e5938bc6874b2a0c5e043a396622f1a1cecb2d178d0e5e5948bc6872b19ac5db4393826a16ea1c8c665176d0e063368bb68363199c5db41938cd22eda0b8cc9f120503360d880cd1b5e36c46d38da5020e064c0668daf020e36946d38db10cf62edc6c88d951afe05c46b180d91ac9064e5da8129176e363c6ca8d7f02e205366b186271ac903361c081931b22363c0a681931b1e0e441c080cd02e236046b3819106a605b40c6817906ce062c67a8be719ed0e460c98d8f07022ed46bd8d7f019a05c20a6cd791afe05340b840cd9ac603346b2438f860e0b7a168cfa305a23e920c4ca0d0c2e06221c6c35d06be045a1c5cbc716d61e7419a438993ee327c4fe43879c621d9c719422b84562f021c2c3e3022d0d9e1b38d088327064c6cc427d84fa419a1c1c27d20c90e060c98d9a82db05b469a435386a635121bfcbbd1142287c4ca437d84ce303c135437b82c2013413443799d0a1fcc7434377978a121c0c783d708f50dd67d189cb1f490dce74287f91d0d0dc650982eb13f2237408d436b920a15d40238bb486d3238c4fc43438ee6087c097800502550c5676081671d7d06667498e85186a3a1a0cacf4b12763d320c7cafb09362f0a0bec1fb068604ba0bac1ab05ce0b6a0b5c5e9041105a62b488fe82cf0c544328bb682ab0bb416a414f8bd2199207bc6dd0ea103ce0d582d481b70ecc4e58bbc80f304cc2af400b82aa0da40a7816702de376c0b58195031e002c03c816902ea36dc6d28db91ac605f40798d651ac6369c6d28d311a66036c3178bb481e734e46a880f71aca358c6d38da51a82350c0798655176d03de6af8d4b1aba35cc6c380f71b39063e0c78d6d0332041c6c141958332041c0ca8d871b3e002c6dc436982a238120aace1b1c320da40aa8e0886d305bc6eb81c503a206ce0a88e0282df06cc1b481931b3e05bc0ca8d8886d336d40c98d991b1e36446d98da7180e36920c9c16f1b0a360c0be817182b235a20b7c159031e35ba0acc19306d20dac0b7817106ce05621b5c16d1a6d0da61a98d4686cf34142c88d0686cb3b340038ece86c73c1c0028f0886c33c544718f1685c33f541708fd286b70d6c5e0903915c640da1add037061640e213ec27d20c60cc4830427d978209f45e34359a10a052c8434197a11a00248474195831e35cc0cb835302d2353a0c7c19506b205b40c7435986a6352a0b6cd3102da2ed404a8d3286af2efc77c88bd1df50d5610b811b11be27da1a9cd41042a350a1a8cda51b4e1a54347812e869f2f1c59389f911ba09121a6cbc7165e2cc44bd8244869715c41a4ca1304e10d1e1f0833d08410d16509857111b623fa080cbc10216040454143439136241a1a0c7ef0fda07ea19cd01b089e407204fc09f025d0cde1108bd0866b2f1c5938ca7165d0cce5e08331968e2f1a197c675025d0cb65a18a5116610cae45d89be865319445da429789ce0a5c13343259782121c1f0841686471114223812a8643033c0688116863f2ef44508a0912c62d0c18d40a9976e19a40548664863b2f0c01b804d08710c6e4ca8bbc86332a145e04295852a04aa18bc09301cd0c4680d8ab920390c3e4ff8c7514010c2e2448bc482bf057c1174303978a11ec61e847485ff2f04223815f08390bee5128a3317a507be0f78474842f25f410b42f991b6046a178cac115762f4a175c97b11b627e2172c61112fa27e213ed06120c609f45a58bbc85c328c45df42d193b6275409742cf8ffe2f4a165c9b9177d0b2671b8e4c85333a1414c8e86858f17743f142bb97861b6c15d411d823a2eda162c99d17790ad657e82b4845b22ec57c822c8587126415942c1937e31b44de42bf8c2225f44ff42bd8dae1f72153ca13054d0aee5e18b6b03fa0ae65538c9915550ad65e28473188e11da159c47317890ac68258147209908f6509823c855f30bc16a42ad91ae27fa141cbbf11762da4141411f823e2eda11ccbc30dba08e2155cf731f1104fe7ef813f1fc10a9683682a4855322845e0423d8c16235c4ff8cad04790a9e30b8b9511ae27ea132c26520f10a96132907685232aa45e1428b851619aa147c10d022223f2146c2d718560b4a145cc5d0cd90a261a088a517810a1e5e18aa519662aa213bcb6904ed0a1630285ba850708fc4da42818c2e2e544fe427fa036112480e427da0c213c4831427b960211ca13cc92f18c224b213bc8bb136909ce4858917120109c647f8c9d11f909be4eb8bd284cb41cc0a4907484bf1b74551424984922eda12ec5231426)) (q (ReplayFast.packedGroup 6 0x143a0bcce850ffa3a1a0acc1fb06820b1a083c159020e05e2294c0470ae2039a293c1dd008e05b2292cf2b1e7d148680d8ad52039082e718820b1c6513ae2758bbe8a3f179408d451b9ffa403a044c0f70dba022228cce310ee638ca28ace5d1cc9144e368875901c21f9a288c6d10fca03843ac450f82c6098a286c123176d142e18682d68a133a144008e868a0f058c1e745058fc6031c3ee40b3858a02cc18d450391260ffa280c30105ad13fe1188233022d13f64948c97125513ee2c18928898315bc57484c089f338c43b68e3289ef2f0c805827f0866404c81184c889eb3ba41448eea897312e45df44f39f8e11847e444f19dd2228c77544eb8bc20ebc05c87e289c70fac05683ac89c3178409743bd8d5e0ef2044c0890eb113763f584dc82fb04bc0be889b0937316c48241418fda126a09dcda71b4a04ec0a0812a89bf0ef408d44dd8fe22f4a26dcf9b1f5d13667d78fbe89af179c08d44d5977e22b41f5810f125d12e625c84d383ea0eba268c1fb025e133e456892e89732efc63685e10971133644e89028997036c09544c985c2076c132836303660a940e844c78fde04ba262c6f90dfa046a261ce651cf109ee49c858512522f1413d81aa898324046488902897f171c1c944a3978a12642514235977e2edc2f483af021208d41ca44bd8b9a267a25dc7ef0bc21f8a25bcbb7147612da25ccbbf03ea04bc45683ea896f2edc2f4858d072112d62e1839289670c6406f83b08963158c03c44af8da21fb43f244ad81ea03743f244ab9142026647f8099120d12a65e281ab094f2f142438302894b15c457088fe89472f140db82b2893f1b742f48b750fb9124e41a8492866713cc1994473977a1734239437f977a2d541bf449d8fca1f8c36885dd03f5126e36a87e489271bec4144451976a01140a080e88587068c161414583f61fec2284143828a050c5e844918bba19cc338448d95f203da244c56700f111f63838705023511ee0d38116815302a40c9809d08d50ae615c8bc288f315a403c447780860c5a23acbbd0b8e2d54239cbbd1142112a238c12f03f622bc497410d876a043418c446f9126102a233ca5308cd0cc6198839c88d72ad455b812e88d30f941eb8bc1168a0e5a04bc0971769119e44c840a870b0f841c24317976a0bcc18b4331866213c45e044618786287c5de445b98b22ed40238a151412039c0498bbc88a7296452d811a88a308ec3fa81fa889f2964226c8b307fd112e5de8a09063511165da80ef17e203a2221cbb50276110604780ea887f3df47cc443d9efa3e4a21dcf511ecd10e67938f3a83733c9c7a0418d831a06e21b3ce8b1d3d0d867458ea486b7398473a43599cc239ea0e3c1c71c9905460a88e2886af3834714435382a2388a1a1ce0d1c450c5618a83611d190c5618a835b1ced0c5618a83591cc50c560e383571c9d071e0da81c71c7106d60a881b51c4905460cd81511c1d0a163b6821b068504d64bb85c3026a1e5c2f282848577019c03182ba85632dec56c415982b20d9a0bcc1591b2a05e41a98dac833705640cd83151b2d09f6158827c85c30b8413e4437a02e40a221ad019204d10ce80b902688633fd4803442f9fea4012216cfc303a910ae7cf8fb488533e847d944279f3e3eca212cf731f15108e7a38f5c883f3d247ae441d9e923d7a20dc1cf1e650606755818088333ab40c044179d063a5a20ace811d2d104e7418e9887e33964736400b801639121c1c00b1c850d9e6ca819a82b30d9c0ac8d6a86cf359c6c04197a0fa065a0e8d07b032d071683e9080836741ec84040cd819a38b20c5c0cd1c55002e066800b1c5d05be0c58e10819b0d9c0d981d1038a03340b78dd886cf062c70b43658316384a0cbd07f032d0996837826484fb417413e4363a0b20e0a158d03505610b8681982b083b740bc0ed41d59fa207520e9cfcf03a504fe7e6813f05c23f6209fc13f1fc9073e77b81ce839b3bd40e641bd9de606f20dcceef0371060675e8180833f3aec0cf41919d7206420c6ceb503190d86739835b9cbe0d6672583579c6a071e71081b582a2382a0cdcdab02f105461a98151038e06d46e68da9033505460a88dfc86a7364c18acd671af905b667b816c83bb33d40b6419783ba065c1ac908a832f065c84941dd83ba0c541ac9088862b065c84842b1856241241ad903e85630ac482941db83b6411c1ad903c83b70ac482841d583aa0b847ee41d5827e3fa20e9c1d305c23f6a0e9c13f1fcd073e0e781d306ae3c120e9c3631e25073e1b08f20839b07340e783571e05073e1b18f10839b0d8478f41bd837a07341ab8f00839b0d8c78741bd86c23c720dcc1b9037a0d5c77f41bd86c63c320dcc3611e3506060c081b9062a3b2a0dcc3651db1067e0ed819f062a3b220cfc3651dad06460ea8191062a3b1a0c8c3651da906360e9818d062a3b120c6c3651da5062e0c581cf019a374c0de418b82a238020bcc179039a06e40cf8dce82f305446ff416d83220d4c0b6818d02f2062c1b343e587e22f0c1f28a5717811046820818f2085103e51e8bbe80672f145cb847708fa0704019440d85ce058c134440b8002237c45a888c881306ac0aa4407826a17042dd415f9782111c0af432d865a2f1a202c135050908461eb8210844704d41114173860e05ca0b8c2e904090446086811102e2) (ReplayFast.packedGroup 6 0x75421841bd83aa10ba0c8c191037905be0b78e3e89e3033472044318b7610c20e7c5bb200507360e684f1039e3cd232fc1cd1e61189e0e68f2e83a73f040e9460d81b218345db462596f22efa2a8c0d90c4e2eda227c0d90c4a2eda07cc0f9089d034e2ed80d305ae0c342a843b5876a2f0223cc6fd08f10fae06483ea87d323541f445318a622f1a2d7c5af178d0b0e1618bc488df25d4227445592c211ba19cd01b203a0ce422a43e787ce2ef22b0c0d10ac1119e4b0846686af0d941ab42238b8a179c111465d941a182c4fe444188822ed232dc39d0cb3148c5e2465796d20e8a32acb490739194e5b6839c8ca30fb41f781168c9f1e4c1cb447d88fa20a2325c3ef0c95193612285ae8c970f941f683d7022e2f045e381331686192612283aa8c8f2f1c5a4879503fd19162b689048c872d0c5e3464188a60eaa31fc26102c5124e429879d09250b061608bbe8c7b238c50489fe8c6f2f1c4ae8b690a6118d65b481fe875f3efc0e940d7977e25745b683ae81ab035406b81168c632284252462f883610ba316c311178513d60da84f50592082c70e43b987722efc1ba8bbc8b7b3eac09fc5bd1f7604fa1b4ca0906d114b63b1852c87733e8c1dc8fa4825b008400f8da71b4a04ec0968bb50b422eda26cc4d903a5187e7a5893b1e99186e7a58c3f1e9918664b98bbe85f3237417c460f946a163449444cf9456133a304cbb7146a0e422fcc5e11002170e3f18c7d0fc106a630885c30f1617e20d2c1a50352045a076c0ed1769181e131802f04d1181673883790c0739e47474353976a35ec1a94601946a2eda103c18518e208620f6c045040e07b22ffca0118e227da14ac02909fd0a4e14982948bfb152428282348bf7179c3d082088bf325c42f3839286e73a14743837310062f4a2fbcbb50196040c22245f58c4617ca297c4850a5d066674a81991ce239e22c7ca0912c6163c175811a85a70b6c5fe82d28be725bc51783888be3089c14b428b85162eda2bfc0d7007515964b1857e80f3162c37e856500f117be0bc8509025d115622a8bd0848f14143f18247059517b67d790231f7e404c0e985eb8b7640022f1c093063d115e22b8ab91785176e31586290235041608282788897024c04a844a8bab28ac1d64097867e04aa04ac095012d174e2af800302550ffe45b83fe86ab061451588e106a91746515822c8b9f055c2e6c2f304c5047610a811c8b932be40c3432b94560caa2abcbc10236114c2ab43a1942a28241d0450d823607f445b88db07fd0c9e0b387e4824b0494193421f8c2e188c2868bb4821f241c04c810f025d086e7188e330436087c095432f8ce60cba0f2c1e300720792293cbb7032631a41c044f791ae284c4fd44f384c600f413344c9824a049c5e844118352078a12bcbc716d6095a1e1c3c311ae0c3a1a9c107033615646c741c7882238745da85271af60d4c1648567038d07760ee84f6885b0774264441b89e610b209fc4f3027d0d962088364831b13c40c641bd89e206f20e6c4f10399062e278841a82df10440c5416d882205ba0a8c16d08220542066c411019917060b6841106a50c560b68411062a3a7a27ac41102da071a0dac41102da06d20cdc41102da066a083c41102da041a1f8c00b07e10b860ee82e084fb077413e41db83ba076a218c4f5086110be27a842e83a713cc0e941d589e63f140ea45bd89ea3fc22ddc4f51fe50a264518289177916e65da8123008a03ba0bdc17b02a516de18381708b6b2f040958323067e0f42016c1e3005a07a218dcbbd023616c4449831a837f06fc0e081168b670bb40d581e281db03b45f280ea87d322d428143e787d232441f345b192d225ac08d45af96d614c65a1853083772f1425081bb056516b62c68af9124916ae74282a31d0d16a65e3879d16da0e9a2d3c5e10595100617484008b4b06940aa45a396d61b743f245a19b4e19ec6d243b594a211ac1da459f836e0c1416d459da036157c80e459b860e032c16c4599941a18544fc4597879231241e2459585da06ac16e45939456280a2c7c8dd0aff28244fc42c789de0b1a2bdc7df190e1f722bcc8d511b2046a1c1cab908b22f0a005c4110706002c70e820a8017062c00544f5978a3fac1f28fec882337240b28dca83bb10445e2416d82da149c5da857503b913c627884f5177913ce7e48fc709e628845da45778c3a178c1c94573819606a41f5447f8356125c23f44798c42161c23c456b976a0344176804301cd159e1c38e088ac7010c243816303c515860d4854c8abf2b54569812e8abb0efc1e08bd08ab728542014477976a11dc27f45599b4e04a46d2410b82160fd22abc89506311556050807b0235154e06989f88aa32edc2a7c61d0c42046a1f5c0590a990416087810507d51536021803a8a9728544ff4549872a02141c84547920a241c2ba854103c510162f184048a8b22ec5574543836e0c34146454195c614fe1858bc08a7b15d401d81a884932edc2f48248818f031c3a9410b82160fda29dc2ed03560b5a29ccbc50356121c1e444cd83f61334097404b809604aa29bc75f0da2060a0bec1fb02f914d62438bc08a6707ec097889d120d14c652883aa8937126c483452f89022f42296c75f025d02b61d684d507d602b4097452b977e2db4287c5e907590d06811902504fe402480742c78126))) (q (q (ReplayFast.packedGroup 6 0x334375419f9d52067a33cce3d0dd111363828bbc8553256c22642718a82121c15482708b970f9429183ca8afb2bfc33d4417882e2f1a2bbc9650aed12c635286b8814b020405243298afa12c205acbb50b96178419480b50fc512fe7d78f8d1f350c562f384be831b0c540c646778e36406a1b0ce8f06c113667ce84d887cf3e347cb43958c22185408d432f8bc22702058c0b107cd0bc649c858512610b26164835885232edc5e18b750dba21742f4810b072a2f0c33b832f0cf21b4c178829083cf07a45f281e68ddb3d5c37645d983f6183a1eccda70262369209dcda71b4a176409d409b97820f6460583d0810b026c042875286cf0d9c0c641a5834a0b52393c1cf20250d9e38b836686a735e47048727059200141a946cb8102046a353cf4b1e9a1a9c36541558642055239acf3f0e451cce5db8205860e0812398c6b905323a3a397cea7033d115e80d845720391cb671d86e88e5314642f747279af22ed470482c901b21c9627c83508b8f0a1471945778b8e15da391cf550dd9176609e8228880f176420341919d1e0642390ca0908051c7e02388fe8aef1e2c2bb45b7819616da0c8cf3f1d460644795471b88be407238cc2c91ccd1c5e164835a8e2b3d543768f808e271bc400285ee8d73399c73886051cf21ae2388cea303211c2e1648e671cf1117e22e845f02551c262b689008e0b22845a180b28abf406c2af901c87fb2f0c36a8ac707f91c0e21c843a8e03224c1ff43f981c22f0206ec0dd07f11bfe0ad815287a70f4c5e045a7977e27242d346f59c3a1bd237cca3513fd1bde11b879d05ce0b5237ac5c10de912e64ac84b8889b2264226459f844e167a37ac2c90ace03622e2c0b303f510162e2840482f71db43b9812e82af055c0bd46f3913211ba378ce8505463a1a18dcbc308d60fe415c88af0daa04ba070c16309e9031e07080c6809f287418d403f807e013a171c2e305fa0b6a377c92b18be24ba1b1c363177d1b2e4a0812e8cfb256451589fe8a030b8c280436391762efc51d85e916ea19f2152c3630549189650689590c33182c51789fe89eb0ccc5a183dc86a71b2c1a940d98d96036427a41c781b21b2c0e341dd8c4a0772216c625085910ee30c843a884b186421242ab8c320aaa0a8c0d902a1170606c85c0862b03643658314836b03640da410781b2041a164c6cb05910fc636583f080171b2c0058e591cdd09963128264854b189415246ed8c323daa375c6cb1ca91ba63658e508dcf18647b746e583f613f2371ca3b0b122492370c8bb07f1013e027803a8db72f0c36980f50521131e3f684c68abf115c09c855e8d733a4472e835a8a27144c5a18093177916ee35c85ba86c30d840c8464f978e2d1432746a982b61aa2366c6db0d9909ae024826a8d7f228435f46db978e258c32a46cf82c61aa2366cbc712c60cd41ce83331962098c0b18bc08c37186c79b4625a0d2189483546199ec218647b142a385460a7c09546cb9c8e08dc72443d387b2303c1e946c98bd6404a23dc8df11c2046a1f9c1af08f50f161b3818c80f31854470807886a7036410d812d09e90b2e5df82cb19520fca0cdc5410789053606c819b06a503666b18d65029a03645db46a59cce39e435246c78b1a28ec49845a18c4e3d0a283cbc1090e141a0cdc19b020e16846c846c597861b7457c810a8d7f2ef450482c488f3237423c46bd978213bc243816301160e141e741938992050c0c942918522326c1fa449f90ba127a208c043082108365e0812b067e083235dcbb502461ac2278c1911d1e3a8a102c2e7040906462788190831b13c40c6419f89e2067a20cc4f10831060627881808d6f2f04277816307aa31141ee46b596da1e341d346b386660e8a358cbb5008a11121e3cbc507ae121c1e346af97862dac36d810a8d5b32b44ff423d946a08f2045c16305ce13fc04582628d572f1c5ca896f074d111e5e08161088e0f3a28ac3751f1d0666749819906f21452193c2d7055e0c9a354c4ef04c5144e1998b4504c5115e22b838302550f961f28bc48a23144c63685108d4f3d2c4a38f4c8d4b0a6474745d38706174a25bc4b710ba2eda351c8e10b1624921fbcbc307ee32bc1fe430f9412235c18746a1945e1a7e2a7811b11ba27fa34ec1670bf51a6e504868c8d331b641124697972a018c030862b06a91a56002812e8ba7115c2e9469381962eda348c16701ed0fbe03180670df21ad436b83ee8beb2e542fa468d94560ab2343c7950f2e046a340c6bb0fda1d7c1ed46138c42199a278ceb105ea3aba066c4f1019a137c71340cd819a38fa26fce311c66309470e44898c2612221f7c45309bd08a63408687025d02fe19f83d4814b029405f811a82f708a41f7817a83d7011c17981ea8d17063c24b83f48d0b059c42a828c8d0717a42a4467f978e294421843eb835e0faa33ecbbf075a328c1f942af855e0b5a33dc85f14662dc4004467585ce13fc16a4673827e19be7d58fad06ea3e3c21e466d85d20c8416a426f939e09ba335c095065109265db8a3b049119a61348bf504d5105e4b184168ccf25bc51789f68ccb3a1414f8e8689db13b40a5466185aa300416d4417968610c2209c41708263a147438e7d186a39c22ddcbc1168a0c6222dc2e908b510c65e38397191a0e8a217c42f0a462f12217cb9505a9106e20d843083ab) (ReplayFast.packedGroup 6 0xa4673286030e21086652f83e8833f3a3c0cf41f18ffa1a5415141dd8c4e1b9a04ec5e103f500965e28bc7004a25745df4025978e009424c8bc316d6063c04e879d0a622f042438b950715063e0c78bc4813b009404e8499178903e67ac8424813b2f0c5e38b6b004a06844b18bc5013a118c236852301820e8c196865b14be29845e082370f420914042847b0b3207c45da85951412154a04ec025178e258c5e284a11786068404e8025034202140f881dd01f102765e084670b5e29440ee87a10f3e091437b8167061a11ec2a88bb7146a162404e40f9978a2f04243802503420b9c042816303e2078c0ba828d0466154401383850a7218f45158bbe810b121c042409d81f224a404e8526810b0b9c04241dd8b5e2f1c11b8b4314a210c42918174838f258c5e3418d8a82061e45088fe826f228448440f9976e18242ee87d9063500960128959177d038653588fe814b1f7405287e4816b032c29d40b19e6e065438140a581561d0a042c16303d1020e28485ab07dd00265168b7310be0022012c083178a2efc0c78bc7038e02c45e0848717862dd40128b9708da038432d83a30f421e7c52f81fd05f216640528bb4804b2f045e381c7031a2f042438bc7038e06ac5e186dd16ea088c07c88e305f2237429c81ef0f3e191c1f083f507560ccc0b183d508ba095c24381ab05ce058c0f1802d1786238c0f7822305f21abc3cf813714121b745ba8b8b171e27d44f6829101aa1d0439d828d064e009429e81670db602d4151812f04c2021433540f9978e088c5048bc30dba03e40c3418d976a0634471853907c20f8c1908740831b2f1c0e382ed1782121c0d585630e7e2f045e18b75094e0f4c51588bb07fa0cba07cc1fd0c2a19f2058c1ab178e063c5e186dd16ea0cb431b83f7172e08dc3d0879f01f21bdc08d855105ce05d43308167176e17a42c38a2f0721020e5e38bbf038e38240b68e1d1c4e020c6bc814d068619e45df8bc5176a283424b8c49048240ac79b81ab20aa39c4704816d019a39ac73e81990016104c74d872f039a2ed41118b6d141a3edc5cb88d70c4a19f40588b4316da28342c7867d05520eac30a8244816336442a8861517820d4c37b84870962038438883ab0cbe07f47a1841d1782121c79b8375032a3d642128f231ff22f047958f3f0e461a94214862f03ba17ac1d78faf1f3a3e0435b8f7681072efc04181c7178d020e5df8083016206345e241c7972a1e745b685a9073a0f945a18bc101c2121c5e2418d978e2db462484631412086447088df048a196c060cb4307f102c65e38083177e2f145b68c4903561cc437b839d16862f0424380e0810706345e2808317822c045df8497189206ac2438bc701c22db451587310a721bdc47183ab0d3614ec0b381ab0dee2db45e084870d6e1d04058800106321b4428885fb01821b2a0c6cb97178d020e5808bbf178e41545e28b6d172e2d0c24b8c4903561cc429d86f702ce18dc1d5900b14b629640c68a090d36228446b8271010601ec2aa8453133e17ec36881f4831b296452d8bc5172e1cc40d586f7168640ac1e488e30b1e1a6c4f4854f176e364474d8e0902da387471388e30e6e0d0c33c8e71019a39ac73e81990e5e15640e384b10e22197c0058413039a3cdc7a1841d1af61cc429d816705da3edc1ba88a1032a12f47ac8e5d083210942d9818d08963cfc7fb85b90e463c8c04186a50872157c214843b0c5e3e0c219842c8b1f2834111867d0c2a114a052c2450f4208dc2c78551014a01f434885948b6729ac0b1871f0b651d0e1fa810b095a04ba1c5cbc70f3a16bc5e08b6b07160e741f280e08e830bb40d585630ce91cfe1c283e107c608cc0aa473d89fe19b239dc2e709fe1982300c0cb0c0104c65db8d9102611086243816309de108239cc453086107162f780030de1065e0e28196823b04741d645ed8aa212da216c42d1f3a17b239bc107029a36446bd86e1941a1b82398c551019612da197c2f1065e0c6238dc693064d1c163b9875289fb238c1e44083927213f404189048b5b22ec51d85ac81d3132407444898b161222058c5e1139202c43f146f98166043c16246eb818e1f920e9cfab03a50cbe0fa832e897b235c5048a2b097a181636887ed0c0912f618c83b1939212f218cc1fb09a2161427e40df8a82121c1d8831901be043a098ce711cba38747048d79029a0d0c5da813082af069c0ab413186a60d6c09846018aa21802370c60b0df1180630089fe871f0b9c1c741d197862da437041b3836607422e3cbc30dba171a1c7c0d5071d18163f38c6d095d169e30287108453369c1148da486a3325c2d3418d86b60f142d5818c82630f140bc85ab031a369c6d283510262001437846e9820e0d0a373cf430d733d6433d46739f1a10f22e9c54f096d050e6d381431b4909265db858d10ba09221bfc43f0ce503a607780e9088a02541bf430f94560c3a2e3cbc316ea22ec1fb4419976a15647048d7b01b239740b68e27029a0d0c33c8e6706b21cc43888f231e550876718821d1c65063670483c5031a14241f7c5c71c6105ee80d85d3203903ee718817b1c65022e00a800d011503e607d897501f10996035879f07dd073620c81cc830306040e6418b8302062a0e2c265038906ce13281b2884b1b9c21246a58dce3e1a33dc6e71f0905be0b786ea819b)) (q (ReplayFast.packedGroup 6 0x1760fe805c858b324c48042c189422f0a0afc3c108bd023e0af80c10042023a059c0b3058a278409740ab8fca02ac3ee428f978a06ac1bb409f81c623f4147809e856f15a420c42878b2201642e8426f8bc227244e0425b978a0e3415941b1976e163451d885d0bd206c20a5c2ef0295087e1688003099508460b3885305ad07d62a0818f079505ce5df81f5115a256416040dd977e2f1c5b681731786037440f844f104e188c30b896f0d56180c5db83b107ca0ccc2eb809b0042023c50a824081b7036c5e3420988a6193a0f6c4bb03f5071e2a0830282e72f1c5df881f0942297c53085da8257099408d40dd8c2e113c5da82ed043e1ac206dc453168a0e5a017c1ab01ba2f0c0b98487005e12f2060c15f013500be06e8bc302e60f5c243881f104e06ac15b82cd178e185c5da80db0412071c5df83b116da0ccc5a486cd081a0bfc017825b018207b40954209978e2ef4104896f177d082606e8bc302e60f5c06d848702be0adc22786170c462edc35d882706a6238c5df83b10666026c0108a2b0cad036e30b8bb50c5618a45e382cd056e05cc40f882701b6114c5de82c70412193a0b9c173177e25bc5e34209978e25bc5df41c39202324c48241739782209c2d48bbe82cb121c25e41199272080206ec81f0c522f1c31581fd09422efa06dcbc712c60fe2060c1c7178e148c19a865b07ca0ccc65880c100b6141a062c93909f502e619f80db073d02de2bc850280ff08dc1d3405d96d2191c64483a680132be44b78a2b178a152405b869701ba238445d806100c601fc004807f12de2f1406e8bb5016e1a5c5cb81ab01960174065854280bb162c2468167051900263098355140201f45088a07141224c44928bbd035605cc00486dd176a03145da88bb01960c3402e81190242048c515896f0e8e24dc45d8b690e5621345e980b903f6051409e8ac107b62abc143816507ca29442da84ef178105ce51588bb126224dc4b78a0114122ef45088bb501962da4246857d0dba059c4268757017207ec09e80e3155e0a1c17685950d76195c1f28a51046e0084198809a818b032c5b482e9042608dc3f282090bc2051205cc5e104de270203fc96f14562f1405b869701ba2ed447088bb16d2020403f81c3030a1a344988b9711de23d405c88bb124a084205ccbc1018a032c2f089c1017205cc17482d6818b294406281fa84231b7410884a88a932f144b780dd176a1a5c1a880b681bb284c30a868c816f238445d8a2b16d225bc032806100c62edc309854f0d3e16245cb80b715f22edc2c488bb0dc624c447788f503f62f1445d8b690702031425483d701ba08421dbc6731f5903165e08ab7155e03141db438187ca29442548bc0816f2edc2a485df016e0e0232ec513074516de11b87930b7d0d462258c210b6d035e5df85e113922db44ae835101ad195e4fb85ff1402154450a808e81372f0409583230135195601283ca83772f141af81ba8baf2f04243815e811f2ed40f9808f025516fe17982c6872716fc2eb83928a8f01d4039855904522eda0b7c16f1c6203340b68e09184638ca185cbc106162baa05fc0bf17810e3e113838e89a7126c2a3422b890e08aa08ac11509a50ffe52983fe86a712641a944898e0e122218ac95f0629194e4ad870087531afc5de4397978e0ea4655839683e320040f8421992d208621f5c35f07d5132e2658fa28c8f195c5e34019803a006410d46458046007c10d44b592fa12d21bbcaf906ee2f0a025c3cf009607a21ddcbc50566306c1dd4257978e091412b463f94a2195a287cbbf16ea143a31bc52d030513b665883a6864b2f042778bc1067a0c9222fc48b09d9026e19f809a817f117c05f812a88430f5c0958323067e1082265cfa50772132a025c02d009518c63cf8167060e082436b444182421102312c4ff02e9182619e83d08b5316a45e34603978e1aac4b78cb107610e461c881290ce104365e086c3168a04322fdcbc7172a25bc2d4c3b1196216a22eecb45075506265ca818889c72efc5158b69117625bc271453f95ca14fa2ecc5410791103e46b85d88233047c08c8bbf042a103c5b6896f075917364e889d917a5171e032806100c61a821ffc89507fd16ce57c86c68b372f1c3c68b6b03fd0b065df8a2b0581163e7d6813e86570cac5df450d92c61972205c1fd0236085c205418992c60622047c08f01d910b64b7850c87eb0e341fa43259782058c192417f885a25240bf41999cca39fc0cc44e597862be42e3432f89ca0cba115c54104550b0e1618bc28ac72f141f682c28aa724e432245499476177c4e0452787ca0eaa1fec08707f914465db8d910ab2170227bcbc107ae0c8c28344d38fee051225ecbc507ae12641e544b19e4602c223acbbd12ca11d217ac83109de024417a863e89432f1c5b486aa88db08cc200446385e6158a22ec6ad09ed112e17482270b3510ee5df850509a510b626e894b02fd1066570818687f32f1c5a183f887fb058c2e643f988a60e5a187ca0905f2100a14fc959061d03260b0829f04c100ee064803a87ef0aac21342358a9208d21fac3eb022d0fa66d386891b490f5650e8630878f2f1c5a1873887632f1c3ce865287172f1c3c9865486a7068c1e3416991ba05a2020c04104c10cbe1508260863725641d842a985f2043a150c2a1053a04aa151d02b03b5) (ReplayFast.packedGroup 6 0x235c5e289f7005d10d645d850e82a3082c0a842839476147c14143419ffa073c34c834105c210d2356c2a503651aae21b85eb04fe4022352cffd0d311a8e79b819508450fe679183f88d4318bc1d7869f88661b241709023086b06cc0edc1db0549073e0e784348bd717ac21a46998bd64052215cf9d1f6110567cd842a86b30d6420a400b801610521f8c3f10829104e00584128d130fc420942e1a0aa0b8213ed05504f90a9682a82a48af32e545e3409181222f0217fc82f05fd068e2bc8bc682cb068c0b241af835e2f1225ac6110969097e12f8bc28783145c1e045978b2e2f1206cc35701b10d4e1a98bc2888311045df409f8f2e027a0b9c07102e50d5e0a68356811f1aec047415182a21cb233cc46b0cf204ba274c2ab0851134679186888587031426841ed978e2db4161414196ea05040f643f99e560fe47c0436b94260daa1d6c5e70759067e7388379033d12162a083ca87831214274814b8782052a34bc28907a107767918f37032a077234ac6c1095a0e92348cd7b0a211a2679583f886cf39c41b346818fe61f9209dc13b036919f674387fd1d0919ee036806f0d4d01ae035811a8c572dd42f3862a821f27b44f2810e842f2e5410b89f88cf3227454742c9859204fa327c4391f010d56713864e82832dd40a042df86aa0b7a339c4b11f0519ae7bc86b88c4f1c8c2f143b78c2e2e541db45db9e56176a301c7190591176e2ed86028c373cac1d785db0c3511be570862687e7285450043d391aa11ba1dbc96f076d045e08b83f308c50c8e5e0832307a5195e70e86230b8219aa1e1c6571ff904fe14c84f0809b013409f42c194560f0a106c3e507ae0b020d3c447041902e65e28013001e069c05c420984122f1a0c3cbb501de118402381868b6b16d472e81988ba33cac2e845b394f229f448345938c1617ca0d7c487035e165a287cbbf1476143a1dbca130b2506e679681b884bf2dac12f404d8b660eda020c04d0081142e065850a85b30b7461082d888df22542374671829a123c70446239c3a188a30dcfaf1f36180e35c86030c363cfa16bc2e705ad19be0d582e705bd0e3e0d5838e8c33284c30c466b8e32159c1ab43d397820f5c1e9414d829a1cb433c84df0289086e1e2821b0e2d15e65b585788cbf0b2427885cf053218a232bc13f043e3eaa0d0c5bb06ca363c6bc82f30341193e396820a8c8f29445e3463f91422824483462b977e25c420f45839456160a314ce710e2d189e2b88a131201067e73c819e809f013c5de4107820e1cb433c84df0dd1188e2dd8e270cf2123c309ce090dd118261ab87191c120e1a0c0c3f1030105462dd81508c073d6c33d45e39eb61a92212cf5b0849177e7ac86a4883b197c20e45db8cbe3d122eac627083917463138f448b9f3a44388416f82de39a22e6c16f1cd5002e0b7800a819b033473444a7819a39aa1acc0cd0015036606c835886b703641ad435781b2399a0a6c14d06ad0d960a68364820f041c1ab405d80ba2f1a05cc4a7178902de05c8bbc816702cc5de406b80d602da1a9ca6106a5162e2c58bbe8923182c24844bd8c7e2f1a220c96d0979027e30e809e867f0cfc5df42f788822ed20b9c07702e5057e17b815e8b9317245e1440592d6101203fc3e500fd122646c8488862b1e2c18a40ad917602b217fc6fb0a5a0bfa1ffc8db12da0ffa2c9c8d70b2509de13b8bbe8adb29442cd418188260602205c2ed0ad9060620581808b77041c1b245b59ce20de42464461976a118407543538db21722056c35301590e8604985ce84e307ac13881e680b7240c48082890741012e02d804a8b6710fc33745958c122f0202dc05b07b9001e41d80068b1717a451783ac876f3de421f83b68b13032c2a1435386a624922c1c8d7063115f67188e330032157c3b944b389661be22bdcb95172e167c5e244398e461bb430d843882d7217436b816a88e32efc0a7cbb7145e053a202c7a1080908060fd820115f2161423842ad946a0ab2253c385094d15d60fe8bc6869315d41a4429781260a5a2bcc245074d0e2e0d98523032d0b0e5e3895d07150116091804501e107be0d183e503de121c5e08a51058506860d0821289232174248456d83560aba248c58d146a1242247ce1d070e0c22205c1990e5d069617381a487272f0c34c840a85cb123c24a8bd084d3284c172409f92fa0e4a01ec15d007a09a2046c06d0ada027c47e808d0ea5154e37a835a8a9316ec5e0447d91762be435142ef85de3e8a20fcbbf1176175202ac05500a20e8220ec41d083e186c7a143439426185c5ca82eb05ca11f2167c8bb0b6505160a68342822b24dc49a8115059e05120bcca1311ae05e4284836b83f61c2429942c5858a0daa281c553127215b416243099c4e1cb2133c09304ce1aca04ac0950bc50bf617e830917a113ee6c8823d1af512f651588b3075912ee506867c894321742f4857a891b39f4749445f95962b3c5e9440d8da21a021fccf37032a1cd20a7cbb710ba053a1edc55112b21a6a1d8c355177d0dde7188e330ede1dd45e941e988d62aba08cc583023100f601e804903d10d562278355176a0ddc1cbca130d190dde4b78bc686ab113c06584b686a70234497433f8bd228bc08442a794560a9a17fc6c30e390bbe2e68fa485af058c01640918d9e13bc0b18091005a0302163c1f10fc9)))) (q (q (q (ReplayFast.packedGroup 6 0x18430a8370804f2efc5da80271426148c1204027978a009c5e083d7005a12a2013cbc7004e2ed404e8bbe804f02345e186dd16d62f0401984ef178a00b4013808b03560b9c1c086f7010a084403583e3071a0ad40d780a4813b2f0c3158079013902365da823d176a2efc4b7808d0c1a0e5a05fc6fb035a0a32046cbc5176e0c1c113866e80d72f042544033978e2f040168033178a0f5c254403380662f0c0358bbd177e25745da80790d3618440fe406b977a2efc4ae8033176a1a6c308895d17860d4c03c88bb00d500ce5df803304922ed2019cbc51782121c5de802d176a00cc1eb808d03560b9c23f866106be0d7427f408d92c60f5c2438b950c2e0da423f403397861b745b58bc1005a02e45e28487177a2ed4254838103560b9c05f83e101aa1bdc1088335172a283421781ff17161cec1198b3706be00cc15a868b004a042c05284ad05120fec046811306162b5c1588aec817f02e425483e1071d02c63cf816a810739743388e651c3a38240a28082805b2f1c0168bb503122f140168bb512c6078c0d582e703b640ac0168bb512c63edc29181bd1af20d9472e80cd0ce23a6c0c081990e5e1a8c0d28f770556198411b82270b5e2f0c80588d707aa1b8479181dd017e04c405884d11f0210fc2158bbf06ea10a40bc41e3976e235c37041db976a2efc46b8206837b2f140de8bc315f200b45da86dd177e2f0c0048223044906f66bc83651cba03343388e9b0302066439786a3034a3ddc1558f8d005a2efc1ba842714560b9c0d58bc104fe258c7fc8bb503ba235c26d902b037a3edc2ff83db075e148c157869903b601e44b18a2b044610f446b86dd03fa115410084c5023609141de41a5834a2f120edcd7906ca3974066867103321cbc79b8f230b42399470e8e09028a020c26883c303021a8c0ca80f9005a0d8c0ed81310ce5076e7fc8bc1177e3e341ba842709b63e5c31783af0b7a0d020d2cbb5034a08f45db41a5977e06945e18b6915f200b44ae8bb514560cac23e898d0726184434d41a5977e00b45da8a1d048600b45df8d791d362ed44ae8fb70d3608f43088615205636447c68bbf06ea06541b28e5d019a19c40c081990e5e1a8c79b8f230b4203e4213895d1cca38745b680d702e603ec0d28bbf16da257410c832b03fa09144c783aa834b402c0d28b4307a6114c32441a5832a2f047fc81a704fe1a8432f81a509b5069e5e083d709de170409683d9090e069a0d2c4d10bbd00b65e3802d176a0edc5df402d805a2f1a0bcc3af03aa16f439386b5086e09fc1708ff7071605e40ed412b94560f4c50988d7057e04aa0bcd02306220ee204bc083012e0b242b380d8805b2f145da802d047a2eda016c02d044e235c5da830702ea148c1038bbe825701e4095402d805a2efa05fce5d1af219c47328e711cf238745da808309e205140bc8ae11c1100b65b6896f145600b41e981ab05ce39c446b8bb51426140c7bc8d7906ca3974066867103323a6c39781dd03021a8c1558e651c3a3edc11e85ff072e0afc6c8902b0a462e2c5c785510c2a1bdc108811b09d6099436b859d1c120c9c0a28115010609e426888ad11763e042f7900b017d01b603a806d177e2db411f85e109d6325c12340bf9af22ed40f181a5017d038653780e0842f09fc31641e38e2e02fe7bc83c5096210fc2158f8d082a086c35a402d978e00b405f87a70f4a11ec5da8c8f040e2efa0d2c72506b502fe5e28bb5017e148c46b8207177d060e5e188b5030502fe05f802d046e03ce17380f283072f0c0fe8bc315f2097a016cbc7176a00b430688d7142611745158bbe812f04fc0414027978213bc2438163064a06ac173808b05ae078c01383850d7a13fc1ee837b0c0e025a05fcbb51426235c306845d14562efa04ecaf90dba0892048cb6d15f222ec36e81fd155d00b65e38bc5176a00b4048809d054e2efa048cbc5177a0c945e0802d176a02441538bbe813b09746108732812313bc113808b03490226248840e807b1614515822c805b2f145de8bb5013a2e541738bc102c6121c06e81ab091213bc249802d01120b3401e8607017e13dc46b8a130576085a044cbc102c60b9c24381ab01ba124c016808510a60a3c0488bc30dba2dac2d180ab0112203c0d780a507ca13f41a140898dba214c4148089030607c417a8284835f161438240919782058c0d582e7090e078c19283d701220a5429c409d978a2ef45da86c1177e06ac29183250cea04cc173821117820a3c3638b6d0356148c192867505ce08445e08163090e0f5c35b81af09fa0a2401481e314262e2c5c7834b09a61c3c08a8537013a170a363cbc304721b742f382248d83235c5da8207177d1afe08a8326810739c473c84f10106197a338c3650ce11aee5e3878d0d611ad61d781d5039e1c9c170902303b60e2a359cbc712de1ad2358cbc712de2db432d44fb820e13ec0a646af828a13ec374469f86ca13ec2dd4699a0162f0c5e08ff904fe1a7a161ca3b05851a0e152838a8b1f1b4419343ad977e2db41d645218a9e199a28fc9590879143e5178682887b2dd421e42138196084a22cc54f071110f645d8a2b04dd0f0e0ca85de8773402c5e19023204a406c80e8521201e11641e1421b9ef22ef42de858f1f463e941dc843d0766086c25841ed978e2e540f6402f978e2efc515896f172a) (ReplayFast.packedGroup 6 0x2f0c5b5859b0cb6297c530858901a60ab45db406b817a2ef45048bc70f1a2f140178589176e15dc0b888a100d62b840b48bbf16da07a2035c0bd177a05c44508bc5005e16245db8577093228245e38963036e01ac0ad826d0c022f1c5e281b7093202f45de88a1005e16245db857700d6056c18f87cd1692258c1d4847305d2167c504878d0d0a11b420080df0ca209541f2822b082105c65e0806a82b72f1447182f9033607bc2a440df977a22845a48bc50796121406f86f9162e1a520acc00903f902f65df82bb176e2f1c01780bd178a06dc18282e902e215ec2a885f2817b0aec5e3878d04d22f0c5db8bbf12de2db451785e9017a085c164816511c6296452d854f13fe17f40b38bc5036e00bc1698093046209641468055064102f615d8bb7177e2f1c5b6878d02b20aec5e38bb7177e2db42f4878d178a235c220815b0a461ac43598521017a0b320adcbc104d22f0c5e283d7094606ec1ae815a859b1f143f042c9978e1e344b78165042e0f94251427797822b8413284790aad05365e3896f0299088e0dc822284db258c390426985762edc5df85e9178e25bc5b5841e82b72f1c3c68bc5036e00bc174809309de13fc16d866d02ce0f8c0ad86ff04da1b7c34040a3872a09a41b8405d978e25bc515800904ee0e24051805c813b2f1c4b7800901390afe296856f07bd05965e38b6d02c906460c882b08577235c5df8a2b178e25bc065830d178a06dc017878d05d2142c16c8523042e0fcc2ff832508ed056646b84a110ba1d2c36881590c1d0ad62a782ac8563060c3178715028a073a151c2e7035619820e7c6c90bd6073a124c3af0e2a0a8a0e9cbc708ce19320b5c22f1f2e136c31785bd03a61a940b541cf848e0924341416b8556073c804827f02d50a8e7cb85bd03aa0aaa0e7c1cf05450aae3938437048606cc1528131848e094c098851a8547090c12386ac852b1b24123413182623fe2147c16f08250a1612b85cc827f180c09f86290b9d097e26d810b06ea097a141ca2b08f908fe0dc864e844b089428a823e85030ddc4f180fa84fb09fc804851a84bf3de438a425d898e04bc36887e883073e3411f40979cba025a032c06500d2060a12bc6230b760d52129d02505450926811827c848f408c1514243a0560b8207cc0f9082908fe2128414845f0aac20a422d81f2109a112c4250851088e21c85e284331c8c7c14141866629f434b40d58952035204bc141012d08261418bbe8407143c5db41db8c562efa0a0c1410c11075e0c086a2837b38c4719821d066d06a65e38b3516b60e8a0cfc189078905965e3878d0bb9054646f86f2829b2f1c5b6878d03c505060a88670804f009c5df8bc7054e2ed206acbc5090e06ac1e5818f0b05022627c8088804f2ed45e380270cb22efc016ca130481009e0ed822701aa076c5df802d004e2ed45e281ab046e2f1c5b6817916920f6c0a08bc1051e160c30281670519050611b8bc716da05e40d481bc81ab2f1c016802703b608dc5da8a1311ae03545df8241145622ec0048b8f17160afc0fe820304f208ec113812d909a050206ac1db044e2ed45df802d178e25bc1cb86150c1a235c5098a2b057e40ac5e28bc3047a36445db8fb71ef22ef474d81951e6e009c0ed82371e4635e41b28e7106f22db41ac81790316108c15581e91782075c7048165029a04b425385b5033e077406a820883af2f041eb82190c0a10342248bc10356121c10881d7045d086651588d706320a3a0f4c1e9178d08265e385a716da13447c0810b075e075434c81e9968a114c0ff41a9846e06a20dec1ff0b0606bc1f281f4835f235c1b5403d96da22ec57c8a510dba00f40f441a98c0a094c10841a78a4606f2016c02d1789023630a8328805b009c5df802d011a2f1c5da81a9034e19640de86dd07021722046c02d177e2f1c5da8a13178606f432c8240805b2ed40138bc1177e08240164059978e294431a402d83b608dc0138bc712de2ed45a28a13034a06a435d8b6d178607fc1f281af08a5009e5df8bb5004e0edc5e34027976a2f1c5e2802d03b62f1c11b8027178a085c1198c2b04622ed41c68059043100b6046802c83c72f1c0f183a680b32f144b78a1316da235c1e984e504820e5c24b8b8b171e18341ca83bb03561b5c328832700b215fc29e8115058908660ed8237178e089c5b6896f176a2edc305885d145e17a42fe408d811a2f1c11e8bb6842f2f1c4b78b6d0cb213b43584209978e2d143c98b95142625bc019820905020e744d984b4840f2b8444a834483c732c41ce41db977e2ed45e3896f178a06ac17381db085e18341cb41db978e2efc5da8a13048106f61eb84a8834f2f1c4b781a6825b35e470e812c834f2f1c019805c825b069c09641af82662f140d584970566171c1ae873b176d06965e38b450ad906266c8855282f317843f785c2825b35e43388bb50cae1c646d38da5025a1a3c1f7416b86222f020a2c10b075d04c610b8ff6822717bc4a4837282170f9c21540d59f1a105205fce0906ae397404b40a5898a1a7405f409d977e18ac12b408d9426235c1208a2b0cb21174306854280d705945e24063886a2efa030c12d01b1009e5da8027047a2f1a013cbc7176a284c0138241177d009e0138bc5036e2edc1868bb50cb22e54656828d0c1a0e5c5df4027978e009c5e2403380c6)) (q (ReplayFast.packedGroup 6 0xde328808c806b00dc01a8260809300e402441b996da2efa0d9cb6d177d06c65098460835f2f040138bc30d6e002c2df833d09fd069e2ff83f301cd06960058231074102160ae81ab09de0214024c04904c1049e09383bf01e1066e4508bc50356009c5e180430e3e194408884fe82f72f140d585390bb22ef4504817a832f235c4b18a090c01057e28b815e832319645ca8588830708c4354417d8cfa14240be405d95c224e402e417f8b8a126a0bdcbc1114212ca095cf23084604aa0a2c04705e605140f5417993ba277c07d417783f60b120b8cbc109de13da0b2cf230bb50186704806082b7059c42982d8829f2f041928116829b059c18385a2828f091c13e8252828b306c0f04137836619640cb41258602049209acf23047d04b6275824a81a70b44069412b8a4a06541fb81dd09b60922080cbbf176e0404459858a817b16842928f8d177e189c12f8183017904165b68a2b12de22b407f83ad08f504062e98bb681ff22b4082409f813e2f0a06ecf770d722ef41128715177e01ac1ba84d881a71674069409fa016027a047c4c901e101862788061011e13c206dca2b097103661ca84ba811f04fc08080d880bb15bc09b400b977e01745de800b0211012e5e0848702c6012c283405d978a2efc5e3805d12de002c06e8a2b07110176047800b00ba2efa04dc5510be62eda047cbc5178e1e340058bbf178e03fc5e185f30aa204ac1eb88d705da25bc2ad85930c3a188406d85d701360d44047409b96da06c4198844308a2026a095cbc700162efc2f9861d0c422f0406d83d30d0d03fe0478351176d023e5df8bc712de002c04780b1145e04ac35980ff0a55023e5df8bc712de2f0c096848700161e3423488d705da2db41988bb701960534515802d07e6023a060c12302420302096cbbf00162f040a6412b945e1162084ca2b11ae28244ac8a008203151c1f7409f97823fe413f806a80172efc5e2800b0cb22f1c5ca840b0196154425b408d82022f12005c12d0cb22f140d5800b177a2d545df819b12b22f1c0f681650f1a2db41f28a5b013e06ec0e381f50b0500be32c823710421022005c08d178a06ac0178e1d06f239c400582ed1c1204b432c8f231f6e2f1c0d28b95195a1e345e1900b1d36062c0848f37032a235c27d86af084617342da872f0b422efc5b6817902ca0f4c515809f0b0607ec1f280d5031e31840fa8ff70796083c074863f035e122c28c80cb0a0202d41898f790e1607742788525056205ec19c83bf05ed044624285d9021b01440124109978e2e5409681a517861e346568bc50356196424b8bbf16da059404f83e514b2296c159835f06ba1cec5b68bb710ba17a4517854f046903a65db814f0162153a04fc6d1095e056c42e8692811319c431180891af636440fa8491035d02360968bbf178e32b40b28bc7172a027c32c8109025a2f1c58b8b1d177e023423c84530bca03a2084c44b176d03a603b807300de217412e40b9837208fc0c18144813f02345e286590da22f1c5ca878d177e2db430284a102ce2edc05a408d811a2f1c5ca8659089604b45e380b9177e32b45db8479013e114c0b240b9978e2e540468bc5025a19645df80e90171040624b825a81d301c40958c2f081602d407440b98cb204b40468bc7172a02e45df8b45195a2b84361812f113a043408083a5162e296c08885690aae04242f2844b176d02e65e38659177e2f14096808d01722f0c1eb80d4821f2db419f40b9968a2e545e28ae10d86196452886790ade069c05c41098212043c165412b95c204bc2b782ff0812032c074c551176e2174101408d978e1e340468bbf16da05e2046cf23005e38741bc8e7100162f1c5ca8e9b031604b4132878d168a2e3c5c58cad178a2b841c38fb70d4e06ec5df8b6d02e207a47fb81a502ca402c52c808d04ca2d143618277145e21742f481350b02187404982030722032c07688d70a9502366c88623050a16d439785d503de3de4095812d15c22edc0b283e5034a2f0c3b1856f178a196424b808d0bce170c07488e3077503a60bf89031202299c50384dd15e6051a046c0cb0ec615bc5e28ae10d86196417c811b098a023419482e90e3a27a441c81ab016a24040bb830306260524245848303be03a2095cf3703ba04ac46b81f90b4235ec5338511203a1c2c0c841ef941212ac4fa831505f107a65b6878d168a32b432c852701a905c6096812f178e2b845df8171195a2db419f4171976e032c46b8171099906ee5de84750752282445082a8834f235c0fd820113ca24020cdcb551412228418d417188b614ca0a2c14500d505a651588d71412147c45d8af905e205f20acc67102b2188a044ce1d0ce2188c1848d7b011236420adc7ed05d20c9a096cbc5025a2e545e3412d825a148c5df81ab05d20d442f682ae826b186409a82f881730bb40d584a901720abc1f08320825b04b45e341599af618646c8412d972a1e345c78b8b0a462f045df8b6d02f204b45e0815901be2f040d341599786069a096c12d17860f5c17681ab01aa1fb436884a10e3504b65df8a2b11ae2db43c681790506076c45d8201012209e4560812d0475037e36e8bbf03b605642e440d389b602f61d7806b978a18bc0e7402f85d22f1c3c680bd177a2d245e281b7005e258c50480d3017a2ef45e3878d169201ac3588bbe81a7) (ReplayFast.packedGroup 6 0xf2c0cb840b021a1d0202cca09070e026c5e281ab002632b45c78b8b043a38cc718822109f2146401382e90cb22f0404a8b43114201640538a5114b2296c0478197004d023e204828d0816235c0cd808f14120ad2047cbb7062602bc0a480b30aba057c04740af914228247198e310ede1dd41bb82fb047605e431f8905133e17642aa863c814f2f045a18027032e01c202ccbc116862f140d58013004e0f9403880cb01a2194402c8bb680e3026c5e28027005e06cc0ff4059804e2f044508b431412026c5e281ab195a2e3c5c582e90cb22f0c02c81b90d89016607d80b5133e02bc0538bbf145e016405e828b046e0742009c027013619640098070818f10bc5e340c583222f1a04dc09b02122efa05ac1790501026e0138bbf01362f1c1c380b512de02ea05acbbd01162f1204dcbbd001602d47198e310ede1dd42df8bc1177e2f1c4b7809b178e02ec17384bd0a26072459d8a510352024c0fb83ff034e23740d140bb81762f1a045c09300160b9c5e0832509de060c0458116816b02d45df40bf88a60d3205acbc7016a285412040b5977a009c049800b070e0b9c06380b5177a2f1c05d8bc5018a009c0af81ab00160b9c14b80bf0126026c0678027178e026c05a8bbd01762f1406281ab00160b9c71881c90cd216a413a82dc819f039c0938593176d031e5e086cf030608cc0a78bc4818b2ef405a8bc7178a082c013815f001602ec2df8ff70afa137c72e816f051e024c80582e71ef238cc71882210a3200647388713036616a424681e31d361e843cf872f1f6e026c17c81cd01e6056428e84c309e2107406281c91e46098c32e85d109ce296405c8143014614841e28d7b0311031617c8bbd004e024c51581a68137032c04d40bf85ce38cc7188221037a0bf428e82df02e902ee11b81b903c502d64b78bc681532cd45e3408392de2f1a03bc237042d00de0d98036808b0ba41094037848a0e7200acbc70023009c32c8b95008a2ef40d5801105da065c15740118cb202ec5e08045177a2d0c6568001036600441f281ff141200bc05482448023196405d8bc1008a2ef45a18cad016a196400b8015195a02ec5e08045177a282422683bb031e01dc5db81b30356004401b856311ae16340cb885d081e183c0178082816b2f0c52888d702f502a647086008107031c24e4077972a06cc32c80bb178201145de8b4305da06ac6568b8f1716032c01781ff07ca176446b8a09114218fc37c805f822a163a022c0450cb202a41dd8b9503560f24241815f05da02ec5e0800100be01dc51a823d03be020c32c80a90776063c02280bb1782017c51a88d7018a29445df84e316d222ec161846b0daa2aba041cbc3092a16345df808301d217dc05a40838016024c17686590be2089c171855d03a2020c0c980e480bf2e5432c8017002a0bb40d58011006e2f0c5df80bd017e08dc0e8808300bd02fe5ca8bc3017a0bb40d58659093e089c0e8808300bd02f60d580cb040a00bc24f40458cb22e5400b801503560044022803701be2f0a054c011002a19445e180de80bf2edc5178bc311ae02a2022c65901762f0402f804514562efa02fc015002219442728bbe808b06ac32c83c90906176446b8fb71d36002c72e8d910b7603345db85890c46066439780cb040a06cc73884c303ae00bc05a831302be024c1768cad171e2e2c000804513d209ec02f85b9072a18ec36b86bf1201017e79181ab016a059c065820501762f047fb8e9b0e26157c278803c808b024c2a589ff008a28245098461062e13240ec84e704c20a8402f833b073d00f60ca81b31e6e2efc27580bd007a402a03bc01711ae009c51a80770cb20eec0c78a3511ae031401382ed03560abc0178685036604b205dc3e10a7101de030855103c101d632c81ab0cea1cc45df4073978e2e5432c82310b4a1cc45df4071801a005439e406f9ce21c4c1484061819e279c0658bb701a201843288063178501865df8195012619645e3832100de3fdc067814f172a3a6c5c789e503563edc0658bb7142635ec5048f79193e281c5088071177e06545e38b951d362e3c4f289e70cb23edc0658bb7142635ec5048f79193e281c508809306662c2c02a82b3031e1354030900b0b5901c603888f503ea1bbc26788bb20160182038cf8d177e06540658d8f1c12041c0058e5d06ca03340cc83b11d36075c79b83210002033c0a78bc7171e19643978fb7176e3fdc05d900b1e4607742d080f900c201dc038807501a501be1f08a09177a13bc02a853880c3002c72e8365019a363c704810703321cbc79b8f230b42075c7c681dd01f22edc030901b203a0e0c79b800b1cba363c2dd80cd1c12041c0cc872f03022edc5df8f8d00e601bc114821f017d01ce7c68bbf1e6e3c8c0058e5d1b1e16ec0668e09020e0664397818101c601cc2a382d1017d038e6c785bb019a041c0cc872f030217545db812f0b3a117c07180bd07d238cc0da813e80c301ac05e83af00c2136c1058fa31f4a04fc1d9813a81772efc5e3811909c6002402c83b50176082205fc1b5017e04aa0f0c9ff195a2f1a0e8c551104e0b52096cbbf12de17a4096408382ce215c16940619c3a382437486231cba020c14c80608187030c15e41c7831e0aca05cc223017102a657c8bb70b1a294416780a903a106ee5e38b430b62190201cc03904d5))) (q (q (ReplayFast.packedGroup 6 0x2ef4041811909fe065c471838d02b23edc0eb85b51456037c1fb872f03ba136c1d7832508ae10847fb8192832f2f1427f8014832701ac80580ad15f205220c8c02701060ba416e828d0cb202ea074c02701961474189828c819f08dc0634091977e00240ed80908107020c5df40c181062efa009c1ab002501ce0398bc10bf62efa039c073053e2efa039c027019e2edc5de84ef178a03a45df820d004e2efc0418bc5177a024c2bc85a901be01cc06082a7178d0306160844f0181033e0678bbe82af189c0ab414d829a2f1a0a8c151178d04165df8105178d037e06f8bc2813b02745df403380662f1a048c091178d063e3188bc68313138c5e340a7814e04641a74185863e2f1a0c1c239178d010e021802680a3014432a40f98baa174407c4175977a3ddc2ed817482af08940ab41318d222ed201dc047007504ae3938437026204aa0c0c3f7045e132c2ed866509e1006672e84c302a604fc7428e87003214640f8417b86ba0052081cf371e4606542928102815b2efc57c80ac82eb05d45df41799ce238742da848d0e520c220a3cff917821a943558147025505d61ba84be81f32efc7c680f882db08bc28a84e881172ef40458bc482bf0ebc20d81428207189c08140f9845a03e41ba866a82873fe45e08bc3201609fc0a141579ef23e34117407391ae01ca0aace5d0de20a4c1b3415386c2003c38b414f9782121c0d7405b83f6016a0a4c6d3156e191c2a2414388660a54095413b8d720ac2088cae1022104ae09582428147028c5e340bf823202fc5e340858016021207fc0ff177d018603081d28273073c5e2413784da2f1a087cbbf021e2f1a045c08b004d04961748124825b002c0c1410384be2efa076cd910206363a066c00b1cba03340b781a11c3903065e08487018203b204bce1d0b82025a095c2a5026d002e0058026806f00dc5e3411983722f1a06fc0df178d00b60168bc6814b02945e3406d80da2f1a032c065178d045e27d8bc6816302c45e3410d8d5e2f1a083c69f178d03ee2908bc681e70f4c5e340e98b6e2f1a027c04f178d039e1a98bc681cb10145e34095812a2f1a071c50d178d035e06b8bc6801300245e340db885a2f1a069c6f7178d034627a8bc6819f17d45e340bd84ca2f1a05ac667178d02ce2b28bc6815f168c5e340a785d62f1a04dc251178d023e1208bc6811b09145e3408994b22f1a03aca5f178d01ce0c28bc680e31e7c5e3406f8f422f1a030c963178d01665288bc680af296c5e3404b971e2f1a01ecb8b178d00c637286d10dd5005e02385710889004e01382f30095004606d8bbe801f026c0078b95178d003e5e380270a32026c32c8bc50356004c00883e5002e003c01e800f00220f941c38bc5004e01645de808b05d208c4018851300e500f60aa832107ea00f4007809b178a004400b83e500b22ef41c38027011606ac0098b8f17160c841fa8071176e2cd45138376807b08dc113828d00e22edc0b38b0b0259003e04d8bc50022005c1f28059177a0e1c013808b171638cc718876f0eea003c01e832105f62cd4038403d80b23de474d80270016397426f816f070e382427d81990e5e07747918f370b423edc147818b032a108c46b801107ca026c5de8bc5011615f40d58013171e2e2c7198e310ede146432c8019001e045c0aa83211fee089c0388e71166a1c4c261823b09e209e42928074802f026c02b80148023026c02c8bbd04160e1c5e28027011615f47bc81ab00262e3c5c58f2309be002c72e828f1d36062c704816d1c6638c43b7877509f214640b786590032004479b819511ae108c037808900de3c8c26f8027001639741478e9b031600440ca8f370846235c04d8059177a0e1c5e2808b0afa024c0d58cad171e2e2c7048e331c621dbc3ba851902de196400c8017002a01847db84fb051a102c01780710332059c7388333166a1cbc38984c300aa0bec11d84f10b663fdc01e4089801e055408b8321044e3fdc0388e71166a0224389848d09860bec11d872f09e209e42d081dd0a4a3edc03acbc50562402c45d8bbe80df3c8c26f8027001639741478e9b031600440ca8f370846026c02c8bbd070e2f140458f79195a382428c816f0cb200645288bc3201601d400b8fb709f6066439785a103ba02342928061081601ba046c387178a009c045857d09f2026c32c864500320ac45df8ff701aa04e4210407584160e1c04d8bc5004e01645de808b14a2402c79184df001639741478e9b031600440ca8f37084615f47bc81ab002638240b684f90a3205bc32c8019001e055408b82271fee39c40448713091a130c39784f10b4207742928fb70561018646b8387004e026c0308600801f2f14013809b001e01d2008c38701362f140138059177a022c0d580130a320ba40058659003238c418181cb0022294458e8b171786023400780170462054c0ab86250cd21b7c0b382c6802338c404d8bc50356196418181cb004e01645de80130016146417480190022023400780170462054c0ab86250e7619a436f8167176e06cc0f887df0bd22efa008c02700b22ef4049809b178a06ac009851905d2002c32c8019178601cc1998b0f16160694130838d00221b740f88321064d01ce04d8bc50356004c013807100e60c841c6801480b301641c3809b178a06ac00980270cb2118c24383850792) (ReplayFast.packedGroup 6 0x9c06582e902b6059c0398bbf00ee14ea00ac0270cb201cc3a081ab090e00541f08050803b282404181190c4619c46c88d7b10ba0394071860b061e198c06180a68033001c00e8bbe801b001c006801d177d0036013800d0382001c0658073003203f414686590079006600380190cb200f200cc02700e63a6c0058e5d1c3a05bc00681f3000a04840ca81290246070400380cb051a03b42dd862302f21cbc00c8027000e00340f98121032a002c72e8e1d051e3c8c0398e9b031600140b781c101960a3407685bb02f21cbc2ea8e710c46130c09180830232161438984f10ba200c41af8f370a4a0094487890b177e09bc03240198a9a009c0058e5d1c3a0a3c79180731d36062c2ea81c105d2032c16a82370422235c504835f1e6e168400c8a0900762efa00cc0d70032126c15f8893025e1b4429b80a5177d00660398e9b1c3a3c8c0058e711c12009408680190a4900f60848bbe807724e408c808f009600f408a87e50b861b442704025804e3edc0e0807305d2032c16a82370422235c50481330106046401d86430056115c03088a1012a18fc1d5900b0936150453585cb004a3fdc5df80dd008a0e642b5403b804e235c0e081331782118c243849b05120c8c0218bbe8063009c0e080cb0a9900360068bbe8057190c04183c700d200da006c027001a0d7c2b9400d801a01bc018400d804e001c0418119005600fc0e0800d019628ac06f80630062019c01d81670876011c515810911ae196413d403b80e60a3432c81088063009c03981190056110400381c10266032c08d818f051a1964084402b804e001c06b803f038204cc06582150bce17a4018802b00ca047c45688b302ce023408d808b0dae2f0423184c50c6d00c601381c1019600fc00380d7001a0ba408c80df00c6042432c80c7007a012c10881c7046e176450488d700be00c42c8803b04e5022e04181190c8606ec02b83aa80bf009c515807305d2046446b831900be09e2032c027145601cc0e082e90232238c13c810903f61964063803d00961b4411b86be80c7020c08c864b07ae05445e04047804e01cc74d8a2b1f6e04cc0218f370016397470e816f0382032c2ac808305d20464471863d00523c8c0ca810902b2031c01e804b0b6a075c11b872f0b86026c2d08115201609e4459811b072a153c0508d7b088a36440c2809717823fe4292827f01b9010e03280e709ae060a01fc007003b009c0628108800f009c06582e9177a024c00e81f303622efc0038659011d001e0138007177e00740f98bc51ef22ef40658047038200fc37884cb1f1a2efc46b802700e63a6c791800b1cba162470e828f031605bc738848d0e5e17541fb82e90196070416a82371f6e020c0ac84c309e2176c26d83af03aa010c2b08445050e023c0228142808f01cc5e28063004e001c065804680c713fc1514017802e009a026c8d702ed011e5e28bbd010604640d5832501a600540f14007800e023c5df4007804e2ef4174800b0126011c5e0812d01163fe44718f8d177e00740f98f23178a3de406580831cba0464738865900e6031401e804b1d363874147816f03163edc0ac84c30b6a1cbc2ea804d071a3cdc0ee8a2b0d1a168411780ff013a18bc0e2824d09e20fe40818f97075e057c0a381890122018c056816b043614b407a82ef026221343198006809b009c0058bbd178213bc11983fc808f2efc0478027003a07cc5df80731d363c8c0058e5d178a031470e828f031605bc025803d0146238c7c68bbd01263de4065855901060ba47388fb702b2130c2da872f0baa05942e8822f015235ec0778047058a01345df8a2b01060464486836f06da162c08e404d82060ebc0ea804d005d02a65df8bc511c6009c32c80cb0356034c022c0f30089028e01388e3177e2f14041800b1cba003c73880a300e6031474d8e1d02b2130c09f84f1038a043c44e8d910262129430940a3804e2f14065808305d216a405d82d9061a238c70e80830232078c03885a91d36002c72e800f02b2100c09f8d910dd204c470482070145027601380470c761112026c027008e065479b8f230016397408c8e71058a24e449b8115126a044c2e184f107f20134041811900b202bc1d5884d01522f4a026d00b02562efc02685e9033e1c0a022c027009600f403980cb01060ba408c868d0c760e540e186d703561afa016c02702f60fd2010cf2302323cdc292813b20161b7457c8bbf015605242c1401d978a06ac013801d177e132c0b880731d363e340108f2300162ef40498f790196020c72e81191ce200b40138bc5003a2efc0b88021177a024c041811909de023c50a80b706562f0c210402d97823fdc22b80bb03c60644066804500e201bc34482f90316056426185b50e5e17540c0802700e63a6c0658083017603345df811903c601c403782f902b216d43978fb71f1a1564174800b005a023c0798d7b03620274076900b012e186c035417182e219645e28073054505c60398bc5004200745de8171004e19645e281970b123a6c0138021003a115c791800b1cba3874147818b02de2efc2658f8d032a00145e28f79177a020c08c8fb707d63cdc46b81071456037c211817908420fdc3978ff703ba136c1d7819282e305c406f4197804e002c72e8bc50cb2162470e816f1d3608cc118801d177e132c7c680211ef2)) (q (ReplayFast.packedGroup 6 0xccc5e2801f00361564041800f023208dc1ce83ab018a38740b7848d0e5e17540048f37032a235c2d08fb7020e0c2426184f10a4a055c313800509de2f047fb845700b2022402b900b000e04ec5df810b1ef21a6c06c82190a9e35ec0cf84b0800b009c001801b003e00040418333023208dc1d58f231ce2002c72e866507e201cc74d818b178a0e740628e1d02de123439785d50012065479b85a11f6e003c0838309098613c429280110c4e055c46b865b027a2ef47bb8a0907f2042c1d7841b000a0dfc25883c50e2e0434704817f0512228429a832280232f0c804805917823fe433b84ef01b900367fb8007a016001a004cbc50232020c0008333046e0e7411982310059001e0af83af08ae01aa000c0df004e000c0038001178a032c00683e507ae19440048bc0801b00045e280030022009c00f800b05d2004c504809500920032008c0010232000c09e80111412235c02e89390982111a006c02702ba06ac138400983820032003c02700160ba411980148003009c0058003178a00045e082e9177a024c2798233010602ec118802d004e01cc74d800b000619947388e5d178a00045e080071c3a05bc246872f07e207343518f3705d22ef404984f3010602ec32c8ff70082406c11b8f7901963c8c0ca85a1177e0024515802700022f0405e88d70016000c00b854105d22ef404984f3010602ec32c8237027a032c08c810500322f140d54019842213ac09781fb0ade161415f8901025206c2004ce090a763edc08b810d02ce002200bc0270006002c1748bbd012601240108001178213cc04180bb0cb2006400b829d04c20572010c0270536049200cc14b004d005e5e281ab004e005c00182e900162ef404984f3010600045e080bb178a08cc118861f005a009c0398bc500022f0400380cb00060ba40058bbd012613cc04180bb0cb208447388e5d0cca0fc470e816f091a3a6c39781cd1fee010480d82371ef2008c79b86a301be165c0148f231f6e13fc02a85a10146008200bc0df004e0ba40058bbd0126000c5e28001178213cc04180bb0cb23fdc1198237009201040d5802705d2002c5de80930196049c5e282e51ce23974001866507e201cc0038e1d02de123474d872f039a406c7bc80e9051a08440f283cb0b2e187c5e8865111c60d7c1e68f231f6e3cdc351893b020e1684237848f0bee04c4004c4c302a60082000c0270006002c1748bbd0126012401a804109e601cc5e280230036032c041816107820cbc064819d0536009405d8659003200c40008009004e000c174800b177a024c2798083004a02ec32c8bc500e60004065821101d2021405e8041009200d40b0819d0536006c011832f078208dc09e84810a5e13242ae8127036203ac00b804d00f201b2004c34707920f2c27f82e50052049a000c027178a01cc00182e90016024c27980c9004a020c05d86590032021405e8119046e170c0208049006a05840ce8233027a06fc00083470a7e11945df85f90bce0be408d856900120c74029805a8063009c005800305d22ef404984f3010608dc08c8bc30dba01641d58a73057100660138233046e032c00c4025804e002c00182e901260104024803502c2067414d80c90036008c19784f3046608dc0398bc50196009432c8019004e2f141e0809300e6032c17483cf07a216542a08481051206fc07484c90aba03c41a480ea804b009c005800305d2024c0208049006a05840ce829b0036008c1978bc5078213cc119823700e6032c041811900fe0e741e781410b2a150424081bf01d213242ae80f1069203aa00cc3d7070a2f0c0e0814d0519005604384f28007000c5e2400d804e190c04182e902320eac0678416800f009c06581b7061a0642002c0830232051c15585312015000e01380070196020c08c8003000a003401780150a622f02006cbbf1412023a002c003000e2efc504800d1786023c01381ab177e282403980cb05d2196401780150e7608445e083ed11ae05cc45081110076241a001c8d7177e000c0048003000a076c2ba4005804e2efc0018007000a006436e8083019604641d38659014a076c08d83bd02d1006603a8652800b01c4037808d1126036a001c027177e00640038a09001a032c1748005004e2f0c0398e9b1e46002c72e80191c3a0a3c0c5816f01062efc0ac85b50e5e39c42618fb7001a001c06582e902b613fc0128031000619ec01e80f902be05d419240319ce2002c72e8083177e056426180731d362824018817d09e100c60398e9b1e46002c72e8e1d051e062c0b78083177e05642da872f0baa0dd47c68fb7064a00c2002c043035a1bf401b88a1012a2b841ea802b0936061c06381f3046e001401d40378dfa2f0c738800b1cba020c5df8159098601cc74d8a0917820f5c01f84f10cfa142424381630e1e1c3406a88ff0cb20a2444980d1006d00fe0398e9b1e46002c72e8e1d051e062c0b78083177e05642da872f0baa0dd47db803f029d010e0138bbf0032001c504800d0196020c1748119008608dc02288a1012a02ec57080bd07aa0adc04c8187037607cc2f380050a0a10ec09789ef080d01165e182330ca2011432c8bc1177e14dc06b80d4808b2efc504808e8087009c5df80071412032c17481ab018e023a01fcf8d006100f62788e850b56093c27b40319eee05d41fb815e804b) (q (ReplayFast.packedGroup 4 0x2342c384708007009c000800b0126089c174837d04ea2f14000802700e60ba446b822706a20b645db8551016a2efa000c001176e020c08c8bbf01620402000cfb711ae009c0038bbd14123ddc7918e7100163974001866507e201cc74d818b01960014066848d0e5e17545e282e905b20c340008333003e006c2ac8083023206ac20480c70cb610c409b80b3003a01c40378d91098613c42ed816d001235ec2a983c5026a042c1d7800f00f6020403e801101c20cb4006401188360c340b38003003e006c5e08ff9013e19dc09c80f715324022007c02b0aea027a004c027177a02cc2cc8639009d001e0138bc500e6032c174800505b20c3470e8e9b0016000c33280831cba39c4003807100de0be400484f1098619c412b8d7b1b22284c01784028013009c0398e9b0016000c3328e7101960014066848d0e5e3c8c5e2800105d2024c01c800700e201bc17c80091ef2174400d801f09de2f0422b8ff71cba0fc40c585d505b20c3470e83330046020c007815d005e19a433f8431017e402c0448033177e02e46bd80fb0a220552004c02709de2f0404982e914120e6c004815d035605140c681e68013009c2948418800f009c0008bc500e6032c00283330106046432d8408800b009c738800b1cba000c33283f100e63a6c791818b0002) (ReplayFast.packedGroup 2 0x1004e01cc0018bc50cb2089c2048731177d000e5e28001004e01cc1a88bb700062ef446b81368007009c00088d700e62f141a88bb70006154405a8bbe80070304013800100e6002c11382e900062f045e282d904ea0d445db811904ce078c02b80890a9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800a000008080000000000000040000044010000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800a000008080000000000000040000044010000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000008080000000000000040000044010000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 76, 86, 90, 114, 175, 183, 205, 207, 219, 234] 0x4000800a000008080000000000000040000044010000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
