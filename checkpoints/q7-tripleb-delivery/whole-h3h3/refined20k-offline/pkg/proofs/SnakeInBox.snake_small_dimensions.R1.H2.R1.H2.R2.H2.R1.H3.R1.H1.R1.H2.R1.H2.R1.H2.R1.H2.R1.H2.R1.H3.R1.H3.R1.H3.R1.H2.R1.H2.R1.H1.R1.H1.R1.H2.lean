import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2d452835)) (.fork (leaf 0xf21642a819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3346584d)) (.fork (leaf 0x10616d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc5a839)) (.fork (leaf 0x1c61ac32863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61dc39833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21c434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x102a03) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ca38c62865)) (.fork (leaf 0x15e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234466891)) (.fork (leaf 0x1021c436869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x118a2f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22844c889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa25449815) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61ac2582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17a2ec568ab)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfa1742681d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4c821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de39c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10e1b9)) (.fork (leaf 0xe619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc31833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa33462845)) (.fork (leaf 0xf61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11718f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0xf61d439853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6604c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a631c61883)) (.fork (leaf 0xe21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434859) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xea1cc32863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1b432825) (leaf 0x121892))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b45582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15224444809) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc598a7)) (.fork (leaf 0xba1542681d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2444688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1942a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c69893)) (.fork (leaf 0xee1cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f43d875) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b454831) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842f859) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x10e1d1)) (.fork (leaf 0x1021c434831) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc51883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19631461883)) (.fork (leaf 0xd219c32849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3746d8cb)) (.fork (leaf 0x106a0b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16e2cc53897)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023f470881)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xea1b434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec39833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822e45b8b5)) (.fork (leaf 0xce19431823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc31833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x73066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21e434867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1422741081d)) (.fork (leaf 0x1622b4558a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1da1b435865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1922a444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea2d44a835)) (.fork (leaf 0xc21742a81d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023e47a8b9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1822e45b839)) (.fork (leaf 0xe619431823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19a31461845)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc48831) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1be17c2781f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436831) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8b9)) (.fork (leaf 0xe21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x133836))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219422825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7a0d40e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10e1f5)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc598a7)) (.fork (leaf 0xc217c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1de1bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce19c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1101ef)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2f45d89b)) (.fork (leaf 0xe61ac31823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea35469895)) (.fork (leaf 0xf61cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca35462845)) (.fork (leaf 0xf61bc35863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6a054)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0xf21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d81b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2644b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b435865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1101df)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xfa1742a81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f89d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ce1dc37867) (leaf 0x123816))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x114197) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f4568a5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61ac33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c63867)) (.fork (leaf 0x13625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43d85d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842e851) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5702e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62744d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021e43b839) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd219c32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xda19422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x128820))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c234466891)) (.fork (leaf 0x108a0f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x1c22844e891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b22644a889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1762cc5589b)) (.fork (leaf 0xda1a432825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10313d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc31833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043e841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619431843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3a473867)) (.fork (leaf 0x16224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0x1e61d439833) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x79072)) (.fork (leaf 0x1ca2b452825) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xea1941a825)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a23346588d)) (.fork (leaf 0x1da1b43584d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8d1)) (.fork (leaf 0x13623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc728e3)) (leaf 0x1722d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21e42c855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x19626c45883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc35867) (leaf 0x129822))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21d432835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b45588d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619431843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239c53867)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10317b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457891) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc53837)) (.fork (leaf 0xfe17c2781f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ca38c52865)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1e234466851)) (.fork (leaf 0x1021c436851) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x85)) (.fork (leaf 0x1c629451883) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d434865) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ea3544a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x104151) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1be2844f88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17e2ec578ab)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc217c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c48821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xe61ac31843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x104139) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61ec39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca33462845)) (.fork (leaf 0xf61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c456831) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e638c59873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e434839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1e23a472869)) (.fork (leaf 0x10f195) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10d1df)) (.fork (leaf 0x19224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ba36c668cb)) (leaf 0x1ea2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc59897)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x110a1f)) (.fork (leaf 0x14227c4e891) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345686d)) (.fork (leaf 0x10d197) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2b45288d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43d86d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c456891) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e859) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea39452865)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c428831) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a631461883)) (.fork (leaf 0xd219c32829) (leaf 0x12581a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021e43b859) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d436865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1541a815)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e2cc53837)) (.fork (leaf 0xbe15c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea394718a5)) (.fork (leaf 0x15a2744680d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e460881)) (.fork (leaf 0x1822844e891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xee19c2b847)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5589b)) (.fork (leaf 0xda1a432845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235462895)) (.fork (leaf 0xe618c29833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19231c61847)) (.fork (leaf 0xf61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x105145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc32835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x14227c1081f)) (.fork (leaf 0x1622b45588d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846f8d9)) (.fork (leaf 0x11e23445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1d239c728e3)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c23827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3945686d)) (.fork (leaf 0x16e27c4b817) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2c45688d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x10a17b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4568a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10aa13) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e23c4580f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021c434851) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x87)) (.fork (leaf 0x1c62ac51883) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b232463889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2dc59897)) (.fork (leaf 0xc217c2781f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e899) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x114a27)) (.fork (leaf 0x1b22644b889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe15c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1c61cc35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2644a893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61ec39853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xce19431843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x72064)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d239464869)) (.fork (leaf 0x16e2644b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1d439835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1181df)) (.fork (leaf 0x19226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc59837)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e639471863)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee19c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x117197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x1da2f45688d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xe619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61cc31853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214427849) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc53827) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1b43582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2844e895) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021f43d83d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842c851) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11318f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021e43a859) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba354668c5)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2444788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437869) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x20238460881)) (.fork (leaf 0x14227448821) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1722844c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2c45788f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61cc29833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61ac3182b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1622bc568ab)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61dc39853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c63897)) (.fork (leaf 0xea1cc2a835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7e0dc17827)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a23346584d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7659687b117b61eaa18dc13f0282097a18cc37306e2096a18bc36f06da096a18acfcb1fb50ab61568e1e86270ab470e4311855a386a187c2ad1c310c361568e1685130a2469c430b851234da184c2891a690c1e1448d32860b0a24698428d851a34aa181c28d1a510c061468d2685ff0a3469242fd851a348a147c28f1a1d0bc61478d0c85df0a3c68542ed851e3422175c28f1a0d0ba60058cfe85cf0aac65342e585563292171c2ab19450b861558ca085bf066c64242a3854631d216ec2a318e50a961528c6685630a94632429198ae0ac41488c4885b70ac462242d9964e18aa159cb210565010e590804285af2cac05982d5883604c2169cb330a160b2c19b42d1826a2caa166ce351c6e0b261668b32855b384c0008e14855320e441d883d107e098448e892116910a7e0e78b2c80732cac0988039026d0a7602d8b328127024c046429398fa31fc051c66b01462cd2147cd0304f23412146cd1f1a42064e3a78b2d03261d4459c42899a5a09f469742878d6a2cba090ccef19da33045bc8cc28233335c08c8cd88017002c6748cd719b206740058295055633a40908c97194e32e400582ab033633a40908ceb199e33446608cc3196a32941648c94833b32ac5bb412199b2335c6468b71191d002e1688121055632a414a8c9b0552322c1518c7b033a0a24146828f05260a1c0058fd91fae302a005c00b18310a1e1438c2685270a74618428f852630fa146c28f189d0a261448c5e833b0a7c636412185560a540cd82a3054a32f465f8cab194e325c64c8c8d191e321c63a8c6702420a441468c471892310c61b819d1869048662b8c5118a6048415642d185560a540cd8cd319aa330466182bb1972329c64c82c9990a31f45b48c7e8577330c6608cab16e90ac61588c3304d230d2158c28d186d0ab63768b2a8557327413d8c9e852b066c1548c8883370aac156829505220a3462c8c5b18a6311c6248c43186e066c61a42ad854a31a2155c2a318ed0aa615482a5053e31aa154c2a318f10a96630800318c50a8e637827118e10a7e144829518b90a26147828918990a3e149828f18790a4e14e8293185d0a7614e829f1fae3f54604429f8016305a14ec28718490a56144829118950a26147828918750a3e149828f18590a4e14982951faa3f4c603429580163052149c28718450a46144828d18710a26147828918550a3e14782911fa63f4460242918016304a147c28718410a361448c29051a0a3c7e78fcd18010a3e0058c0e851b0a1c60e428985120a347e88fcf18050a360058c108513307c143cb251835002e5908c0c801300245dd800a850b00245dc800a850700245db800a850300245da800a84ff00245d5800a800f00245c7800a800b00145ac800684fb00145ab800684f700145aa8006800700145a98006800300045a8800284f300045a7800284e300045a6800284d300045a5800284c32c9c5918b4484bf2c945908b4284bb2c8c5938b4084b72c845928b3e84a7002c58f800884a3002c58e8008847f002c58d80088467002c58c80088463002c58b8008845f2c440054229960a002a112ca9b0015088e4fe800a843f23cc003421d91e2001a107c8eb000d08364748006841723940034209915a000a103c8a50015080e3b1800683eb1d8400341f18ebe001a0f7c75d000d07b63ac800683cb1d5c00341c98eaa001a0e3c753000d070e394800283831c8c00141bd8d3a001a0ddc695000d06d632280068367190400341b18c7e001a0d3c639000d069631b8006834718d400341a18c66001a0cfc603000506762fe8002833717ec0014199800e17e40024197800e17dc0024195800e17cc0024185800e17c4002417d800e17bc002417b800617b40004173800617ac000416d800617a4000416b8006179c00041698006179400041678012178400541658012177c00541638bb200220b0c5d70011057e2ea800882af174c00441558b9e00220a9c5cb001105462da8008829f16cc004414d8b6200220a4c5ab001104f62958008825f149c004412b8a460022093c42f001104962158008823f10a4004411585ce0012084c2e5000903fe171800481f70b7c00240f985ba0012078c2db0009039e16c800481c30b5c00240df85aa001206ec28f00010366146800081af0a2400440cd850e0022065c2810011032613e8008818f09ec00440c584f20022061c1a7000903060d28004817f068c00240bd8342001205dc19f000902e60ce8004816f066c00240b183320012050c197000902560ca8004811705ac000408982d20002043c167000102160b280008107033400240818196001203fc0c9000901f6063800480f7031400240778186001203ac0c1000901ce05f800480e302f4002406f81760012036c08b000101ae044800080d3020c000406781020002032c0770009018e03a800480c301cc002404580e20012020c06f000900fe0368004807b01ac002403b80d2001201cc067000900ce0328004806300cc000402f80620002016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x158e55d8b3c896b2ae459e413382662caa098c131165512be2b18b3c85df00242ed42e3895e12d45a342a58c3a2cc20cec2ef033a33dc67c8cef19da0484171819d19ee04846768cef19f21c3c66c8cdd198e0a94655828685c72ca40a38b2b19ae337466382a519561b0a0cec5cd05c6336466b819d05c6335c2ee85cd0bb20a946648caf05c20ecc14982dd056216cc16d8c4116ba310a2eec2e319ae17345948cc3198e1764152419d9982331c0ce82a48bb332ac06a45d79bce21f46f244919dba124476f45d585e60bd412d4575967a2bcc3f385748ba735b43dd8d6e86ff0dfc59b443f887e096a09bc137165517463db826086772ccc19b833b057e018c12f45b38b663152171c2e319c10a0e1418f9e8b9f0a0c7ce45cd85c6338a149c29319010ece1d98c908b97243459845c9842e2df410d45c79b7221046dd45bf9dba264c76f45b7965a225431187b08b6b37e41378df68a93371c6dc8b8d1b7514564cf8b4889ef1454599449b859612821ffc191093d0f760438085053d075e0eb8b2c867b06344468b2c85d31844485426f965e0ba4137889916590ba644e8b2a855f0abc59e42e5965a1d3427b42df82f213f215dc3ff13262cd2155c33d16650a5624d8b38851f14642a4428d879a3b22144cb37094e0e0a0cdc745107620ba09dc9371266097208ccb2b05a22dbc09d411787c20f745a340db9d160d74746400b8b6a16dc144828d0546347414782e505be002c0cd8295055633fc6768d0119560aec08b8cab19de33b463e8c7f01b61b2c5944117990a326408c8cab19de33b46468c8f022e1b7c5954119994e32546528cbb199e046467242df85be32d4174812119950b96174812105ca333c673800b1a0116de2d18d468b6b35246ab42f18b463512151c2f10b6a0b8c67382a305ca33422daccfd05c6338466b8cd919f633bc5bd8cec85c70a8c6668ccb05760a961488cb085470a4416f8cb685230b8c2da85b705460a942d982908b6f0a4c64145b58766324a2d9cb330b6a16cc5958c530c5231422dacb2d18a6017c62845b398a2017462945b19c0a001c70345af9c86001472245ad9ca20bdc72945ab9e16100c78645678ace2cdc7b78a871ee1159e7b784f91ee10a0e1418f9b0a663e62141cb3705063e6c2b38f9885070a0c59e45a99f760a147de42e79f8600247e242e585be32ec17383b3052a325a16fc2e50b520a4c16f45a987663252149cc7d05262ca404f8c7e8b4734ec59787711a79166659b84330669161e3a6888d1065093e6dc824f1b750ece64680b5191d074e3a6888d06c5073e59e8abd157e252c1d940a1965a073c05081d28b0309ec12f457d858a0bcc14b452b967a24d429544c19ea613047aa44b39ea612cc7aa45779dba3b7c1f289a5166915d659e8ab717ee2af22b8c06f00e608522b7c08300fa08522b3c57d0acb14cc59b45618ace2cf22adc3cf01ce0f522a4c2cb092d1516599841b0a73015c19b45378ee22cba299cad10b022cf2295cacd14062afa294c4a90956097a229c45508a6096a293c91b124a0982292cb35119e272c49a8acd0a450bde59d82f71665148e4b38b348a4315e421d856c8a3f28bc59b451b8472097a280cf5314ca3d5227fc9a1134e098227ec21516ca086227cc4f9167513ee17b84e889ef1e9c59644f3967613ac5d084e489c72ce416184a909bf12845c0849a87f70d9c1fd405d80ba2cca26ecb35156e0d9c59a839507262cdc568857f157913665968b330812144c1f88337039e0384050825e86c325341b04037806e0e8a26acb2f0d6512e63f287e3093323e412e42839f323e6c1418ad51669118628584608923266c4cb82608917230c4628b370b120e3a244cb7f03a9121619d8b3288c735cc6c3423d9b7208f46dd446185960d0a22bc8c112d904e609c8b2a888b25bc59a44438e8e20aa0f7c4c7168d071e0e381ef106510be3b6842d8e621caa215cb3b09c62ebc27343fd9676142c1fe442989c62cea213cf8305023e12212c43b0ad50f9676e83e51dbd10867a98f5514de29c4130441d82762caa20bc3670ac904d65958b6d026902d605a86871655104e7578ec488233c5c13f8f18880f3e94203440b965e1aca204cb330a260cea0e4c1c91f5d101e0e48fac872b0e5459a4403883a2cca157c56b171615820f8c2af03e10ff621984e283e3234c59b41ef83e207bc3c843fb8af215921fbc57f03ee159a1dccafb07710e561c98b9507290fc65968513064d0fb63da87b916910f9e14083e687d33d4c2568f5487cf13c425285030a590a0e7cc858b1f3507267d482831f55071e0e381c90f210f162858b3887871fc43f7825c87830c8c55b43bf95e60ee63a6882a87671fb43f5825c8457064c115834887470d1459741d983b22cb21cdc83517da20b21c5c7a717be1ea21c1c47b172a11f21bfc8cf159a28ba1bac8c312150dbe24e8b9b093d0db63f3886686c71f9c579882a86c3252c12e435f96660cfc5cc833a867f0cfc599434d8fce2cf21a5c2830b6d05e60bc873d166d0d263f38330868f159459e434596521aca19acb3708ee11fc05e84a904bd0cce30b87b70f350cc657a882a865f09e43f0872f0e550cb65698ab886570f8c1ef825e86531d9c18f432783a62cb2192cacb15122c32191ca1114260972190c4350ad90c7e3a48a130e55) (ReplayFast.packedGroup 6 0x1a861508296889f1144227825a8b1702741c744df89be2ce2299c5330b162cda207c40f13be2cd234fc09d16691a765058a0d04b91a6e4eb8b308d33234459846979dd23bac1f28ed11d663af234acb351396148a349cb2f0ed221cc2ed4691965e1b1a347c24d0421164e48d8b30864b2ce4253859309410a164e9828511060c92344cb2902262d9c0864687967216940c784968d073ccc7a2430f9e4e3c0c18746819dc23bca33fceb91da519ee75c8ecc8cf33a447534677859a39ea324ce651cf516b67328e8085bb0b742d645b18b6216b231fcdbf1ba918f66df8dda8c7716cc6d446399b2a36a231bcd951b5d168e2d18d8685d70bac6b246359a9a3592319c2eb1abd18c66a68d5e8b6b16d431f8ee28b6b0c3431e8ece861b0c3431d8eba861b0bfc31c8ea885ff0bfc31b8e9285ff0b342da8e7c859b0b3416e82ff061a38a2166c2cd1ccd0b7631882dd0c6a37b2318c62d0c66375a316c62b0c623702315c5b30c5a36aa2d9c5b30c56365a2d9c5a30b6636222d1c3050b4635d2182c2eb060a3582049c27100260c5c04942eb85fa0bac6a7462f880627c2217c279141a1fbc217422b816a09bc11545c591060a144ed8a8915be2c322e0c8a10d1d16a654b862e8acf2c24572451d96122142213cb091251011e28e804684eb171413a42b78b820ada148c2910c910ac61488cdd056216a467a42fd85220bf42b38cde8507109c1414645884e1912320c6410c8919d67a88f608ce73d3c7b046719ea23d7a337cf4f1ebd19b67968f3e8cd73cb479e46699df60c4a333cedb1ddd199676c8eee8cc73b6c77646619db23bb232fceaf1d8d19767588ec68cb73a1c74e46599d123a7232bce891d3d19561848e708b5f16bc73942ad9bc20ab2329cde3055919466db8dca8c9f36d46e5464d9b6e3732325cd8f1b41002e0058d7e8c93337417e42918c920a446594649995e3322173cfb305cd0c2e7d882e686073ecc7db42f19f623eda0cec19d1ad10b6e0ce8d66801706740058d6a85470b6c6a8419d8c920bc41858303033a0a8c68d464985b63552323c2db1aa50b9e7da82e683933e9c0e442839f2e0a0a322cf950505173e7c985ce8c873e442e744279eda109a320cf6b084d11367b4844c8b573d9c22643b39eca0eca189cf0906250c46783831088233c1420885ab1e2110462088f1c8c7f3b2c31eceb70c773a9431cce8f0c6f39e42dac2cd1cc50c2671883088b5f38cc18443079c5e0c1a180ce2b060116b671382fe859b0c342d685af1c4a0b3471c45af8b5e391a2d6c5ad1ca90ab66fa82ac85db37cc17642e19bde0b822d8cdeb05b90c3631a830d0b6237a42da8dfa8b6316c470446359ba618ce6de86319b4e18b66c9862b9b0a16ce6b885a39aba0c161758d4a85fb33cc15842eb8b52168c18282fd1a2a33c417545a38b4634fa2d4ccdb0acf32bc662429398860a4a18acc4105250b9e18a82e70b523f02173c2e71f910c5618a85670b523efa2b3c2e71f8d109e2138f810ace3dda213c4271f1511362268f7f0ace3dd2226c4271f110ece1d98f7d0ace3dca1d9c4271f0d0c4e18985ab1e290c4e2088f2086230c442d58f128623104478f430f861e16ac787430f88223c6a184c309061e0b34720430f8b5e393a184c5ad1cb90c1e1838309059a38fa184c5af1c990c1e2d68e5a86030c0418382cd1c790c1e2d78e4a860316b472c42ff85fe0c041668e3a860316bc72442ff8b5a395a156c2ad05fe16d470142ff8b623842176c31305da16d470042ed8b62383a170c31105c216d46ff42e18b62383216ec30f05ba16d46fe42dd8b62382a16dc2db0612067468c830085b7168c6a142b185620c1c17f82ed1a2d0ac62d18d4085270b841d9829305ba0ac416d85b28883113459c844114122cda313cf7909ee3dea312ca0d0e661f842f7462391f22cc20b7c2790356062c0b745159dba3b7c2bb8514811b09c4048808c8c432cbc360461f9672166c24d457d800215f230ec6c1165d109659e857908490fee1fd8b3c885b09e4216427384de09ca30dcb3d159e282c55c431f84f20c7a194c279065118561ea8b9b07ad184e038808107a5183e1ec8b6f07a518365ea89c0826b04d409c438387062cda067c27b019d182e3d88b2c8ad315a459e456b8ad62cf224bc4971671001e00388a68c131ebc596438f871e2cd2303c001117118165188b368c07296459c460194a62ce22ffca4f167117f652b8b38821f043c59445fb92da2cd214bc001052d17e605a8b270d1109fe13f8a008bef244c59845f592222cc223bc477166d17ce13c816e871b0e3459a439187222cd21c9c39316690e5e1cb8b34886309fc21845f184fa1d92296c2710119044e0898b288217042c594410d821a2ca2088c111165100d6134803483ab0754596447f88fe2cda23ac475166d11ee23d8b3688f311e459b447d88fa2cda250c4a11671127e24f8b38893b127459c41a984fa06a2140c2810a5907460e88b2c80f3000c03c44eb89d62cea272c4e5167513a62748b3a89cf139c59d45ef84f21caa145c00705150ce619c8b3289db13b459d45ed94662cda2f5c909166117a651b8b368bcf242c59845e5850a2c322f1c90f16610d061a08b328bc30cdc59945df957a2cf2004c0091629177655b8b3c8bb7219c59745d9945a2cda2e6cabf1679))) (q (q (ReplayFast.packedGroup 6 0x46406281168d8705c40bf85f280e30b4403881308ab71b1c1b040398fda00e42ad825e81ab03543618b2a843b17dc36b821d04c11fc657985dc8fdb2cac09f80a9026d1b4627886d08fc3106c05983ce8fbb1bbc323819d0ba635ea3ecc2130176085a14ac1930e9a0a523ebc143028a2d1a02fc05f16650f0659e8af307811a8e59e87d708aa1a8c22947d7967a15fc2b4856b03f20c5a351c3170d450b3e1678b328fa7048417e875919ad1f3e59a838d17460e3a3e6cb3506ce1c762bf838e8cef1a6c20189c085bb0a8c6b18d771b1636646d68dc31bb20b8418082dd0cee39ac33c8e7f1d2a3aac7618ebf0cc63b5c3348ee90cd63bdc33783110c821f0c0e48f390ed63d2c2038f5b0b56190a38dc27d04c11bce34e86b08de32cbc35946338c4e356438d8cc30c662cb42e984628ddf189c38e4315862a1bca370c3150dc119a63778668861f1bc4377830e87670c541d944118dde1042323c6270c8d16c636f85b0859b189c36f8293059a3a02180c6df060118b631382930c5a376a183c6df060d195636f865485b7189c16d42a38c4e0a8a175c2930c4e0baa0cec62703390c3614986df0c4e0c3476642dd85261b7c31382dc8cef0a4c31386df0ced18ee31382930c7518ae31382930c550bfe14986270dbe0bfc75347cb8526189c31947c98526189c3168dd48b47189c14985a2860b189c149830485fb189c14982fc8243189c14981208b67189c14985b31b5d192e005864a8c830c543204283862a0a0a322c3150c89113618a844c8b570c542d5466d8de219b2335c6f10cd50c46377831086271bbc77e83128f8f1bc479447c38de23caa0f8c69903e22cd23dccb37168e129c278847c8f63063c2f947ad966e097c29482a708f1148e59a825d0f5a230429147af9656106c09b82d1015e015c12d47ad927624f412e47ab8a1a063414f47958f362f5c3ca47a983a22e140ec47a79676144c0d684288f4b36e41268dba8f432cf43f38af50bb91e7e579874d10651c3e677870f19d90ac659a8eb507ca0ac23cecf5b1eba14047a18f468f2f3d4c3b08f548f1f0a4c313830508c6168c2e98d5a8f13027404f8522821b2ca40868b6502211e0e73b8e9b0efb39fc72f8e688ef71bc43778f31166e39dc7358e7f1d363ab47608ed51dd23bdc1888f2b1e721dd479a8f2908223bd47728ed11d7a3aac3bcce971cbe19223bac3151e9a1cb433a86450b561dc60e48643080e1daa3b2c82d17ca20aa25eca65097a2ce23a2c879013a2ca2005c6271a921d9400546f196763c8c2208f248c4f34440bc8d12862b189c59d429385260a9418a46df8dbe2cd43788b308ddf3c0477f87450dde2cc23a2c74516511dae7dc82e68ecb0a8c0ce44ef8a1613ba3b1cb3905960dee285849686ef0dec1bb810a809b013401b8034851f0a3c59c476194f229dc130475f880a10345a346cd8e221b3412f475d85860f7c307475b91762364303475999de051c676420d841a17f23abc8c30a3d1b3e59a86cf16611bd659889cb0de903b607b80ed071d1d5657a8aff0ad5012e01b804b00691d4e54284f9166d1d46150874e841f172c10785e68e9f0b1c14b474593ca2cc21c5c38b16591d0e294836e841b08342ff473d965a1ecc3a0860a8beb17d42fb473986a6097a39ac4f1168d1cce3d982608e5b3d6c7ae83e91e823d1a395c8bd0c0d1ca67a38f568e4f35b40f48d6e8e4b2ce40c384ab06dd1c8e6dc88471b751c866bb8d790e3f174c6ad863085633af4148ced11dc90486148812105611c766ad82db1afa358c6a482a28e370c5415282928e3339a473f47179ada1f246b74613821e042c309803f04bd1c567a98a791ea91c4e087803f02151c4659a809907c60e52386cedd07ea3b7a385c5a505960f3c5d483da83eb2cb43a185fd03ea1822384cb39052a2e6424f47079e6a3d1a15acb350d322c8415a4705812e090c2e441a5965a0b943a681a48e0736446cc470185920f6237fc1390ab60c6a37ec14116551bee6dc884b1b7513fe76e84ff1dbd079641881e510551be622281bd0a451bde46086068deb1a6436b46db9662185c54586da8de72ce47a183e90cde3d2c7ad86e08de338840f88e228ddf3bfc2078f008dbf388434c8e22894f129c36f46ed8e5a17ba0d2c1a50c111ba641c86e88d9f23242fb821d088917d65e085f482bb20ec367415999de33b40ac815d04bd1bae2f7825c8dd320fc5a446e79daa3ba20dac1b5034e182a372cee91ded011e28584ec8087011c02146e39e723d2c7ad42bb8576097a370c6410b56072432182f1080e0c2a36fc4a5168d14262848b388dbb36646d646ab8d562cea36dc5cb17de178a284c4a50a12127a101c83d0cfa20c20f6c20303da20ca36cc8cf0daf179c0d885f68dab2cd44678ae10a451b4e59886191506179a368c50509dd163628284f109d915962c685648d9f1d1441946cd966a0a9c1ef83968d971dd43b9825c89cb1aac596877709c9122e2458b348d7f1dbc3b6825c8d7b10e421b825a8d7706342f946b98eda10b235bcb35119e1a5235aca05140e0972358c8c30c0d0186020806102211abe0ee81e306551ab656784b48147028c5944489965a122419345338afe14cc25a46ab89ca2e14276443f887a10fa352caf316711a8e59e857f03f615821fbc3f7167907f60ff81fd04b5) (ReplayFast.packedGroup 6 0x102602d84088317062c59b43eb85920b2c59c860317b618021d8c0b307a90e86596882300a72ccc59680530a26121403283f085f3014409a40a3966e2b34501818a813f027c05142b5890a0cfc27b82c90bfd0ace3ef8ad31581062e3028bd70bd106063f38af3158100ee00183ef04bd00e601d8b35126a09e459785350a8615642ab86b30d921b0436386c516522cac12e82b300720c8c0c58b3305f2064c04284fd01620ad436386c5064609e412e86b316521b043648b35126a060446f83b0856b0ad415c860711be0b24140841b165a0f3c02d80b506720d8c07f826f07410be601d8b35126a2cbc36386c500720c8c2ab85590a86154c3608b2b05f22b343f38af315810be613c825d126a2cdc0ba85f303562cb459888f913960be44e043a18636046215cc8c116610ad647c8b30831724d459787df15a62bcc5604181965602cc0c0818b165a2ccc59582810836039c12f81258636021e028813880730acc597803b0b7216ec29a85530a8615642ab8b3900720ae419e818d010e2cb43ef8692810f2cbc36382790d8a09743598b290326021419e818f031a13f459687e70752027c0438b35126a13e459888f91396230422b8695134e087455083ea810f2cdc2928b3080732ce459786c704f21b1412e86b316522cd449a8039118e2b3415c8085067a06340438b2f0fbe2ce419e818d0d262cb2043cb2d0fce1b5c04f83a080732ce459786c10d662ca43648039013e0ad43ef8087067a06343498b2c810f2cbc35986c90d820ad459b8b391656127c0a68529094a121c0438125165e22343494125965a075c40481e30249121e59785f303562cb4446869280732cdc59c8b2f0d8e09e4362825d0d821acc59486c9166a24d40ba847d08ee053429484a50d32121c2558089092e1b5c56984fd0072115c5984487829a2cbc36382790d8a097435985f30f62064c19e84870fce13a417b800316522cd449a86d715a62a8c55084fd0dee181a1f5c84710650ea659783a1818a1da42ed42b98ec62cca092c125168d0ad659b8b3916562ca400b817508fa11dc1098115029a14a425584a504aa0c6c5a3811f024a043401982b502720b4409a82b904ea09cc1d480c7831a125a01cc99307d60ea41d08b47018e00e237bc82b106602d40dd8847048a09845a388d7023e0f3a36bc69516610ace01d85430aae2cbc36382790d8a09743608b2b166a24d459888f90566272c4e082f91672142c599446785920a0222bcb351396115a1d8cb3111f21bda1bac0b50166074a140c41b05010db60ba821285f7000c13042f98806230447c89350646181c599898105920a063f083cf016a074a01dc5350aa615643fd803b09b62cc41598b2f05f22cbc36382790d8a097447c86c10d921acc2ad86fd05f62cbc3b4828085f71fcc38980330cee1da41ba82d104de0db217cc32b10321f7c41242b791be181a159cb2d0a262cca140cb2f10fa209a0eccb2d009e09940ec415b959e2b0201dc03b0ff616e42dd85350aa6150c2ac855702b61384598815b100e0ec419583df05ee09e4597855b0d661b2436086c70d8a1bf4595825d05660adc3608b2b0d660cac37e86c50d8e1b241ef8a8311861bcc16488371012184c08882a5006601142f386d713960a0423387ce856f0adc1be81f10d822cac37e86c50d8e1b2435988090e26044401980450dae0f9c59c83230c0e2ccc1648838856f05d423b42b384f2097417b8017001e2cdc54188c30de60b2441b8111054a00cc02285e713961f3c15982b705f60be420d83389073106c19c48378d3619dc2fb8b3300a20d7419c43758d8e09e4362825d0d662ca4364887d106e1fcc3898b37054a1a6c5418374906f21cc0ba80c487630cac59783b1074a1b2436086fd165604e40288b329053282c40e481b91be206a413cb2f111a1f9c2ed4825965e223434941d7965a07545af81d6900f201c40cc1710be602c410a4807965e1f7c40385f30172206434986c1165a07540eb8b5f1655208e02d84d8903f05d423b481d91f21ac240dc8e1092d0f8629b84e886b30d645a3415b965e13a40d58087165a1ddc44687e70d26176c43e8212819300cc08c40c584b2084a01dc7fb04f22cbc2dc85bb0a6a154c2ac84d309a213340ad85f307c2206c0b387e7103a1acc36486c116522cac3eb80c501720324195803b0231031640f80c5018e09944118216903f2cbc0eb81190ed2176c43e8171103e1a2240dcb2f022e13c45988b370ab61b1c362881b04b9208e3fa8b2c903f00cc195481d90321abc4468b2c903309bc44681d6902f02d409c412b808200cc0ea4127824e04ac5a3415b84f22cbc042881d165e1f7c403832b16622cbc3ef82790ea6205c0ad84f1166e2b3c39d8818903b085410980cb0ab61b1c362825d1662206c59b84f1022d206e47c86f3022e04ac164880490331b1c3628757966e097434e8756902f2cbc59486b2902b1a6c4e5838e90271b1c36284989023097419188df101f23e430348098d661b2403047f58fea2cba403cb2f02fe1fd459647f38d661b2437e81128d4b0634352415b822e056c59786c90d822cac08b87f3165e013c596888d0d251fce08c826f04ca1fca402cb3305560d045b087fd8d822caa3fdcb2f013a0d123fbcaf115811bf635986c10dfa2ca23fac88d0d251fce3498b2c8daf)) (q (ReplayFast.packedGroup 6 0x4e404b82170156044c1218273054a009402182768a9f140459c450390a6215c5a3405f80be18a4596441d965604dc5b0841c896701bc0398216893f3b94208c7c71dea10421f3cebf1d863b5c3318ee90cd23bdc33583110f863ce40b087c70822218c77a42eb9ada07ac6b7407f877a3b2203ec07d0106085a03bc07700fe085a172c7b70e650b7637785d31af509d602b833e8157008400c851b0156033a11cc7e50fc609720d8c5d7165d052e010801f19de33b40ac814b16521c3c5954161966e3cbc79a8f4d0cea19040e4876b080e190c3ce85aa82bf2b6c2f241559daa1b94188412f8a62155443485550a6201ec10981551b02364432587a504723694327807f19da090c125824d1a920a8c2b78edd0ae209ec4208ea30a7e3e8477885571f1e2cbc6e786c50bae1b0436386b30d9221f41568b2b19b2330c655812105d61e3c3ee87210c7236346c5863f1b3a36642d88db10a9236b46ee8dc305da376418382e10b5e0c047378e6b1d0a195c426815f10a2100c4d58137027209bc02e8b5f165a356413987690ba6211413a873d059a1f8c2e18e9b0d2a16f4756865d025e214c36781611082100c59686cf10a6174c6ac8cab198633b46a4885d04c21e5c42f85d11ec63d0c42c4161966e05843db831d16723d0c1f48e771ec60b720b0cb370e7a2104130886502c23d047a182e5148a1d6c59841618a7e3bc42aa8d810aae3e3c7b18860825f373c6d285551b0204843ee8d8d1b3a36c46a482a305d61c846c58d990a92377417683071b5a370c6ec82e1060239bc3c786390c7e16c47358e851ab22cb42e982cd1d36192c32782ad0b5e195c4208ea31d5a197459787690e7a3b7429f8fa11de2155c7c785310a9e2d1c7b1816110d612cc3dc85030ba23d0c0978f4302421f746c68d9d1b62352415182eb0e42362c6cc85491bba0bb41838dad1b86376417083011cde1e3c31c863f0b6239ac7428d59165a174c1668e9b0c96193c15685af0cae3ab432e8fa10f6e1e5430581b103263a3424f84a71e5e2152097c261117e181c09787bb10ae216479783e7142e0d6c2fb412f9e8612cc6ac8fa10c16064c24f84a7025e3cbc745885490d704843ee8d8d1b3a36c415182eb0e42362c6cc85491bba0bb41838dad1b86376417083011cde1e3c31c863f0b6239ac7428d59165a174c1668e9b0c96193c15685af0cae3a8c756865d0e7a2ce47a0831d1cee1edc1308421059e2cdc798873505ba11f40978e8a90a314c42aa857100fe2cbc03d821310fa2134428486989fa2ca43598b2e90cf07c4303486587d2108459c48639dca19fc1b38eb290c304843ee8d8d1b3a36c415182eb0e42362c6cc85491bba0bb41838dad1b86376417083011cde1e3c31c863f0b6239ac7428d59165a174c1668e9b0c96193c15685af0cae21047518ead0cba3b747d08e7705b91b3e798885d04c2217c7988f2f165222fc3038a1d142e288c3c982a502221014367485f91ae236c1e8485d8f6e1e5430b8b3090b304843ee8d8d1b3a36c415182eb0e42362c6cc85491bba0bb41838dad1b86376417083011cde1e3c31c863f0b6239ac74282cd1d36192c32782ad0b5e195c4208ea31d5a197476e8fa11cee0b7242bce8b06b63a3242ace7705b91746596831d0ba20b3e35a88bf0c0d058620188550806140c16783d111be058242acb3911be0b241e8416188060f4424b897d12fe064c416415f82c2057c09b48539d1a3a2c1ab8b3290a30d9c42089c1166a272c598435b86b62cca340c681061d0ed61da8ec8909b2cbc36486c10d8a21343f1869511f22cc2426c845165a2ccc5958b2f00b6107413785db0d7e23e459848499656106c02d8138908b2cbc3b4888d0bb5210649c83671669126647d84988ad32cf42578ba70ad120fe5978bcf0bb520ee07f825e907314a410cc21300f6086241bcda50b8e36b46e147d39652330c3e946e38f861b8a412c9cb1661146e11b851a904715fc2b64819892e03c424f4807966e1cdc28f4741965a1ecc3a086088ff724fc4a1825c8fef2cbc12e86c48f9f2cdc2c482a70b310b8e0a1814505c60c6a39ac4f50e6915266e485491b4a36b2391c1b504c11c0659982ab172e121237bc2c506ca1a8236bc7230df609822a9c6c1165d07be7a98f55098207ba252c3230fed0fce1f9834a878b1a241d4c0d101a6096a17dc4ad09922ce412f8a6f05f50cf63e18f3881130b2c30740399662155c29a803901121a7c36b4089965e1b1413c86c704ba23e43608b2b0aae150c2a98535007212942ad87e70ab227040448a0b166e05d41d486d68113100c3038b33078a13e422b8193010a02244be897f16721ec419e882a8d3f272c34f86008daf2cbc59486b28d772ce428684968d332ce4286849e897712ec5328b388d2b1b1c362825c8c0b2cd4153839687532acc5588aa300722cbc29a85530ab2155c1d485e90c0a2cbc362460586462ce43fa860316590ea630284a50d2a22341d4460584f22cbc596860316722844302825d0d8d1a5604e809f0d29181659786c4826704c45b981328c0706ac35d46018d36272c1c945e9965e1b1a292caf515810f1627c881b11be0f1227cc2c90c1d129636382790d8a09743598b2903e20e5c15c43d387aa2e5c1e941f183e22cc2243c2bf04bd0e5e59a839716ce0e4222bc8df0e01) (ReplayFast.packedGroup 6 0x1f2646688dd0f91168e46688dd0b450c16466830482432334090446391ba118a2d9c8dd119a16ca325c8dd0c95002e46e800b1b1e368a0e4c8e50391101e472840692130dac755490791ba3632482c8dd1b15240e1b58eac920315942bd84b491ff012401a42ff91ba0dac4668e7705fd1dc647286450ee123f611e8da491ef12ec13d876091eb064c3b148f39b8a364431c48f184f6149a477c033068523b6566809d166923ae46e88cd1a92168a474c245168d18f631e82e08a7f2cf4567853e912705d444948558ac62ff442a446f822a030c12f40638102018c41d441988320bba235c46b08de0e3a473c8cf117d170e59e89350b8523964728b391f422bf47d148e59f42169c7d1479d9b661522204c40916651abe357879d022d238e12688e18492097a46ecd811b061fa63f48b2e8e1f1c3c32845939d16164c746447b88fe2df423d48db881e2cc2458cee51161235e19e8f4a91ab2cf42cf83fa91a70cac1c8463f8c7e16c233dc67b0d0123464668b2b19b21d6418247d384ba1fec30342fd919a0bf43e948cd99560352448cd9b1b5a224244bc4d91d05203e49f880e8013225c547800887ef167c1b3857f068e2ecc1fb48c588761942387c7e9165d0bf617e81210e1e336245fcb351396111245ecb39089e0b2c063471b87de268438d4335966e097c153833491730b2c2d287e0916f0f8c0548614916b02cc45748b385c2370c6ec436586ca096a458c4111e6922be1e78ba307a122b6195875d07aa22ae054825e85c31c8417045b18e4216c2176c72105d9194e3908652855b1c8415642ff8e420bfa2e6c5650b991c6e38d825e91532ce4165861f016e125a453c5f30c4b0c641a345258e8e189225cc8fb097101ae4a0852480cf019c03583ce8d771d2c0c987470d762cb2452c3d900ea0f3a451c36104f210fa450ce850f050cb659e89350659227e59e89410bb922760fd8373015e023244dcb3702ee12ac23e476b9d7a3b5c33380ab0cde19040e4876b080e190c2d58f5b1e960cf413b8ee90d2e22662df8ec88e07371c2a485c70e052256595805b0231224e2c48212897712ec25e825e8883110459d488f911e2fec44547d19ada1f446b74891847a370a447c95d12b61762445c95d12b6147a3a9c7531661221e3ea87f4910b3d4c7aa8a7105f5036e7458e8d01b61ce2441c60b0c12017427b85e08f371e6c5e08798910321bc43d8b4890ff0014130487d96720dec2858877816e128243ac50b094521c612c87d886f70dec59c476782d205b43b387310e8e2132436c23b046a2d1a435c0a7083921a6599834116c20aaa431ce8b0a4e3a32430cb330a32217e02d85e090b321642f7485d8e9617ba42cc1930e8e1d2c5968b390a32125a42acb3d0f521772390cde704b237920cec721033a21446b1419d833a35ea428cd6d1ade356c5c38d5886d73a8c750836b12722cd217dcf5305f63d52426c69d0dd520e659b873b119e20a62ec8bfb0a3d0d7e1af84288197084c06582148fbb0d4c59947db971208423e3c9cb0d36180407d838e808f111c02340938752024a3e1c0b50592261c20d83ce80ef01dc03e84b3019d1eee460813b0c0d1ee620887ab9dca3b9c2df8ec90cf5017e3d987370f31017602f805d16551ea61b5893516691d3e49a874e8f3b077c0f3832a8f2f36e41248dba8e9f2b343364651967a15ec2b4464d8ca219346dc8dbb1b622e346d24733966e2b3c28f466d967a12d45f685cc8cd73a2c7468923166119a6334866c86270c4c3364301862619aa170c2e106011c860ce8d7c8cdb1f0c33643098f863cea183c3070dbe0c2473946f7860e39ba26cc3071cd90c4677c831086bf13dc59d425984b2221459442b586be0ad219bcb331672295c5298a9105920cda029c05309b10b3e46c82ce88b3116422e88388de72ca40a083a902211bbe0b986f2887f175412d843f0ded07d60fa8b388dcb106c3548b2a856724d4159458b966a16242c546cf83561eaa21bc4370ea1122e460848a89cb139459d46c9967a2b345018ab887ff2ce42ce83fe81270034049465d8aca2b8a143c2f3050d18d64a5882885f7132c17d443d887a0d94150857c8c07112c30146298f522cb22f2c7db0e5e1db42f745d78c8e18d22e8caf10b99170e56985628b7b2bd42b145af8892112c12d453f8fbe12d21f3cb3d08a612ba199c453052d0b762238b3885b7233c598428788921d3a13bcef70621016602c803484e7083413041b380ae04e20d1c1b30346182a021c0430d662cba021cbd51656035402184030042007c594831b015204ba0d8c2a50bcd035606a8287165104be595813716be04e2021c70d029604bc0bc87a504f614fc7d085551b023bc42ab8f8f165a356402181b117aa2cac2018021003e2cbc35986c916520c6c139812f17aa05d45958b3300ae0c62139c0a9027106c65988b3715063cbc72f81b11b22192c16d82dd1b1a367432885d31a920a8c6b18d771b1636646d985490ca619545ea8cd9135626cc4208ea3165e373c35986c910fa1da46ee8cc319560ccc3cc82ed0c5616cc3d983070c7e370c1308e6d0b6237644658e7705c217dc74186490602149c32b87831cd23a2c75685ad1d2a19e432e8eab1ec60f9a055c6690cd5010e2aa853100fa12cc03b8bd50806006459d85bb165e1acc3648b29026e)))) (q (q (ReplayFast.packedGroup 6 0x22a659c861f11520b8a39fc73f0dd927fe06f80f910d127d64fa85e093fb0ea417c49799656106c3ba46438a261e9c4fd842886233b24321869708220c444bc49fb8356096a4fcc17709f927d606c825b035a014a0eec1dd03c6097a4f8c56317fe12d24f7cbd30bb526466e182ec912339dc31c8891126239a43c18e7f0cbe264449449e9908e21fc471499191d218fc4af88530f8125a609082fd19b2264466145738ae625a20d4c2410351276e17e89da89ef13dc59d49e59652330c46849e39d32197a186c63f0b8e16c2149c30d0525278659e84350b360d1a4efc5b10c76171c31f49db8bae258a48ac779166d0b6e16d85e6877f233c48a420d96722bcc596874d077e1e7c0d281bb0419276606d827b10c51c1606d87050a05275e3eb810e8bfb257c494420d8bfa08340f682608cdb1a7433646158dae000c3b542e7815e18520e4c1c905cd274e054813893a302d409749cf864606024b5c3011da219bc4b549c98b8e18f2222c6f9043a11124e3cee50621270e37b8e828993132443149bf88a615f2375c6cb0dd520d65e68834937b1ad440e825c937705e4471821093732b344cd47bd965a1d340d286090f7a09821d8c59f076126662b28acd0ad1034659580d113310c2e566818085e30bc4185406b959a01aa3dfc83712611ef63de87bf169126de090863093633a6448349a98afe027410b496b8dc23b944b58f5a934b397c47449a3913a15f24cec6b514711ee633f87b89337280c0c04999815e04e23c4c789042524a64cb892892cb36446cc863712c9240e76b8ee891d316b44848e770c9116c66c8862b0c7e23f42d845fb939622fc5e385fa917b096408947c19b7236ec12788e88f7735b43e08d6e8027004c00788bc8127004c00a80928ecf23e40bd87ba8ca705ec3f58766859f05ac0b982ce860f194c18342ad855a0c1a32ac6530ca90c0e15686548393072418142f183920bc232fc9030cbd265e4818ec2920f240c760419d833a241a176cddf05d924166bc8904932b169c57e8b38914f229c59e44cb89962cd24c9c6c1165d105e20b8b3c9243248459a485590aa2cf21fbc3f71679223e4478b36808f011c59d474f8e9e2cf23e7c021003a1f3a377c16b0ddd26463538b2e913b034444e4887910e2cba1b7c36f16711b3e3678b2c8d731f8c503874b0d710b6602e82d88c87190c158446f810611ba448c89111e5263e26184c50635246e59587d712362d1a17ccb2b02820be24c6c1fb0122084a4c5c26f05a126262bd84ae8f930c6c168408f814a023a2d8c7c90b6124964928f52930f373c498497595f622344ba462d9b8618f2170c62d05c125fe231863692f30cf479a8f4b1e8e3d6c7ab85ab076525d63a6876485230a4418849739496291c3b249099d2e24224adc26f0bb5173e18d812e862b0cf418a43d98b8e370a032c06507b1101e04183d087670a0c1d981c90b9e0c0c20382e68b03106c4ad44cb9192268445f44c984fa036a16bc2d7165510867a98f550842132c264858092270c641e7413382662caa3bac913165504ce0598267026515467a587750cea3cd479885010aa125c613b833d0ee925be1848f4a92db042412f496b9e960c4419e49698b220d1a4b3c96104bd2596479823d1b8523362ac8535042520ee4668b2a839b356c0e68d588e37377417644bb9ea612ec7aa43f587ea1c6a032c8a500ca20ea4b1cd771209256e1b9895a92c302a41fa83d0882f15fc20b495f9d2a242216bc26705ad25765958591078e1f5c097493d8c62118a445c1f903f6096a1e9c07301060f4a401c40313810a5e0fc8555052d1b5659b88cf13961b545708803111622fa3bccf310f06240c7608ec91daa199c0558f4116721de43bd89091dba3b7c386893d134e22124adc0af079d24964928f5492b3118c6cd495788c618e2335ce8b1d1a19ac48f8b4892ab3b7476f870d0e35254e7358e7e8e37269c38d49519da2253e74a89091d790d4e74583531d1925263bc890883eb06940fa49478ed6001436b48f39b3623ca4a1c2e11b363764479cda5106e36b4479493d9d923b0c494493b9da2127a498cdd905c114b62318d9b1b59023e047852c925f0b141e749299daa199c34b80ab04ee19bc19e8f4b0aa33d6c2d58770852f07ec2a8825b04e70b1414b41f583ea09ca492c4c90996097a490c8cf159a1be247bcf5311ee3d52321cebf1da21eac3218ee4923b02a4097491b84ca0b422bec57d04b5244e0598132903f2cdc2bd881e92230bfc72f490f8c9219e2486c8c1056d242e0998b2a91ff2cbc3f3884491b305d42f9472b91b21caa472c7eb11bb1d1c2f7447b88f62cda466c7d702311f16386825f07df3b741f78ede8ef339dc7358e7f0ef100ee76e8edf0e1a00ec27f47c18f821f14130476b9b72238c6dd472184f6098236fc74b08591a0601b88fe85271a04149864387ca3aca2bec3190af9189e32184068b6b1594570847686d715945668476861f23943b5429386d6233446e8721061e1b7c14986270b6a3bca0b0c8e502c11dd647287748ef723941b5877a8c67233446e86328f1f2374466878e862b239418a46e191ca1b8233cc36b0cf10b3646e88cd0e420b32316c8cd11ba18b232fc36b0cbd104e1b58412861b0dac46688dd0e420c3231dc8cd11ba18ea315c8cd11ba18aa3e5c8cd0f95) (q (ReplayFast.packedGroup 6 0x2cf43f385bc83c3078412f465988222544772463b8fb60312174cb3111f60ba22fdcb4710da095410b4541817a084227dc24709f90fce4ad8130877b21c42ed43ab84e208421cec0f70fb10e16595841b00b621cc28986b30bb60354594826f121602bc44389fb0f910a3659c8f4307d21ca20dbc5370855037639a847c811b1d4c27640138d6603543608b2b1652373c44e8cc30836004c2bd843b00b602340f88513070a0bdc06e84450baa27ec4c688d902ea05fc7b18a011662272c2fa81931e823364090864716561d6451089791b4a06746cf8db10e061c6c72f84d91de2002c326830700b63e3c18d8849112a02a413781cb036e097c06d8d5b1ada000c1ae80790cb223ac15288f30bce35244988a830c7639a4798830d11423a14474865f073a02d44ca828d0eca20b449484fd109621921cec3fb068e3acc1de8778870b02343608b2b00262ca438f85b90b76144c02d841b10d622742bd843b1f1e277479885e101b20e7428981f11656016c20d8b31139617841658f4101b22ca46e78cd90242330c3238759144225e46d2819d1b3e36c4381871b1cbe136477885b90b7621ac005864d060e15ec21d8541111606b402680351a920a943c788f3126239a474286570f46179c2f584fb0e023d8c22d84f106b63d4c13883f306960eac1c28ec9112236444da85fa873b27ec45384fb08b613c44ae8347073a0edc424814114321f5a453c513002610ec59886c11656227402d841b011a1c7c4e585e101b227ec2bd84e90a2607c4595805b083617842dc85bb10d610ec269875309e211b42f3895d054a0d1c01a83b70632229c424817f06352866138834a93f706b44fd47a38ea613a238fc89d083610ec02d85130c8603642f046d5816e03040eb45f58bea2cc21c4c1930f460a7a1bcc873018909c6125824704bd004e3608b2b00b602340f88513166e09c449c837906e62e9c20d8a1905ee0bd422285d51662114c13c81ab00262a0c4e58389138217dc2f3861114021b1450e86b505921b5419c804306ba1c7a138cb370d822cac02d808d03e2144c13885bb176616e450c82f7088a2cc454189cb0bee286c594841b113a175413c86f501aa15cc1ad833905920b2c50e8b3894433524312435b9656016c1ad83571235286659b89dd8a261b04595805b083617841658b39111e2cc454181f10d721bd450e49799656016c13389788863051421849239ec616aa40ec92316911be60c3869884e32cdc3608b2b03e209c422a86f90baa2cc44e58a1b113a2ca237cc1f104e211042238b39166e2cc43608b2b00b6144c37c841b111e207435c869484e32cdc0f88a2104e2209450d4271944202341578b370d822cac2cd8b390d72106c289805b03e22cc44ee85e101b228641388642944302341578b3703e2144c51082f7088a2cc4541859b07122ce435c86f494432ca43608b2b00b6106c44e8a20944720b45f5882e9443144c32180d90bc1287e04b8112943b1b1c36289bc8bdb2cdc39b8a630bd9286e17b86d294332cc424c86d2926f238c27e4077812e01da447c2c90bc11d8659c859b0ec51be659b8b3115061ae437acb3117ea24dc09d849905d117660fb859f068d10662cb8418888b07e40fd85d487131bd459889cb03e20e242b486510aca2cdc45f86b70df2111439b85d9111e1d8430f410b84b221e4085438987120de4257471f8d86097a312c5d712c61c7c48243638b3e1892046c935011a111c21d8b3913722cda046ca19126a1b04595808d0ed214dc02d851301aa216c50d82f71662272c4e0840314021f24133836294372cc43608b2b0a26016c04685370eda0354362842907c21d4c34a800103e2272c24c85e7054a00d45074a1996521aca3e4cb2b01421f2250bc9cb142b12644014a09965621ac3e4408d811a2cc2454cb3702ee13f4061847c811b1b0459589351396023417b89c1080622a4137826706c522a64e58935011a0bdc4e084030d821acc5948b2b00b6242c05a80d505a2144c44e89790baa06ac47081d3014222a24c6c1ab03f2063446c43638d662ca45958513113a17540d581f911c21acc59480d51656016c49a89b9166e280446c819302fe0d8c18d80b51091238659c859b002522a6500831a811b1acc59486c11656227420d808d00b6144c2f080d90c8521ae06f80f9068506fe595813f10d5023659887e70d662ca436286c701aa156429a85430aae1b04595805b126a144c4e588a904de099c2ed825910e6282457a806b166e0234595826704de144c04b813f096608642e4812f08da1194126880309f620cc24c81bf0e961c22046c03911c20bdc27085d510060244046898d14021f6405a822b0236119412f83490e12044c3a6812a941f2cac44e825b007204fc054884893eb27d459c4a098d662ca42ac85350a86155c3608b2b113a0f4c01c85d511c10f4e1e98097027e02a403e80ce91c31acc59486c11656227420d88a904ce09bc2ac853500b600e447082d3167123863f386c50d8e144c1918af30bc2037c3598b290d8e035416480d90ece096c34a81ad0e962174026883311c20b7a454c6b31652035436088a89403037c07c833893eb061c255870880d71f9c34e806a846f08dc4fc48a98a8616e42dd8b2b00b6144c16b841b113a225448587ed016a00e445485d50836016c28981d313e9) (ReplayFast.packedGroup 6 0x17d449482c906720d6c136841883b7111c2198b3d166e24d43f381da81471b1c59883ff01450dae032814f126a18ec20186c11656016c3598b290d8e1b1406a8b3113960bd417b80130a262ce40c587e70a620b2c0ed832506d61acc59486c11656035406880af0dfa04fc0a18145026214a4136877886d7175413c8175031a1a543b188c10b4e16842fa856306d613d42574191815e17520c5cb3908061b04595805b0d8e1b1459889cb166e1c7c56688cf15061a7436c86950316201c2fa8635043e0984164827b067206c40c384bd0939053e03286c11656016c3598b290d8e035459889cb05e60bd417b80130a262cf444584fb0c76100c0c883ff0af619444d184d10b7616e413c8175103e1a5450e82b9090213f416485f5029e12be1ad833887ff019400982f50d8e1b0459586b3165213ec31d840305e6222c02d86c51662272c17b8513166e1ad44678a830db217b42fa89a304f206ac34a8a1d059e0b24130833904f61b0c0d8419180ca004c17a86c116561acc5948531167901c659c8b2b00b6176c475826f063601c4160858f0b2a12bc19c4135827e0c6c0d882c1067102b659c8b2b00b6144c0c8813505f2099c1ff859d103204fc48580ad04bd14c628988e1134513ee09d8279134501c65958b3900e20b440a0831b016f14a416084a0815b02b44fd80b6898b05dc25584788987106c16941db967a2b340ed40658d822cac36386c500b6019459e89350fce0f0459c841b05a512be1a887d68787247c40e40f3846e01da075c0eb01e605dc10843598f820d3c12241db8d3a12d2032c06516521aca032c0650faa2cc403287e30fce0f0c2bd86c10fd2144c4e584b903b624e44e080d50d2a23041ac85bb0b72100c2bd8b2b00b6010c2fa848503620d6c0bb84fa86b310ec2b441db80ca1fa43f383c30af6278459c86c1087612bc2dd83470fca1f8c595841b00b60f0c009851301aa1b1c34a813b11820d64447886d057e0f1c26141b782ea13f20d8c35d0e7101962fe80d500ca24e43608b2b00b622841e1843b0026144c0d8876d036e16ec2988b310d8a285c2f080e1076e130a0d8c4c503b621cc3608b2b00b606c4360841b165506c61f988eb023615240d845fd96521aca2a4c05b0a260382262c065035a06ac18c406580ca2cc2139cb2b0636097c052841c83632cac02d8513110e1f22032c0d5098a076c3608b2b078621cc02d88a10876004c28985fd0c4a221c0328513078610ec26288a10d8215ec5958549016a17f43d186c51396016c009876d036e1afc24c81b104e501962ed88eb04de050c0a287c901420c9c15f834300ca04242c885970ef31cd423d41b1918206c441c4625878610ec45086c10af62cac262854900b6144c1e585e08bfb0f0c3608b2b0876004c0d681ab13451526595805b0786004c289890b04da038426144c58d82106c595442b82ee11dc23c84c50e69076e2a485130856076c3608b2b00b60edc2f0454988561b0459583c30af6016c450843b0026144c485826d01aa0384261442b8d82106c59541db83b60352047c08f04b509ce21d827312f216e42dd857b1656016c4d18297141e1de440f88d90ae6265427881930fae262c41541db80260f0c21d88a10d822cac02d857b03b610ac2dd851301c2130c2dc8409048a178473b895d19b20484323819d001636446ce864d1b9e3bc47988f631cbe352418186251b3236cc2a4871b09b23a0c32b83cb1d9225e416980a9078e36947a08dad1b8624c473487831cfe197c3bc804d124a097c0bb8479016e131406184fd04ca15642818f8f0bf91de61398a0f052e0d1a261cb2b121604bc132814502820c6c0bb847708f2130c39a442b8a26257421583c281c3038420441db8d82106c59540b7818202dc0ed44c3898a053c0a684c306361de412f495d87861b04595843b002606b40d589a292b70c8c42e495190b2284c250492988ba053c27e408f91160ea404748fb82ee092410848f3942617ba475cb2b00b6256c16840e181c21782455c2c10945228645583c3114210ec28986c50d8e1ad4274845f0c3d22ae359899316522cac00983c3087606ac0d689a291430f0c21d80130a2622843a984e9035a06ac3598b291326268c59548a19662264c45048a7859217821c4c26f0711228646789cb05d22cac02d851308360d6444782cb0ece2ce435c869491231ae459c483981a600d2347c0970d1d20965418b308deb24d44dc46c988261982295c26d05dd0f0e59b8b311506233c28986c11656016c20d8359111e0b2c59c86b90dea28721acc05b08361782122cdb91b76093c3b5824506aa0d62051cb3d166e233c29586c90146280c51f8767078518ee17b882513810b6e12c863a843b2cc44678acd05b60874308869d100d1b6636c8b308e53222c4c446a795c220e2336c6a71985004e28981f100262cf439482f7166224d44e586b30c1a27042fa8b2901aa1b1c3628b2b0806016c50087e7078219b459c8b37059610cc392833906360d74455884890e32cf43ef832c90732cdc541883881fb040407e486d9662272c54182e913791f6e59e87df15a627c203bc51b00ee097a187cf41061d1de604b80ce81fb03f4108466d967a2b34336472980262cf44c987290aea284c50886948e532cac20d805b05a62ce238fcb3715061cc4506837e8b7b))) (q (q (ReplayFast.packedGroup 6 0x1bcc253847c890b221c06288fe809300dc02484d309a220e20adc7df02b50af6434848500a2015c12f82bd04b50f7659786b2852b0a541ef8396837f099c0df429583e20a9c374873282e700dc3f94015965e135459783dd0ed2169c2848173002a155c29a85430ef20a5404e8b2f07c602a42c1839107b62cc40f882c90fce203c37f429580720ea414a44d596521aca14ac5590a8614d404e80bb0ef2179c2ab829509aa1e041ef877f072204a406f80f9067d0a563bc85590bce02742ab85350a8616e42dd8bb30fda00e412d87950ee2050459780b501660dd459c888711fe223412c87d9063622b417182c305291dc63bf87708f2b2cbc168802511fe1acc45e4781863600e412f825b006e044c12c88fe81772cbc3b480bb104e096443982168eff0f7c1c880df07b51de620d8b328ee30c6c05d888711fe09644d44739965e1aca393c095017218a21eec509002a0f7459680190072156459786b301aa2ca42f389fb04b6012c17a8b3287bb00540b985090b4e2cb42ab85350ab22cbc2dc85bb07ba09945af86b301aa2ca404e85e713f61c9c596832b022e141c20c472787222ccc20d8513097a1064378ca0104bd0f765968b330836144c02d83dd026202a405789fb0baa014a098cb3300b604c406a46d986361b622d3cb2f0d8114265978b2b0d8105ce59787e70a122ccc3938b3104b2156459788730a6a1d143ec8bb31666004c5968621165605ac0b9817b0de20e142ab85431396126450b876701aa270439c82c9139612644e08b2b16662b3459b8175130213e42c0828107be17542d34739958225f427c83810a3d1c9e5d98b2f002623fc596451f8e260caa284cb2f0d66035436086c50d2a1afc2f7850910e60acc41085da8a1317bc13c8b2b1652005429a85430ab22cbc2dc85bb1766227412d850904b2176c4468b2d10ba27ec02a8b390a1a0e22284cb311652027410b87d90bde064c595871f01e20c6c089810f006e101412f82710486237442e8b470a122cb2078c5ef0326237442e86bb165a03c434c40158002150c5d9851f154e005406c8b2f0d8a1a5435f86bb0bdd00565d98015002e2ccc008857c8dff237434887f68a3f2ecc28f8b33002e004400a857c870b14d42ac8b2f126a2ac44a5894d156a2cd435f86b316520e1437f88730e8a03140bc88dd0ab51bfe55a894b129a0e1459786bf111a176a28fc1f10542147c374c825166d0ef61508476870b2cbc55a894b129a1afc3598b29126a2cd4596809d1282155c29a85430ab22ccc2898385165e1b021c2cb2b00b6106c2f385830072175435385e1058a0ea41c289fb04b61f24026826f077a097a0afc935166a0a9c0af46d996560ea412d805502311b0e05881d68d4f27fc1cb80ff01ce21a214ac295069118f626681d68c4b250440844a7880a129a2d3cb390a922ccc59c82cb0b4d1836567869d158117fe37f8b2a8bfb2cac09f89d28bdb02bc04945c58ab2179c1f185c48bcf02bc04945c58072096a2e1cb330836217a2dac587167116ce3f9825e8b4f2ccc59c887d0a160b4c12f803d1009167627b850b0a2617fc3a48b2c815b2a04056436b8b3e1f82154c36b122e0aa22cccd991b661c0a2c1c01f003202a419583d480df01bc03a839080f7020c03d83908ad30f8c054813f019d152616588a48757160c1d543d985fa191c6b189631b3616cc1ec80a286ff0dfc59845318b561dc227dcb3d126a12d2262c62b139112f6595813f123912be5958cd90eb21f2a231cb3b08661434275433f96660ce45d0833e83c335b46b785d3165a1c9c0f04453967a1f9c3f84419812a02e40eb43ff8fce1772170cb2916560ea4344825908361f9c47541db967a2bc444f415f8f520f7c1cb414f86560e5a09accc316522cac66c87590b6102b64e6815e814b1fa442240a385fa191c6b189630c62118c4b28d910c560b8447e863c80e3185c3ca40659662053c009844110e210ec22381351671004e0a7807103b601c40a780ad0d8a1b1c0c880651662053c43989cb05ee02b41a2860d0faa02944608b2b0d8e1b1403882f305ea004c44589a3014605d4328857b09a2120423b85b514ca1cec541899c83b72cf449a87da83232b4c4e7418b8f021dfc2f341358d4e2cda056c0651266053c43987d5014b1b0405286c11656016c36280d50d7e1a541f982790321029620d8b2a80e301940a7834505ee144c59c81db126a1f7c360863b1656100c0c5805b07fe01943608b2b1672144c20c806505e62cc417b81db01aa053c1a289350c76100c36080ad15ea27ac4f386c50d8e01ac595805b0a26062c3ef8b390b8a21cc4e58013131a15ec2ea84c500e2216c35f88c10bea0dac09a89d1106101c63608b2b00b6035459c851307e623ac03880a50dfa13d42cc441991c210621ffc5c30b4e27d43b184e30d4a0ffa20cc59b059616042ea41db83b62cf21ffc5d5063603421b5c6e912320aa20edc0651662272c17b81db068a183459582f5002614c20edcb3900ca144c49588e10b360b2c2ea858116561b020a7c6c50d8e053c22081db167215d403286b316521b0459582f5113a114a0a7c0650d822cac02d86b316521b1c36280d51662272c17982f505ee004c289814f126a18ec201836b0646028c3f386f50aea240444589a3141e09e40ba881f0d2a0ae423c84f50c0e) (ReplayFast.packedGroup 6 0x2ca40308b330baa144c35385130baa2ca459783850aae14d42ac8bb3110e23fc242869104b203540bc80150176085c3628aa30d3a0c6c4e78b370d122ce421b825b13f600dc274825f08da01ea049c0810ae215bc0978601100502060bc801502ea1a7459b4075965e2ca4359406381320d12030c111165d01260248061165e2ccc2ea8b3300b61b1c362832309862ce2024c04900c5015604e8344809301240bc80dd0a6a15645d9809303d62acc02a8b2f013a0d1202ac0550022049a02ac25b00aa120c5978b330baa144c070807516521aca03ac179165e0de406581c1165e09bc2ed89ab13661a54104818a809305e406e83850aae14d42a18b2f0b7216ec5d986c70d66035436086c51652018c04981c106461a5424c80011382096c02a80d7013a2ce459b86010f8e0124066808100ea04ba066cb3904be14a437c4063965e1acc59486c50d821b1c0bc80dd0aae14d42a185590b7216ec5d987310e761a74066869501e200044fd815b00c504760098b3281bb106c59940d782ce0594132883a819b03043988b31165e1a54170863480c7085436386c500c61a52049c0c102f214d45d981eb166617540938b33165e019459b80f1018205e42ab85350ab22ecc06e83851662120c599805b0a262cbc0328b3701e203040bc85570a6a150c2ac85b90b762ecc39780931666016c2898b2f00ca09941f880a1019a078c06b812d054e097c0918b3308360472091c0a9019d024e091840b0d8a1a542748b29093213c420d8093053a219a091cb33165e019409682a702622ccc289805b014202a412f80530246012a098c41b0261037610a88cd01ba2ccc06a840b0096016459481010d9904b6599839108360472093cb33087e2cda078cb2f013a0d12065c3a904b601543e440c1965e018459586c080c30f74594809d00c1024e23c8397071e053415c406180c2133426884d3165e1b1406a83851662032c3ef84830ab214d400a83dd16520de404984a7165a155c2dc85bb17662ccc009805b052a030434a8499083617843e484090592099430381f1025a11e40a6812681832cbc3b685ef0712176a030c0d5165e032c3ef84830ab214d400a83dd16520de40498b37094e2cb45d9847708fa0a9c15080f10d362ccc289805b02a21db42f785db032609bc1c481d113f603040304151894e2cb459985131662155c29a80f10c0226bc5978559002a0f74594837901262cdc5d98477054207c41c286950c0e0b2459985c505ea1512030c06104e503c659785590a6a00541ee8b2906f2024c5d9847703e211f406a838501961f7c24184a7165a155c2a185b90b762ccc289805b02a21db42f785db032609bc1c481d109c203040788a0882a32ccc36280d516621a5424c8607100617d4164833f06b60a240a68457167104765968b330262016c03a80528223019459940dd818602fc058863d08f9032e59780d50a6a00542ac80cb07ba2ca427e837901262cdc2538b2d0b7216ec5d9811d05a203740a881e908ee0df41508111006e1712168c01507ba2ca42538b2d023a14d42ac80cb119a13f4597837901262cdc2ab85bb17660b440a0814501ee0e64153825f04e21cd445442d196622cbc29a801507ba2ca4362855701e2129c596811d00721b0406a8385077a1db435f8499025a181c0ad82e105a10ef62538b2d165e1b0406a85590a6a00541ee8b2906f203c43f388eb16650ae62028b4683d72cdc26983bd13f507a6278811682a32cdc237847908fa0a9c26984cd04be02fc36140dd82a22cdc0a0814508de0372096c1f105720e5a08ecb2f0d8203542ac8535027e15c409780f188362cca049cb31094e2cb41ee8b29070a155c29a8b2f01e21db4049813f0ad2020c0398601090603543628a15025d024e59780f10eda1dbc5988a83094e2cb400a83850a6a150c2ac8bb309aa2cbc078876d0ede2cc454184a7165a0e142a18bb301262b3c362869513361d5c4618635095a2ce2049cb2f0d8a14d400a8559019600e459780f10eda1dbc29b8b311506129c59683dd16520e142ab85430b7216ec5d986bf0932000431a83a902b6024c59786c0812707a4170812d023a19dc4018a1701260e4c08887c704b6054408f82a5006e2d1c3c8825f0a0e07ac36141e983d2018a26ac215159e266c59c86c50d2a1d5c4618635095b28e416484ad09bd120e59786c085c3056c2a18559165e2ecc14ec2c91666144c2f085d501261604115881a83d32cb433b88030c021f1c0a8811f168e141c19380a11012097a031c635059200041d48b2d05a207a4011806316720b8c26f41e985a2050459687c904e2141c3eb415b80b62cca078cb2f0fce0f745948b2f13de176c06a826f01e204fc2b48073083a2cca078c5db04de2cbc36280d513de2cc454187930c22129c59683dd165200541c285570a6a150c2ac85b90b762ecc01c815b04de1b1454187930c220a943cc80f1165a0b8405f80b1053a18a2078c26f0d8a2cb434a884d03261ae407886bb16721a6424180c304be013c0f4415b842a2b3c0ad85ed15ea20844cd85e5109a2ce43ab80010a1a1d7439286d885c318d416480011652018c59c84df05c60b8459940638c6a0b24461800102f6189459984f900b6106c3d78063067d07a60f481d0894f0f7459480150a6a15642424049966e2ca412d80370092)) (q (ReplayFast.packedGroup 6 0x15c194400996723d0457986f50e9a074c19189cf001206ec59b8f31016a083456284f7151a39dc3078d4911022cc472f865f0b62187c47c866b129219243758679132e1e1475f86630c163b5c055805d1dd209dc19e8f4b0cea106c2fe8701027222141e18147062225dc13f425396762cbc26a8b290ab2157c2ae853d0fd20bdc0fb8253165a170c44586c10d8a2cac02b8769110e23fc12c8b3109320ca43608b2b0d8a2cb44468b35013a2ce4579858706c6284c0bc820d042213dc1af824d04921a9c01485b28b8700045978253165a07ec0fc8b3b0d2a004459a8653087e2cda129c2f70ab215740fd83451676144c4c98b2b058a170a128c63f047f09d43e8894684632cf42bd89e0800f094c128823f04621ed444080068caf166c1e74643965e1aca31ec1930e9a0b7616e8760832324d40c8463386462cf22f2cb2f0bca156a318cb390b5e1d8a197c747065d187e76e899f1dbd14d61b385348c1f39dc30746118b9a397c26c460f8dee3a0c3c1460186c20f022f7cb33058a0bcc2f045ed965a35642e985a68bcf166438d45839256251459a857f0ac1099e13385828ac315845d9834681bb037431c45698ad222ba2efc03d04bd176666c8b2b16521d6431945d192821ea445c45cd8cae39dc74145bd80b6144c2f04299966a0a642de45c584b60c6449744859676144c2424111883602cc162811089bf0bf431842c386360b8c16184de8b7b008c00e814f1669169e6b189628b47373c38d4583906e261a2bec1f71b9e250a2b9c6a9198515c63608b2e842f027410b89a90b99076e50181da8ad326543d4854b10a9155e4148b368a872ce428c88e08a7f36c46e3447d8fa211f21f6c9cd138a0fb229ac59b104514864ca85dc8a231444596451f80a20ce2288c519053d11b612e849908d91426439874511250a26191828886db15ec1b644fb82ea1ec2171c2e3096212dc3eb44f984e213e41388241083913e620e824304bd13563598b2e898b2cd42bc86cc82b72cd404c815a8987076c59c44ad965e1b02253c175002e222c2bd8218894b2ce428584470c3d0c862cd8320837720cc0dd882a892b3d0424a8f42892f06341b743a187422cca242cb3b0baa10a2241c1f709f911f638b872103c111e64c787d68383124400181c088eb1a7429f446d8ff6030222bc32303b5114e3ec88d288a3166c1b3875c886f15942bc85bc8857013c08c441d8a0e14445a344158a3e0e4a204cb3308360b2c43043ff967210cc3a1412d9d7a3b5c33380ab0cde04b4370428995e20a245f485dc87e310441f1c3e51dc903a666180e919810f7659d82f50f4d045607d811508e90f6e1b08b3c87b32ce41658686842b0b24165821502d5037617e80dc87a7142c59d43bd888210ec2238b3716722b3449a8181165d0ec60098520873306746a482a2870b1fac4a842bd857a2cca1bec42b166d028e26280a286f3168c1ec436382d2256a00ac5a300290d6e0328b3a86931ca459e43458c862cea199c36316790c2e49a830a82cb059459a40938fde024a0dfc1bf1655030650280c08653130c599431f8bb22cf218ac57316790b86228898c85a324b448642bb91ce2cd203ac77300e90ae604c8568856f20d4419429d8806229a14ac84b13d105ae0b587668383070476e42898ba22cf213ac01d00320782139c023003e078210ecb371e620c5210aca11167100f61a0803d0bc107ae1ff8b3c83d32b5c56d8b4883c7222c22941d1967212845c1849c83833b7c38682ba83171f7c56785de82cb026c0adc3e30725054659e89410b7a2ff43d0414d959a13ea09bc33304b504c676b8667015619bc32081c90c4e16ac096cf5b1e960cf413b83e51dd1049e3988328824715942bf85de8223005c00883190b3e0f3a078c777165d03766ac8b2d1a92174c49e40d790ee125a066c43b088e224459b40cb93f620e412d40c191860ada05bcb2b028a105409b4013965e004c59586c081271db4479408194062cda009cb2f0fce004a03dc5bf1d69018e59c80b704bd00e626884cd10d1004e599841b165e004c59687690d662ca42ab85350a86156403d80630bb6096401c8019003e008409f80a900fa025c1e9807707b6033c16588e315ea16d201ccb2f00262cb43b4807b0bb60964362806301aa1a443598b29113a188459983850aae14d42a18559176600e42ea80c10102032c00d87d901261d1428d80f3166a13f459b80950dea1d8a065cb330836097c18d805105a604e41ba8b388183096444e841b0182106c05982f907620f6c16582bf1672146c07984a5042e23b459b40c18126030416582c5057e2ce412d831b06ea06ca060c41b0c1e0f6c05a837511ea0d22049c2590fb21d1459a809301772ce4165887c81271e7c37a824913f22cda040cb330baa106c15f80fb01fe09d42be407b965e004c4468b2c80eb1fbc18f4063965e1f7c349401587b224c2009cb2f1766005459a80131665018659a8b3113962cdc5668a8311ce248410e40498f4a078200acb31002a156459786b30bce2ca200acb2f002a00e403a813f0d8e035436086c50092020459787df03560e142ac8bb302de180c2f98b3903261a9419189cf01821fe4419882f04de02d420e8b32809309e424c8b2f0072018c1c285570a6a15640494015965e005404e8344802b155c29a80490e72) (ReplayFast.packedGroup 6 0x2caa17ece9b120d0bbe74d899685db3a6c32f42d98dee173216bc6f71d090b4626c85cc857b136474242b39b8a0bb214ecdc512610a561cc8d9c85130e646cf400b8732002a0cec19d1b390a060ce8d9e84d7067400542638f1e18da126c78f0c7109263c78d9a84770bf42eb423785fa191a090c1210bad08d60d785da84670a2459e42298b062cf2110c4571679028e1bc80a282ff06ac0bf421f8d662cba0edc1db167905360a68b3c843b0964284418b83162cf210bc1f309f5082e4628b3c83ff2cf42cf81ff06e61582103c561167907d600784a6818323e449f80c082e319b466c415b9b9e0e646d2815b12d20ab4510817083a719340e941ed8e360ab20e9c5e7055905c60b8871a832b048432341819b4a171c29f417b8faa05b43b6872f06c505c66cf8db10e05059e1cc8d9100163674326415b9b4a002c327864d0b8e36446ce41558f2e0bfa09ec62b0619049679886630156055410e410f9652236c08741158e9210ba07bc1f7046d03be2de8b32800f222400340cd863603bc1ce404b80961b04595404b80962cea05bc0c309f9014e0298b348097012c3598b2880a70f7c302404b8026012c34a8279024a2274599805300b6144c2f7825b019a0f72029c0b7166a012c34a8279113a2ccc2ea874b024a02742bf86c50d8e0c8c1b387e715e62cb444686cb0dd605e407b81f70a9a00242ed882b0b0e096440087c304221e343c5859d049a0924029811481ef02dc59a86c700961a543a586c506461f9c59686eb02f21b2c2bf831081c30924419405383620af2025c125016e2cd406a809d113a15fc36286c706461acc3608b3106ce1f9c579817b0002252c47c81810eb62ccc0ad80d515e602dc5988b350d821b143638323024a2ccc47c894b000222742bf83670d3610144e081ed097a27ec02d85130096035457980b700262cd436086c50d8e0c8c0928b3303da144c02d8001113a27ec25e840d080a252c0c0809d0afe0d9c3f385470a9a16442cb891b02ce014c599805b01aa1b0416b8b35013a1b14363832306ea161c09787ff0dfa03dc22982171402238a029c0530dfa03dc0fa860d166e1cd436885d502fe1bc440f40539666144c02d82d71092225405a83c704de20ac19f8193027a075a025c19502e21574445844500a6012c070829d04ca09b412f86b10c0e07c41be4171802615b41d88455166e175414e86ee82b71374245815b07be189430382c906d605c459989fb00b6144c19f85e10baa11140bf825f063601140864171965a0dd4446874d0b0e074c14081bb0ffe15342fc868d0b521da4172831d1106017416c85d50272000c18d88e302e213f20facb3508a61f6437841ed96622cd447c894b0d362704191875b03021f9c596888d0e9a06542cd859f0b0e074c0dd87ff045226142fc868b0d1a17042b385a913ee1da417281f5063a2a3c16c81a70c5e17d411988c30cb90656599894b030223e40008367032a1d34446837516661f9c0fb888b088a161c0e981bb00ae0ca419b87ff045226142fc85ff03da1a2c47f82490a3a081c427419587622cdc06084670ddd049620d8b32822b2cc42f185cb03e2205205bc01301aa08d449a86c70d8a273c2b28323022a1b045988221077a272c05b87e715e62ccc20d8065165a0dd42c3888d0e9a1da40dd819501261cfc0bc820b001213f41268249024a0b9413088830006121a105cb3300ca2cb43b48b3104162cb43a6888d078a06d436d420b84c223242fa820b0a4e087c2ce83eb100906560328b2d0ed21b1436383230d2a126410a872b047504961248195000a049414a423b85ca220a11ac221113a2cc44e580b70fce2bcc17b8b3300ca17542228b2d0dea1b143638935139e045413c8587111a1d343b48b37064609742b281bb02ea230439584fd0bea211c39142218d662ca20c8c67f0f55045636286c7032102de05b8a1114261a5205bc935016e15940c040b7816e10ec37a8b36816f07dc059859f00262bcc06a856d06e20dcc360830b0d660acc59b8b29046e0f8c596874d1666106c13184f708b62cc406a86b316521b0417c830b166e2bcc15986c50b3e004c13c81750d2a126424182d1042a088411d82350a360f4405b82ef0e6a0452131cb3308360be4596888d166e08dc211825f04c601741c5426396660afc20d8b3701661dd409c833f04c609ac110814501f2042407f834b08f5116e599841b04b6175402b85fd067604e21a5c34b0e69108e2fe805d07150b5e595805b05ad0f8e4bc8b32878b1aac27684e509ee06920bfc17102fe11542f943c393da27021c2cb290042007c18d83c4829f2cd41b3814e86bf1d4c2fb432f9d6a2cd433f83e2819314dc273403f807e0322188c32f013a0314422427f9082094e3d48b3c841b15fc0cfc5610026111c2b64147921239dc3244137813a1f62023c4230a2e0bba004c4d519860bf4323819d00162ca459786c116561d6466c8a211b3e19340fb8da51b621c0c6e7871b060e26bc4d986c5033e035412989351ec62cec77887e905ee01945968d590bb222343b4888711fe174c2be886f10f61bdc2e68009165e1b045958b3b05ee051c59786c11656094c59d8065165a156417b850b008e23fc3b4888d03f607e42af854d0aba1d1c3298b3706520b2c20d8057026e220c22d87850709051e34a80011116))))) (q (q (q (ReplayFast.packedGroup 6 0x3e3c7b180311d6601540b98e5f134a24942d682ef075a3d040988ebf02aa0e12018c1ad165a049c597833b0fd201c41ea81f71ec62234078834b1f1e1d34778802d10f22ca4014802f165609642618cd91b9e352415185ed05020ddc38d8d59001619341838381042a0b6473582d709b236447988b37006206ec5968b2f06963e3c6d2887916521d646618dcf1a920a8c2f6828106ee1c6c6ac800b0c9a0c1c1c0821505b239ac16b84d90ba6006c3cb8925059a0bf418741bb81b609a44d884f70e8200ec33180ab078e3bc457d81bb061d0f1e764877a837706ec44242699ec63bc4134433b9de22cbc0168879165200a401783d5165609646e781ad165a352415185ed05020ddc38d8d59001619341838381042a0b6473582d709b22cdc038857b024e10ec018834b1f1e082c2dd85b909a6136c4548f6306163acc134430b96520d9c344831508f109a65958011001e00341d683cb061500b632181ad165a01c459b812707aa0294595857b08762cbc017802d006209a4594833b076216442cb834b108a08e43f1820b0d8a24cc2dc84d309b6285c454847902720f1c2f0433b9d662ca403881ad165a0f540528b2b1b9e352415185ed05020ddc38d8d59001619341838381042a0b6473582d709b22cdc2bd812708762cbc017802d006200440078269001a3bc41a5884504721f8c7c7820b0d8a24cc26984db142e22a47b185fd067604e41d683ca88f32cdc18d87d7054e12fc23d43cb8a8a0f2c48a43d5835a221c596430f8022003c0068949075a0c3a1c2ce7701b6243c72f40f38af603ca1c0c9b70aa633621bbc599110e3642172c77d05f908562e989590ba6373c4438214847b08f445942159b2211220c8c191082104b62e98dcf1a92221c09a412796720044007800d13260eb4595410b8b2a163c5a34071835a2cb459e810b11fd017e541805f05ca01c4130410b965e2cf43f381ad165a00c4096810b167a18845958011001e09a40068b31075a151459c82c90c6a049a085c029005e09645978879167a06b45968621165604b40188011001e09a40068b3308f21d14598810b09ae3ad449a837707020e141d68545042a106c59c87f706ea284c29083d489af2cbc43c84791de221cc0d68b2d0c42135c6e78d911a920a8c2f68d990ba6356466184df08920a042cc871b026a39ac16b8e771cfe0bbc79881d305b213647c68011001e09a40068ebd1dae199c05583851d920f947b1877a870b2cbc3108b2b075a2ce41c244d79b9e2cbc4398d91035a352415185ed1b322cb42e98d5910f2330c26f84490c4204d473589a4899f3cc459b81910cfe10447758f3512e1130e594813f143d11e60d68011001e09a40068f631a9235645978dcf165a174c4398d9110f2330c3108135054617b46cc84df08920a042cc871b1cd60b5c0e982d909b22cac1d68eb308f22cd21c2c6c50441076e2208433098504b66e78d49054606b42f68281165e21cc6c885990e36074c6cc8b2d0ba6356443c8cc309be112416c8621026a39ac16b84d9005e00a4008800f04d2135c26784db1ec6146c5978b3d0c422cac43c8b2904b23e343a28689070a042c5988143081a076c597887916523bc420686211656050c0a08b311f1a23e4599850b0a0a143c59c8f410ebe16140938b371e62249409641db8a3a2ccc28585050a1e2ce40938a0303b6252c31a85dd0cee0b244ca811706ea0f4228ec141166e16244928b331e622cdc778840d0a1614142878f410259146e59a8b330a162ce459e8935165e1b141e0447f8b7e3b24768447996722cbc7c6847904421b1223ccef112290e1e44d8334825b11e4096847f070e3ad2093cb3d024e1fda28bc09d0e3904b672f85ad11d20bf4096447588ea2cf2231cb390a1a0ffa1d6cb330a160eb222ec1811b22166215ece6905790f5e1e88ba707ad0fee5128a290bed0ec61b3843b07620fea161c2c316710f860c6860308ba1a620fec75308c505be00781fd02dd0cbe73585ac86430c64190419183220cba1b2c36906c9032659d83e117660322284c0c30a8106be3568b3c81e306bc0788b2c89f7166c2a444ed90c62cc206dc0db1665136626c82ec89cf0b2c2d2841b1169139623e895689bb0bf426cce771cfd135624c872b04b906260c484a289171c6c44b41d1965e2ce4165843303a2122c294850b07b21874595841b007a2cac17986b313fa2ca2253c04511dd122e2458b2f0d81122e59c84330b4a2cac20d8763165e08b4243c6b301aa1fb4594438990620e24511448395062cc2233c7730a49116e59e81f7041510ae5958141085508ee11d8963120a214426f44578faa1fd2229c63f03c2255a224c97f11660a74217c23d06f9108e6a4812082c30c242a8816086f7352412642c788920b1c1bd41d19672142c0e844179666175420443eb965a1abc0eb43e38aca0aea1efc59b05961602106c3670b36222c10643c5967a166c20b43bd965e28145038694875b0b2c20d839c873f1c6c308439d9666175429c825a84630c6411842d580b60b521ccc8cf139617da1becda512ad0de6446882a86d72cc430c89d50b950d8e59786c086972cbc0254347873e0eb41a343379b5a2642090c12112c6241442889b6865306542f643119a92174c4ed430d9a9209220e9c64b03a507b613582810c9a06040f6430b88b6) (q (ReplayFast.packedGroup 6 0x121a1a7c6b3165d08a64a08228824f049c59e42c7858e2ce219bc457165d05fe0fc817e84c7092413142178872085a124c23b04910c9e5958141009e0462192cb390a320e0216ac4130cc5011e2ca826d008d0abe4e583c282df02240a88b31011205bc06086b90d290a3e0ea8327032609bc3b2416f966605bc59d8b390a86227420b417b96561d6466c8dcf13bd05be2568b2a82ab36942e3833682a713c428384ea824b2cac5998417015e0b5208ec9e50d650226044836281d311540b74089811213644bc8b3281130d8c074811d0e76022456787df0bd221cc598812502aa1b1423a869d09ba054c2f24125811204742f483c71676124c59540e9811213641578b350fbe17a408e83c7159e03a459d812501122cac2f4811d078e124c59d412582aa26541478b32823b03a4192859b1f1a05ec1578eb509b22cac59a811d02b6373c66c819508460a040c0871b1cbe0b44209875907ca3b243598cc307961efc17e8ef11ec60492192cb2b064a106c5994325864a3e3459b817b01d22cec21984e31e860abc59a83e51d923ad404484d916560474443815b1b9e33640ca8d5b08460a040c0871b1cbe0b44209866107d23cc43ac8da50fbe035435984bd069e336421184bd06a90d3e66181e10f7e39a417e8f631daa352426a89df11d10c965958b3b092605ee04487df0bd205ec1b083250112012a192c3c10d89054e41085da823b115c59d80890026136459582af166a21cc07487df166217a40a98acf0e7604740aa899516660b2c20d805b115e0a3c057834f0d9e105a147cb2b00b6106c28684330e4a138c18d843d07d62cac28684330e4a138c18d82cb0836016c14784a101a2063422f85d509d1054e77882af166a0f947648eb502b6373c66c819508460a040c0871b1cbe0b442098661167602240098f8d01d2136459b8f3107d202ac1a98f430cde3d8c2988f5b1e960cf413b8ee91daa0bf43df8b3308222cdc21e8b2b083610cc28684e309521f3c2d0849702a6134427883a90649104604487df09b20354595841b19b2108c25e835487d703444fd435596561d6466c81e108f6102c661435381121f7c2f48b3b002605ec1b083c10d890d3e13785db0d8a1372192c50d08661c9425e8b2b0596016c192846112360d541a7825e855f2cec0328b32831702bc457411d8026062a074c0e901122ce402540e981121f7c59c817b0bd20d841e086c481132cec59e80e9088e02241b3811d166902260448b3b167a03a4223859b055d022659d8b3d01120d9c59a8065166502265998b3d1676115c2568353166a03a459585b90b76166c16583df0112016c20d850d081217bc1ce84e1031a0faa1a9cb3b00ca2cca187ccc3095d0ac6595875919b20dea074cb33167a2cec0748065024e2cd2074c0e909590586272863e81d3373c72f85c71b4a3524151826b0c9e0c0c66c81210502060438d82d11e822ce47648ef109da141459a8eb507ca104c33080e9166e3cbc28080ab0cde3bc47c78dcf1d9239dc44b8f630a623d6c7a5833d04ee3ba476a89b105ca065c0cc830f0f7d03a672f8d490a0a373c2e38da5054609ac327830319b2048414081810e360b4475a84131d922cd41f28661167a13b47788b2b1f1e13645998e770836225c7b180e90f7e0582074cb3506ce15e40298b2b0eb233644ac83cb04ea09cc0f084c501d212f20b0cb3507ca3ad422b8d5b16561d6466c8f411672373c7648e6905ca39fc76a8ee904ee0c4c0b0841105620d4c66186b28a0b2cec0328b3289db2794359441f883e14aa26ecb3715061db43b7875689b32ca435944d785aa2caa25fc7170fa212fa26acec91d7a1a5c4b543f59dba3b7c261817d07e9125e59c8439092d133e6dd88471b710666011802101b505f60be818509d9065e0cb819909d9130e00c801b01b5062e59e8af303150e661cc8b30897f21fc0f043c78d720f1a0d3cb351d6a0f9433d41a1834e06842f5449396662ce41ef8543082d123606d890e88f725643e587f51ab50e263ea867d107a0e221e1c92b078511e620d87fc86a7257c0a3859306a611f44ef43f7827613521eac1471d79057657d815c8797352412443c786c22b3c4cd438592be0bba1c0c9f500c50dde4e182e485fb39a417e433b891a124c14f430f88fa2562185c95912fd0bf616b84dc84d30c8c2ba41bb967a166c223856a83172cf4501818a82ab2cf40c585630263253434e412783ee0fda038c69b138101562858b3a806324d4560402f965a1edc2db402d966200b459786c0805b33645958dcf035a2cb46a482a30bda0a041bb871b1ab2002c326830701e20e0410a82d9005a3ad42098b2f07aa2cd402a83e500e20d9c59b857b1b22049c21d8f310ba600bc014888d0c860d2c5948cc3025a3e3c18f80530eb239ac4d28da51cbe0b5c75e85ad05fa198c76b8ee9060205541a58f8f16522cdc2bd843b1e621fa438783c50b7616e42698ef11e8222a47b1831b061604c40868255006105562ed825902e61dac7788f6305fe133a018c40503dd00b60d68b2d1ab200b4321812d0c4100b63108b2b165e00b443c8b290eb2330c014802f07aa09642618cd91b9e06b45968d49054617b414083770e363564005864d060e0e0410a82d91cd60b5c26c8d91024e3cc459b80710ba60044007800d1de20cec0fb8da50696) (ReplayFast.packedGroup 6 0x1fc6618d491de200544ef82fd1cd223a475e84d500df157c18b854b07c100e60d681ab06c9000e443815d01122bd459c8b3b166605bc59b87df03b60a14595894110e62cd428380030026227c01c813f00de09bc06a85db0d8a1db435f84990412026420189eb135604bc2fa80b501cd01be595805b0d9e0ea408c403982ba02243ef8af51676000c009889f02de2ccc142887300722cec59c808902ba250459a816f166e10dc59987df0006076c28388871656016c28988730356134c11a83a904de10ac19a4039807209bc2ed86c50eda1afc24c820900de27ac4d585f505522614418406f96561b1413785db0eda126406a8941166a2cdc21b81db00e201bc0a08849079a08ac3b1406f966e144c0374039811205743ef8b3b02de2cdc59a81db16722ccc2838887128210dc595805b0d9e0ea4193803881cf0aa4418409980e21c42037c7250d9900e602d851301422ce42888b37166a0c9412f8335091e181407f8038800702240ae8941166a05bc59b843715ea2ce45998b3b050a2cac3ef8873024a09bc06a823507fa0bdc04c840313d626ac001813f025e02d4037883103e2054a001c16f166e2cec5998b2b00b62ce4044815d12822cd421b80990806039c4398125135627ac3ef826f046a0ff417b81db09e61b142ed86bf15ea080c06a8513050a1c9418d825f025e000c05a81e51062098415488bb06bd054e15485f481cf181416080ff067d02664398b2b02ba04940b78b3716722ccc59d87df04de08d41fe82f70112076c27984f502a609b41328941166a01c40738099072a10040e340e790e62cac0ae812502de2cdc59c8b3316761f7c137823507fa0bdc044894100e2373c3ac8cd90d66330c27288871ab60c343df8e5f1cd23ad40ca82810302055417e81db1a9207f47b18af5040603540ad82d908263bc46d283e91e86144c79880e70992277c4748ebd1cee243c33f846104ee235c7ad85ab03da006c37e819b0382198c24f81b883db0bdc59a8071166e10dc3668725166d071e1fc8b46837302ac79a866f051a0eca0cdc1c7054a0432092c16f166e2ce459d8b2b16662cd40ae8089110e1f7c0ed850700b61b3c1d4812482f7012c119407f965601fc1da83bb09c61c942e740e7967202240ae8941166a05bc59b843715ea35b413a84bf03c214a41c4860501ce06e424e415d895a2cc4599897902ba100c0bd80d5097905ee59e8b3506ce0b0c0b78b3701122bec5958b3300b62cec289815d02f60e2444284bf099239dc3ea8cd9032a1d6459e8ef1166a15e44398eb51e62066c137826d0bb61a4c10f85e902b61db46ad86c513661a54661865b1ec6169c00088df061a104c72f851702aa099c1bb8e69069239fc2dc895f1d7a0f944c2866312060a3c41580ab04ee1abc19e8397079607c40e487d30786292c0f685aa83370b0c0b78b3701122bec5958b3300b62cec289815d02f60e2444284bf099239dc20185c719b206546d2826b0faa1d6459e8ef1166a15e475a8f31121602d44ba819b1ab602841d0829f0b4e070417982810d66397c0c08cc30caa0c3432d81550a0a104c1bb8e690cc639fc055895f1d7a240c13b833d1ec60f2c0e483c30b563d6c46b8f41092a1b3c19d839d00d2081a0f6cf410dc505ee20187d516562ccc02d8b3b02de2cdc59a8873035a06ac07880d507e602bc21f415d81121f5459e816f166e2cd4439815d02f609bc2ed85e90eda1b1424c87fb00e20d9c388417b96660574595813f00b6035408c415d967a2cd41b382c301122bec3ea8da516562ccc59d851319b206543ac816f166e3bc44398eb51e6211d4137826504da08d40ae82030bb6373c44384bf110a1db43b78d5b0ff63d8c2d38e5f050207b40c0871b05a2104c06a821f0d8a1a546618499000211ec4e087bf05fa39a41a484c50006050424882610cc61d6c055817a898b2cf42dc8071110e2cdc59e843b166a15e426284190daa0e0c27881170d3d11d623a80d5085511d659d8b3d110e2cac599805b0a2605bc59b8b350af211d40b78b35166e2cf42bc8b3b16662cac02d808909da2cec06a81ab035a05bc59b8b33166a10fc03484d689db146410344758142014c12f417b88ea3af44748d4902f511d64818277067a0f2c0e483c30b563d6c46b8f4112e602d44244349967a2cdc21d83dd06910a0e23a872d0b560f0c14181c8866b13b401183348a332cac20d83cd1215145e0ca82810f3a1f5423d450f87860722161cb3d166a0d9c59e816f166e2cec5998b39166a143c59c8b2b08120bd4161450f967a2cd42bc81ba8a0f0bcc3a842c38b7216ec595805b1672143421d859b0a86106c21f872505860342282cdcf0f7d13b659b852904be028439384d3070513ae768817d129d13966a4812085e319cc178428385061376339833d07d23d0226ccf3508e9135622f8ed10156115c3378277082a235c0e48f5b09a90bc620a8f5b05e213562d583ea892f358c48244898d063d62184c3090ce1121e1848f4c867b0cf43384475867a3d32230ced71dd5117e76a866488af3b54775426b84d6193a22ac26b0c99002e005864c8873192c32644159f1a1902208cf8d0c890fae7c6862687973e3c32043c79f1e19121e1cf8f0c4d0e0620a8b34851f1224147426984d22cf21b1c5d51675076e21d81da86ab145c59a43538d82))) (q (q (ReplayFast.packedGroup 6 0x1d5c01e806282c72bcc1e98b38816f02f405b409781621c2203ecaf316722bd4165899500fa096447f826f16762cb45958013088e150c1ee80a90836244a03ec0d515e62ce459d8af5094a0e8c22f809700420b2c5558aad132a058c1b3855f0a7601f459a8219033e05e4241846906fd067e0098019166e10d40fa819f0abe0dcc18c84590baa00b4277419f803e0b2c0cf88a50c26002433b416395e62ce457a82cb132a229420d826f165501f629d807d09661b941eb414983ce077a001c003165d047e0a48163023d0b3646b82cc889f26c44a7845286cb2cdc7978715089d0c1617383650609114e19a820308a511d64a9846088c739dc1bb44619cbe051a14fc77d053d0bb6373827711ae0b9c1e181c905da19bc05583350ef90b3617687070599112617682cd859a112222fcb2f0006221c596444d85fa1c64373894f04ee3b44226445796723d0c1f4844e889b127c226442b84c610aa0d2cb2d07be255454781a4889b0c4c4b783090899114e0558277089f19bc46b844d858611321e6c66f079901ee03d83f0879b0ad446b83cd0391113617384498786072221bce770e3110ae38c8ec9085510c6768835f0a0201ba217c3691cbd047e08f8b46885b10b4459442b885606140bd442d9b4a14b20bdcec91d662cd4373845702f62552198c985066110ae75982fd0e3210567598b350dce115c27584fe882726dc11e440181ce356459687cb0801104608485de881702a42b488b68803174c2964267967210cc20d82cb0a1621f413388ae86af0d5c21843fd9672142c24d43f98a160b2c43443f39cea1c621f8cec907ca24ea030cb31166a24d438f849900c10fbe481847f08c10f8612081c683bf077c12f43df965a3b7476f85770c3e14544d389a1151a1ef21e5c3e51d920e1413182770626253c1e5434982aa058432c419785fa0aa4055866f056a07241f582e70692235a0b0c199032e0e240b043d9929e0e2431f43cb9da2127c1e543c185ca19cc19283c103910f2e4b78673056a0f2c0e443cd85ce0faa1e5c3eb078f0b9c18282270e0d0f061f582f11eae089c244435f9da2118413b8313093e0c244b7835e847f22cc11f823c877709dc1dac8d705cd089e1138f3080170e8400543b3852a002a144c28900150e8603f8288872b108c144437d889e14d211ec30b047a0df414e43898332130c3b5433b8dce080c2df833a869309dc373845702aa0d221b4c32f07a90a3e147889905650d961f48f410e0d0d7e17382ed0a1d0d2619783d51da10cee75a894e866b0f9414743278e0e0c12166cf5705e109461858152837708e4128416d86ce06ea09ec0a3027a39ac1664169967a05a40b643259eba1042186cf5d078d0c167ae892285e33d7422642ef9eb61042176cf5b078d0b9e7ad892285cb3cdc7a342d79cd60b5a161cf6307950ad67b1841485670bb422f42a98826117a14fc2ed0cc10a464f18662851f0bb4331424984921e72146c9590f39051e0a382ee850b051c75f428392be3afa137c6c1165d03a600b80e884a3094412e426d9672111c59983df0222142c1ec83ac84d7007c00d8b39030e118a133c0a900c5022e17a808b0ba9098e76483e50dcd022e045863081b3036435041a79d92069a128c7470859092e59e85dd17fa158a0e3c199038d08d6165803c8467180459e423186d20b9a03dc49f00f6087a115cec907ca0a42113c1191e5d087e33f83f084070f9448141fd844e36920c0c7a5030107b66a48e5f1662244448782730e2e27620f2c61505fd076e6c88d491b4a093412885b0838f130c13885028383097411c8747056d033e165859b0945026e04d824b0802033a0dcc5291156097a0cdcd911a9208ec6cc8263060a22cc3d28d91089222cc0c0c6fb097d05ee76884c3129d01be7988f6300de3bc4458416f84622cf20b6c16d0fd60f020aec1b10569056e4d882e50332130c3b588b282ab364438683ef08a6133c3cb803a82a7264421782b2825f3cdc2434125867a19cc2808f4282330fa42a740e7846e17b204ccb3d1296186a044cb2b19b21d64131407f9a9208ea001cb3b00060194599406f9e620a0c59b403984de176a001c6c11662057400180890bd22504362817a80072ccc4bc815d011205bc59b8b3907d23d0c59d8b330a261f7c0ed8cd9032a2cac3ac8eb51e62373c0ad800301321c3401c80131de21acc66184e5061a3d8c140879d02aa1efc16c84131cbe0bf433180ab0cde10540e483eb0b563d6c46b82770dce01fc06a403981321c34001815d02b6373c0b78b3716720fa47a18b3b1666144c04487df03b633640ca8b2b0eb23ad459a8f3100de000c59d8039166901be72f80d508163d8c1ee84f300fe330c77884e5061a0a043ce81550f7e0b4417e84130cc61b9c055827711ae01bc178409980060574443815b1ab6373c044816f166e2bd46d28b3907d23d0c5958b3300b62cec28987df03b633640ca87591d6a3cc472f809900263bc43598cc309ca0c347b182810f3a05543df82d105fa39a420980e7166a06b40d5836481cf0e2425f80d500fe135475e88e91a92277a04ccb3b167202240ae8b3502de2cdc5998e5f0006221c0ad8d5b1b9e2bd46d283e91e862cac02d85130fbe076c66c81950eb23ad47988039071212fc2d3828103021c6c168841301aa102c7b183dd09e6) (ReplayFast.packedGroup 6 0x91c0ab875f13ad019e34e894d0495018e12c884480ab15942c4856302622cda01ec05500522cb43b487e700522cb4348845f013a002c091888d0bb609643ec8509008e00f40f583610e8e23940bc821105b6038202ac6b3165100f61a5803c808f02c404a82108053000c0148b3a807b15742a687088007000c1d140298102144c1378b2b00b61f9c04e80550afe004c06a86b300962ce40c38447008e00f412c825704aa2114014854d00ce018a014cb39088e061c2bf8513058e1a6405e80c3096e12c417186d509fa1d7c0868029111500f6284803d0e11020659486b280cf02e405f84fc80c7075c3148537007101561378b2b0eb2144c02d8cd90fce007c00d800b0d661b143638cc31de2019c02a8221046609a413c874b083604cc6d280630d72024c7a08b3702f2061c165808108661ae459b4081895606a41c384a30bc213c427a85a10baa045c11840678d8e1acc1378b2b1672019c4a0893506c217446d2826b166e397c00f83e51d923ad46c88cd9032a0674272859908aa1e5c36e8991060e0b443648b2b04e6194c6e7816280cf2ce40c3800b0fce144c00f801b04960ffc59b40639b2206540ce84e50b3211543cb86dd13220c1c1f28eb51d92007c00d8d490d72093459b8f310c5a249416c8e5f0d920bf405582630cde09dc46b82ef03920b9c1f54061966e16243ec40558b120204091403d8a5e15343ec400b801601840318b370e9e2cd402a8af315ea2fb44ca8b3b007a09bc595403d96722ccc28582cb0836102c033854510d200f42d780d712da1282031cb2f01062cb44468d5915e62ce41f48dcf00aa3bc40058af516660b2c0308ec91e862fb44ca806316762ce459982cb0a161884595841b007a099a031cb351d660cb40a68d911e6211e414a83b31676142c3b481d1086602ec01e8621107e36940318cd91986397c0a587a50f96066c18184010a7e26443088196810701545798b39081209bc595407387462ce43ec84ab02ee024427e86bd012d01b61ac8351048901a60908b2d1ab2174c209405580e62cdc0058af316722bd459982cb00c22fb44ca8b3b05ea07442198763032601541968b350d2201a4451862100d901a657983a300062bd45978b2d111a2fb40058061065a2cd459c8b330596265425a8479115e02d43ff839a80ab2ccc59d8e5f1b9e36440418d5907660c0c5798073166e2bd40e88da51672265421983fd09522cbc59686b3198608dc024871b0c2211e405d83a302b20bcc02a806907d23cc477882cb00c23b247a1826f11fe2cac66c84af04b20c6c0cd808b073a087459a8eb3032d022e5958091015e03442e483d100a211ba041c073166e2bcc59c8b331676265457a84330ec62cbc165818d0baa01941378b3500db019c595406995e62bd45998995165e2cec59c82cb011601a40368479079d01ce0058af316722bd459982cb00c226543a78b35167601cc5968b2f01060264045806716561b0204cc073165a2ccc59d82f3001601843a78b3515e62ce457a82cb07462fb44ca809d0d2202641378b2b00ce0eb413c808506c214cc06288448133002c030874f166a2bcc5978b3316760bd459c8af505962654318806716561b02041c00b00c22fb404c81af08ce1a444a6825c80e72bd400580610e9e2cd4579899516662ce41658b3b018e17540338b2b04dd019e20d818a8017002c59d404580e6101a005cdcf1666020c72f8b2f15522cc417b86b3198626545798af500c2094422080bb08f2019c6ac800b06060e84596869101ce3bc417983a307fa2ce42858a9f0596035436086c5165612bc34e831b166e074422e871b008a0e8c595831b16720b2c76480af01a20f44457805108de132c759825f0f8a36e413d81de808b0e7413c8695041204a4054825f00a20ce40d880450bea103c0864129965622bc09c88bf00a2259a033cb2f16720b2c1d180c70baa019c3608b2b063602bc424408395e62ce4041840904de2caa041c99515e62bd42208aa91662397c6e78b2f04a20e8c59980bb02b21d8c59c850b153e0b2c0308ec9165a356477884790d220b4c01e825f0f8a09ec36086c50d660d4c5958cd90d3a330c1168129072a108c3e5800b07a222bc22e83030106132c759871b1b72077e3dd81de84a311045798b33132a09441fe8b3a84a32bcc59c84a9166e28345058b2f0d2901260ce85990a7e01242d341a98046007c0ee81a8818f2ce4286844b018d06066c889910302054a10ccd91032a067419485991ab22cb46a485d3136e09420b1c3a3165a000c6c88d5b052a336421185990e361d64661819b05fa098c7a1801b04d612ec6a48f2f026a058a0cfc23b0dba14b46c8819f09bd077e59c8b3707d23cc47a18e5f05a21b24055866f056a07241f582e711ae09dc3738b3305fa0744216401596561d6466c819b002a067e0018d5882c70da4180822b079901865998af3074609bc595889d00c2150c1b1841b02c62ce4165805b0bc101f659785db04b21fca030caf3132a2aac5978bed04de2cac5968b3b05ba004c362884504b21a441d1845f113a2a845568b39166201f404582f50baa0df413c8085166a01843fb89cb118224043c4407d932a2bcc03e8b2f17da09bc5958163165a21143b4888d15562cec598863d16720b2c223887d00261b14348841b15420234441878510b2)) (q (ReplayFast.packedGroup 6 0x336410e8d591a9226dc595841b0ba60a8c2f6830500de038417c8954863f12e44e042fb965e2cec0328933165a0b8e171806281732cd408b80b882b32cdc59d843b02b105866c8838502c2051a07cc42f03bd037e6c8837b03361c641ec842e81af128406b84110681012e06f80f9067d00ee76e8edf0e1a00ec4d3801b05f60cf40de82e711ae3d0421985a500950c167988b3709b2137418281bc81c304c46d28dcf1cbe3bc473b8ec9063a1c6476887b901c2127c1fa890e863b364411e8122862b1b04597417b8af62ccc1b3817b087a07e40fd826f075a2caa10dcb311396233c54186b905d211b209bc57f026d08461088b8b04350c3620d84fa80ef07dc03b42f39d921f1437342d585fa0b52178c385051d0bbe764826308290bb642988570e0a2d942fd42e5921e09dc14283ee8047008c00d882b105a1fa449b42a98552226416a42e38fc61a52079c0f31b490b6e1f782db07a90b765968d5902590b6e0938eb284d33d0459c8b371e5e140413442d384ee0022113cf4103d71c644a78ed1093e19a44b781eb0ce6089c19381bc859b09dc33482c6846b0e1411a41cf8016019c0e742c988420722163cf31166e2ce47a183e904d10b0e33781c885773ad459a83e505a905c626f8171136d0ad600183371659099e6a4823b09be099a0e0c88d0381023e5958b350afe106c029814f04be0a842fe8057011d081e6e788b281e707dc07941c385ca081c0e1822709120bc2128c0ab04a109a6337826884a319bc1284269876a06f2133c6dd047d09461dd81bc82af07e40ab41c985ce06f20e1c1c903860c920dec1c9037a0ad20f6c1ed166500263348009086106ee3b481ba848f163459d4245940e1b7a0e7c00b039d08d619d826281073644041422d8b32074c1cf421d9a9201a20e4c21d0391059e596800302cd088659680031b220a5210ec3eb00120f0a01ec03d1679019e0338b3c84170024166400b80162cf2104c00906c9081e004844883ff002422b41f380120bb20f5c009089907a6004844e83bf00241af41c380120c320dec009058505b6004816c80df0024037416f801205ba093c009024d06de0048346835f00241e241a98012116a08ac1151679068600481fe832f002410341938ba22cf20c6c009041501d603a8b3c82bf057c59e418b86ea2cf20c4c009063d061e004831482f700244f0417980120cca0b5c00911a9058e004870e82b30024328415780120f9a0a6c55b1679050600486a281f7002421240c392962cf204fca11167901ce4a68b3c80d724d459e404d865233642a9404b8a160b2c2948188806316243d6400996760024595826e8053030c1c9400980122ccc02d8513083600c41d18b2f113a019413789fb166a15fc014804d166600245978543009501361d4825b0baa12f4026825f10d6053a018c0091666144c20d805b0bdd004e28484a280132cbc0048141167100263f38b2d0062018c0ab814d126a2cdc2bd859b166204c434889cb001209e400781f902ea07d4109809f028209bc3fb86c5165623e44608523138217d4551840302d60b2459984a50a1601cc2548060801300c459b857b0026002400681fb064100260188b370af6004c0ac801106420534035859b0022000459889cb0fce2cb44468691126a09bc3fb8b2b0e8e03ec05a8b330012106c2e283311381056613783ad1655055e0188b370876004c29a81fb03f209bc59583ad087a2cca0a6c01300622cdc21d8b350a6a07e41d181fb0af60d9c029859b069603541378b33165600c459b843b07462cb4035863d017610fc20d80fb0636015c40b4133911a161c4188b39016a195a018c031166a0d9c0998b2d0ca6004c597814104de2ce4595857f088e166c34a889d0ada00040fc83ac82972cc4038881282832cbc025413396521acc5974031965e2cb4329803114161a52018c7e7159a002c018406b965e01ac59c804a80d7004c22381f700d614d459a406b96662cbc0a08b2b0266012c36286c700d6074459b4141965e1b02099cb2f04da012a098c45f0745021e0438b2a81d72cac2fe8839027203ac12f412983e606da051cb2d0ba635646a481291ba21b043598b2b19b2330c3ac80a282532cb42e98d49054617b46ac8069047a33642b984de82471c6404940878282021a086cb330a1608d207dc7e700160de2077c7e906f101de00c801f004201da070cd910691034666c84e4818f098c0bd40c58aca15fc35b81bd0575030e07d8354817b250459e40b9966a15fc1b3839281332ccc20d80ee81273644049409585fa02544d84097854a17aa04ac3890c59024e4a78161085d024642181e881172cb43db81a10639020e18581808103070c2214061966606c428f825e80ab2cf43f3800b126a092a01ec055007a00a45968691110e23fc3a286c504b21a740304055807a110459d8029165a22343f380550eee20fc2ed86910d8a2ca412c83230d3a027459c8b370a1612ac2c48887008e0dba02ac03d00aa02045088a130d29015601e8441167600a459687e700160e8c02a8a1114261a5202acb390a1610a4222869100aa018c19b8b3b1672142c04e803d08821424023836e8103002c3f3803d1676004c0148b2d0d22019c59b817700aa110400f801b16720e8c04e8063070e13c427a84ab110e09bc359804704222cac06a87090482) (ReplayFast.packedGroup 6 0x9dc16340339b9e1acc661823707461b04068828108aa04c46c885990b460ab459b8e5f05a22cac3ac8cd901aa1da40fb888d03360af43f4809d002a15ec076839101e2130c0b986fd00fa00cc4458117077202d41d28138822f2cdc72f8b3b1d6a3cc47788b391e860fa414383f303d103c61d18b370af6053a076c6b307461b0459b8b2b03f2035404e8015054e0a8418d888b022600dc0478b3281cb373c3598cc3046e0e8c36080d1050211540988d910b32168c1568b371cbe0b440fb8da50dba2cc43f486c50d8e035475a809d002a15ec7988ef111f239dc44b815b057602ac076888d038223ec73b8b3305ee2cdc1d181311cbe369459587591986034466c8b3b1d6a15ec7788d4913ca041c06c827701ca0b1c6ac83b90a2602d43538b2b06362122076cdcf074603440988d9103ee369436e8e5f046e0a042cc85a3112e056c595875919b23bc46ad84af020e036413b80e582623bc473b83050172064204dcb3b02622cdc2bd8197002a0e8c04e821308763cc40d783af1e820e5c46b846509ba3d4c0e440399cbe0da475a8065166500561d180150fd209bc12c80a5165a00e40fc81fb166e2cec21d8b6504aa095c2bd809b166a2ccc222848507ba0d1412380f1062e050415080d5072203b408f88ea81b30fbc1018b34814f029c75a84630575029e59d80651665026e5978b3b00ca2cca01cc015165e2cec12c80a5165a00e40328b3280732ccc59a83a3002a09bc5958259014a2cb42aa820503f207ec59b8b3b087615ec2228039166e134c4fd80d908ed00e601c80e5075203642c5403982620e8c5978b3b002a11147788d9103ee1fa46a4825904de04746e78cd90242369436e823f054606741008db90a7e1c6c0528d5b16561d6404d8cc303b63ad42318b35166e155472f8369040609dc7988455060e0b6415d80ab03f2029c01c876d0d2a0c14000821f11160bfc3408273011d029e1d18131002a07dc1378b2b04b20294596805b165e2cec2898ef11b22352408e8dcf19b204846d286dd047e0a8c0ce82011b7214fc38d8d5b0eb2026c66181db1d6a118c59a8b370aaa397c1b4820304ee3cc422a830705b20aec05581f901420c1410f82ff04ea023a04dcb2f0d65005659983a31b9e04c46a48d911cbe2cc45978b3b166e15ec0ac85bb1cee005404d8b35022e029c0c48b2b19b2048c3ac8da50d66330c12680b91ab6356402d81bf121e18fc0e38131166e0e8c5978b3b0876373c73b8117014e056400a818919b2048c59587590d66330c05c8d5b1ab207140e588d9039a026c59a805b0b76095c036889d08360ec42ea83c90685071e28c83b0837f2cbc3b4825504ae09640e384fd05be05dc3cd87b313b102e66d281db017106263608b2e8247026c59a8b37167610ec0b5411781363ad473b8e5f074604c46a48dcf165e2cdc2bd8d910c86330c06a86c104760224468823f020e1c642178da5129e0b7407b81bf01b5041e6c886dd047e048a053cb2f0d82041c6d2809b166a3bc475a821f1b9e04c46a482a31b22067422a8e5f0606029c38d82d11cee225c7988cd902421b740ad82bb040602ac13b8304820f026c59a8b3b166e10ec0b540a782623644151819d0b32048411d8cd919861aa204dce771cbe0e8c6e78131165e2cec0328d91002a2cc40ac831519b2087438c8219057a2cb45958d49054617b40ce822d1ab224ac4e585bb166e10ec12b857b1e623bc40318643097204b44e08475051e02ac08380f705b609dc182811706d20a14759890f0332036c176831b014e026a08bce5f026215ec778816b03123acc021848d0f71041e7988ef10746373c0988d4905462cbc59d80650bda36440ce822d1cee397c18a8cd9043a1c6410c82bd165a3564321812d08ea0a3c0558cc316561d646d281071e623bc41d18dcf026235241518b2f167601942f68d91033a0054598822d1cee397c0ac831519b2087438c8219057a2cb46ac8643025a11d414780ab1396018c25c87e30d2a23042fa892b10062cac2dd825504ae2cdc0f583a3166e3d4c7aa84c103de131c3af811706ad07ae0f58b3b166e10ec0d741eb9e8219bc0de83b105ce164446b850305c9041e75980df07de09dc05c87b9060902e672f8d91121e0e240f640159cee0e8c5978b3b02b216ec6e781311a920a8c6c8819d08aa397c1818b370876095412b8ef11d920b8c0d783b102d60f9459c8f410b223694281865b002a01945968d590bda174c2b886430b3204d438d890f0146225c38c829f08ea08d414182d2802b0e8c6e781311a920a8c6c8819d08aa397c181865b07ca0d9c7648b3b0b762d9412a8257166e15ec7988ef11d6a014c36480ab0172373c0988d49054636440ce84551cbe0c0c32d83e51d921b2477885d30ae2190c5958cd9198627943ac81210492005418e871b06ee10ac11581ea8173356c024871b112e26c4131827711ae13740f581bd04ce0b9c66184c1020e02e2171cb2f16762cd40328b2d060224cc1714301965e2cec59a8065165a2cc44e58063063e3b247598e771b9e04c45978b3b166a01946c88b2d0ae2336410e8d590ed23524321812d085e3b4459886c700c608e446080d50c7a223477882a3033a17b42cc871b1cbe0ddc2158277045a0aa47988301139626cc2fa81b50746373c0988b2f167601946c88b2d0ae2)))) (q (q (ReplayFast.packedGroup 6 0x1ae406a8d590652330c437887b0d8a04ec34a8087009208b42d1819b095e1ad400080b51386078c415817305ba2be404e895308ea0f7c75982f10126077a01ac03b1666106c3608131074622742bd8b3b002a00d43f481f900c6012c09f80a900de171444589bf0632265416284730d1e04ca025cb3b166600d422281f90c7a223420d83a3113a005412f8b31057e01dc46789cb0132015c2a2833f09ee1da454180a503621824022c7870bd500d65998b3b0c7a106c360843b0af600540c68b31119e272c01a8b310f8a00ec6d28b33083639dc3608cd9032a04c46c8819d08aa0e8c59d8dcf1d923bc43d2853f1a921c6c032834f00d20c1c30882dd13860a7c23a82f304ee0c4c02583a30d822ccc20d813f015201bc0988d490076223459d834f19861e946c88da51b9e33643ac85d300ca356409e8e7712223b240ca819d0a7e1c6c03489c308aa0c1c308829f0ed209ec44e801502323bc402e86c70e7a27641418ed1093e0c2403e81f51cbe00ec59d834f19862ccc0328d590ed2174c6a48131031a16ec6d28e770d8233641d187591b9e15ec76480151b223bc412c81bf05f6018c02f8293047212e409782cf008901f659d8ec91de205bc21f8e5f1d66089a025c5fd01a900d612f82bf006a09e40ba804b00ba016c002c005139622343b486c70716182c09d82250f6e1a5447c89c1045e17d459981b1044618bc493842713e5012e025833f0212120426684d10bc100d659982bf08360e8c44e80150baa01dc06980570a8a0cfc26d8a830362025c01a4077937e0a6c12d406f81a606ca022cf43038500ee3608b3b1b9e04c46c88cd9032a06741d18b3312f20ca42cc871b045a07dc21d816b1d660444136859f0af603dc20d8e77113a1d647648ef101aa1acc17c8cc30f8a066c364837705e609dc01d8b3308360e8c1d682cb0a1604a40c78045037100ee7a0800905ba10ba019ceb301f100be1f080da805b0fe45994015965e00cc72f802d1d662cd400a8131166e15ec1d18f311b223bc459d8643198608dc0ce8dcf00fa3b2401780f700ee06a40d080db1666019423c80e70b3239dc116871b0e320af417e894f056610ac76880ab007609dc0378f410f8a043427082170ba900ee7988ef101563acc17e8b3703a204c41d1857b01ee005403b80db1d922cd438c842b129e09dc00488d71dba3b7c01d84dd134e06140de886505cd00be5998643198608dc0988d91033a397c59d8dcf006600b459a8eb31de201945968d5901ce166438d82fd013600b459a8b3b00ca35643218cc31a92137c0198eb31cbe373c0988d91046e067407385990e360bf4596863d0ed2369403e8ec91de200bc04682770dce031c0aa832e813704b41b480d904ee02360168b35167601946ac86431986352426f81311b223cc47788237033a115472f8dcf0606039c2cc871b05a23acc01982fd055202ac59685d300fa0384182407d9676373c0988d910c86330c11b819d0066397c598802d1d662cd41d18f311de216fc5998e7700ca1c645968d5901ce174c03e8599045a0c2c0a982fd05aa02ac04680d904ee0c140c8809b166e397c00a81310af60e8c07b807701b60c5416e890e8137026c4468f31166e0abc34281ff09720ee204dcb2b19b21d6405c408d805a3acc00a83a3166e04c44a780930332130c079407d9a92137a019c4ad19b22cec5978b33005a2cd403281311b22373c10e402d87460274019802d166500ce00a8b37026207e41b6402d965e2cec03e82f5005a004400681311b2200cc0328d59052a397c6e783a31e622cdc77881270c8612b40268cc316563364116875900ae034c20d8219043a076c21b8e77075a02e434085fd112e051c7a08285124a0cd406c825080fb12b459d8b37087e2cac44e83a280672cbc0198f311de20f947648eb5026236443598cc3046e0e8c36080d105022cec6e781d30b321c6c72f82d10d9202ac0938da516561d6466c819b05fa098c13b830507e239dc06f4033806604c41d186b306ce330c36080d11a922794595875919b2373c0cd8d91046e0a042cc808903023ad472f82fd1e623bc422a830705a20aec0558131002a0e8c04e8b370b922cec2bd819703fa397c6e78eb51de239dc08380d904ee026a019c3670d66330c3608cd9026207dc6d283a316561d646c88b3b01aa35241268dcf033608dc068828108aa16642d182ad16621fa459b843b1d6a027400a857b1e623bc472f82d100660bf420787c7021e0aec389814502860c6c055876b02ee142447d863f07560e0c1b4873509ea13c406c85bb04ee03ec3aa807d021616d2019cf311de20e8c3598cc30d8203440988d91046e0a042cc85a3166e00cc5968dcf08aa0ab472f82d103ee369436e8d5b05620a7405380ab1d6a0bf40728b2b0eb2336406a8b3b013a15ec6a481db06d2036413b807d01da0c140c88b330a26014c0988b3b088a397c0fb8da51b9e0e8c3ac8cc3166e10ec00a831b02260a94078820f0f460234016829681e3364423e81e480fb356c09881f71b4a373c1d187591d6a364477882730f2e0bfc0c883048067373c3598cc3046e0e8c36080d1050211540988d910b32168c1568b371cbe0b440fb8da50fd22cac3ac8cd91d6a027400a857b1e623bc44468d490336093417e82bb015600cc3cb88fb0c7e0adc1b4874d01b2) (q (ReplayFast.packedGroup 6 0x54362821b1671006e0fb80150022005c1b881790e160f8a009c96f0ce60f1c0de40079cee254a002cb2f01aa00545988a830ed2001c59d8b330a160b2c2cd8447111a0e8c09886c10d8e1b14595889d0836004c59a8065119e272c0028b31002a1b045958a830032006c00e80510bc20bdc0308398800b001413e804b077a1ae404583f7037604ec1308001018a0e740fc8183016e128a002cb31166a272c00a88cf16662cac1d1889d000e2cec31e801f000a00545988a8316761f7408485f7094a1ae424c400580422cec0328b2b08360b2c016833f0baa017413c8004803f2cc459a89cb002a233c59d8b2b083604c41d1889d0a160b2c2cd84470636097c18680a912c209fc1b8806f117e0e74445899904f2010c24c89c080272ccc3608b2b08361acc0038b3b0a160b2c2cd8447074604c42bf809d06ce06bc22887e9088a018c004831b115a129c3444009808e004a003cb3300663bc40038f2f001202ac59c80150d721da4362826904ee373c0988d91005e356414a804d0b321c6c3218cc30ba61d3444683a31d921d643608cd9095e066c00f8cc307461d640988dcf19b2066c13182dd05ae39dc23a401f966a3acc73b8377003e1b9c7308023150612644e58617036a0efa019cb2b0aa500be0038f2f1de2002405585d316760e8c76481311b22019459a8eb5024e0f946d28dcf0c86330c73b8e5f046e09a46a48311033a09dc0cf85990dce122c0ad40099d92002459a8eb507ca1b246e78643198604c46c88237033a0c441164009805e2cec3608cd9001200ca017c02f19b21b02017cb3b001200ba019c1311b220a546e7822c80472a0c467874d004500be59d80650ed22ce43a6888d000e005459888cf13962a0c0458023167601943608b3113962ce44468015119e1da4541808b05d2397c0988d911ab20a542cc86b907463b243648eb3024e369436e86b30d8a330c35a83f71cee12bc36b8181040e225c14f40238c3e13fc53187370e821ecc2f88557151a2a3c048401f912e3644185823d02b610aa004c0650651001e0038b2b0959001e59d8dcf002a04640988ec91b223bc43608cd9032a067473b8023007600d400a8b3b08762ccc02586b9000e00247a08ef104fa39dc6e78da5026236443608cd9032a06743cb853f0e3601941d18759069e330c0cd89c301ba18fc23a895305de09dc08c8455060e184414783130cde06f4173896f0066001c3608cd9032a04c46c8819d08aa00ec6d280350f2e14fc59d8dcf0e360c1c3088e77166601941d18759069e330c0cd89c301ba18fc23a8953051e3bc413e82ef04ee0c4c6ac8015087605dc139801f023215ec12c825700c602946a48163016e13f41d889110b7602c40178eb30506064418481bd05ce25bc7a0850b019d00ce6ac84af04e600cc01d888d006a005459d843b1666012c35c800700123d043608cd9032a04c46c8819d08aa36943cb853f1b9e1c6c18386111cee01941d18759069e330c0cd89c301ba18fc23a8953051e35643b48273003604647648ef1014a21bc43d8d49034a24440ef8e5f050900ce09b8eb3012606446a4891080472cd475a812707ca397c6d28d490ba60d3c0bd812113ca3d042cc822d063a085404186c906ee077a004c01f00362ccc1d1889d167610ec165852910ea060c1d680010d29001e778803504fa39dc59d8dcf007636940988d910d8233640ca819d0f2e14fc38d8b3300ca0e8c3ac888d069e330c0cd89c301ba18fc23a895305de09dc22a83070c220a3c6ac8769002a10ec025817704e6006c31e857b1d9226542c885970b36008c7a0803304b2095c12a8063015a3524281880b12220a0c00484ff034a068c00340338b363d044ca86c119b206540988d91033a115401d8da5006a1e5c29f8b3b1b9e1c6c18386111cee2ccc03283a30eb222341a78cc30336270c06e863f08ea254c1478d59095e0ca43b4843b0096006c00a81190af63b2477880570fd202942c3886f10f623ec0d2809d0065015e00a81191de209f473b81310f2e373c31f895305de09dc189859b1e8219bc13983a3026e3acc0de82e712de0382025cb390b3602ea01ac035003a00645998b3b083600545988a8300be2ccc59d80350096106c360843b0af60e8c02b8edd036e021c06a4057967600ec599803500ca2cc400a8e771b9e369400e81311b221b0466c81951ab2012438d83a30eb20d3c661819b1386130c72f8719033a0ca411682f11506006420d8057167600ec599863d006a01945988015098639dc6e78da5003a04c46c886c119b206546ac80490e360e8c3ac834f1986066c4e1819d065208b472f871905e2272c4678a8305d2037402580510032106c5d0850b00d23d043f284b900ee373c00a81191d923bc44ca880d076236ec759863f136203e203bc6b502ba0e62034c01500762ccc20d80351676043459c86b900ca1da402580510c7a2234360857b0746035434a8087118e02d4415899515f22bb40cb83b7067e220c311835d07da17d202bc0691e820434165805680d3270c72f8719070a005408c8ec902623bc40ef80b90505017e59c810d0596142c02bc2f700c20e62025c4c3003a2ccc59d803b0c7a22346d2841b1cee04c46c886c119b206540ce83a30eb2373c00a81191d923bc43f484450d22018c0868b391e821da4032834f014a) (ReplayFast.packedGroup 6 0xdc023825e802f2cec2dd8bb3004a2cd41d18011080a1034098809d06ce00342bf8005165a003c00b81f902fe06ac10681871a92008412f80270082040410980850256076420e402787462cec0028b2d1ab6009459a8131024e36946c8800d1a920a8c008857f03f203341b38bb3030e05fc2dd81e104be169c02786dd004e008c7978ef1004a2cd41f28ec91d6a00140b38e5f1676373c1818d5b0262049c6d28d91001a352415180490e360b4436480ab002e003c106801d04c609dc134402780f2079c0ee875e8043008c7978ef1004a2cd41f28ec91d6a00140b383a30022397c59d8b2d1b9e0c0c6ad8131024e36946c8800d0546012438d82d10d9202ac202840d0f4a0ae41218b4705d6169c36e88b305fa098c13b8268803b009459a83a30022397c2068eb516660bf403688b2802300146ad8025166a2cec09881271b4a36440068011198608dc0248dcf0e363ad47788e5f00420bf4131827700463cbc7788025166a0f947648eb50262364400282211ab60044661807f1b9e074c59d81271b4a003411b80490e36397c16886c9015609a41d1801d113a009459a800516762cb422381af03f2105a010c025166a2cec09881271b4a36440028d5b0022330c6e78266803b2cac25640118022009459a83a3013a1f340f8857f06ce0e4c59d80150042065c1d3801d0da62cec0028b2d05ee0262010c01d026207ec5988011004a2cd41d1809d0f9a07c42bf836702ca2cec0028b2d002a1b4c541861905ee17ac59980990a26016c1628701111627ec0d88839083200bc0818210803b09bc5954011804a2cd42bf8367001a05940f08b311cbe3bc40128b351b9e2cec09881271b4a36440028d5b13aa330c03f86dd1d6a39dc006823700921c6c44b815b04c609dc0118f2f07ca3b24110822d0d9202ac1b3857f002a352426f831d07e21364092801d002a008c7978ef1004a2cd41f28ec91d6a04c46c8800513aa330c03f82211b9e08b436480ab09b204945998b3b088a008459d80231e5e0014596801508120044249402184de2caa00ec1970b362ce4008cf410a02082a006cdcf001a2cbc360400d8746009c0068005026236441108cd9084639dc11680150042007425d80231e5e3bc401281991d6a04c46c880050442356c21185990e36397c44b8da50dba2cd46a489b7047e1c640f4400d804a2cd404e8b2b0afe2cbc59d8005165a00547a08f430a1a2ccc02d82c100520034007801105ea0e7435389ff0556100c13f80ff0d72052c1c64029804a2cd42bf8b3b041a0d9c14c4027804a2cd40938b3a804b2cbc0028b2d16760194599402387462ccc0168b2f0d822cac3ac8005165a059c72f8dcf060635246ad81710262364411082a3092e16643598cc3011206041688cd90336029c75a82fd00462274012802d166a10fc59d4023965e1b0466c8dcf02621acc661819b166200b459d8b35002a00146ad8b2d1de209e40ba82e101d21a5459c81db018200e413183f104ee0c4c011402596760014596800d001e06b40128b330baa016406a4025804a00dc0158027005a2cec0028b2d035a003c59a81310af600541d1809d06ce014c599851300521fa41378b2b011e106c20c80a1005e03ac07e8211023611ac12c80c911d500a60028b2d005a2cec2898b3502620e8c04e857b002a00a40028b2d005a2cec28983a3166a04c404e8015087615ec080821308e213a2014c38f072600a4239856f09fa097c017c0bf01620752016c005165a2ccc1ad8b2e80473d04009401f851e0aea00dc30f165100160028b2e801305f446b88f7058500166e7800516621b1400d86c7003e3d0c59c81311b223524151819d0d82336409085990ba61acc4f280831cbe39dc44b8b3308aa19541688cc307462cac3ac8da516763bc40cd871902c200cc0988d911a920a8c0ce8b3100361b0466c81210b32174c35989e50106397c73b889708aa195416883a316561d64661819b0e3236940b083351666008c44686c51676001400a8ef1088e142c00489cb119e019410d8d591e8602e40ed828501b209dc189802f0c76270424c8747035e05ec2cd8479059600b410480d711e22cc459d80150ed22a0c052804511050026599801b005e0024778813100361b046a486b313ca369472f8d910546067466c81210b32174c0418e77112e0e8c59587591986066c38c81611d6a041c06c827708aa195416883350626008c00a814b00e21ae417b8f430026064405c84091ab1002609886b316662cec2858447074602742bf80d5006a1fa403183670b360b2c0048380806b2cec22381ae80672cd475980650552041c6ac80d9017209dc18981910025007e00f8014805f2cec2238005035e26144c1863d01dd008e00a801b000a24fc0988b3b005e08a434a86b91e862ce46c88d490546067422a8e5f0d82336409085990caa168c168892b1d6a008c17e82bb069e27946618dcf07462cac3ac8da51de22ccc73b8445020e036413b83130026064405c84091ab100be3638995000a24fc00d888d0d8a00543fd81bb12f6020200dc01b16561b02011cdcf1a92336409085d30262364411e864313c9006e00d81271675007e35c846c80372cc40028b351666005454189cb119e0ba449586c507462cec44e84790166007c223850b0596006c1d6827908da1a1a00fc005166a))) (q (q (ReplayFast.packedGroup 5 0x225c77880170e3200ea00bccd91a9204846c8823f02390026008800b001a00940048017006a1a52004c009166a03541d18e5f000636441378cd9032a067421c8dcf06061acc66180d10b321c6c16883e516762cac7788001166e09ac0048eb50eb22ccc73b897908f2225c6d284bd0dba036c0ad8291059a03644a7819b0e31002659d806516650006000826f16550006006800b0072003c00c86bf00022ce41228022800309bc1d18cd916622a0c016840905ee2ccc0218b35001a002c01c8021083622dc01e8b3b0596016c19f81b106d6330c0178da51de239dc6a487591d6a397c0018d9101aa1b1c01189ad000209e435c85f50b960fec20b8f431196185c79780af0dae021c151819d0242166436e8991112e3b241f284390caa0b4436480ab049a081c04a842b0e3209dc004803a808b003401a86c50d2200da000c001039d00f6000803c8087000402a40418002019a005c001001500fe00083c0807700041e540398002092a01bc001046500d600081688067000408a402f8002064a016c00102a100ae0008074805300040af40278002062a012c001113d008e000814c80430004129401d80020f6a00cc0010185005e000809e802b00043194011800202f2007c00100e50036000834c800b01ac000c00116722cec2238025166a001459681af03f607e413784171655000659786c5002a000400680c11661003600a8b2f0d72097459786c680032cbc0008b2b0d8100060128b3506ce0e8c2bf8b3b113a0004006800f02ad00365998b3b074622742ea80231e5e3bc40128b3507ca3b2475a800502ce397c59d8b2d1b9e0c0c6ad8131024e36946c8800d1a920a8c024871b05a21b24055801103c2169c36e80011666144c00b805b0afe05b4134870104ee007413140118002009459a83a30022101459d800d05720014596840d003213e400b82710afe05b46a48020802f00145968597083d00061d1889d004a2cd40068b3b000a2cb42dd80170002006415c82711a92105c0104001802e0e8c44e8b3b000a2cb420b801700560e8c5978005165a004400680e301ea0404000826503ba0a2c120825f007e1b02000c00502ce009459a83a30022397c59d8dcf0606356c09881271b4a36440068105198608dc024871b05a201fc36e8015167214047a083e51d923ad40118f2f1de2000412788b305fa0af40144001874600440808015165e2ce435c8017167616ec44e8005165a009459a8405081a02740068b47083a052401380010d2900ae1d1889d167600145968b330a26016c20d85d50bde032a014ce7703e5009e0068131004a2cd42bf8b3b000a2cb44fd825b03ae) (ReplayFast.packedGroup 4 0x9dc1898f4300220fc405c896f0025005601c82cc8027069c01f400987462cd404e86c116562ccc0018001165a003434882b501aa002c20d85890b0e009c043800907460004596800d00c600d401580291375002600e804480072cec59981d10d6639dc72f8b3100022cb43b486c1166a0b74001890f001a00f434886c50e9a276401b80150dd9000e75a8e5f000235643608cd9072a2cb42e984230d66006c1468b3b1666373c38d821505fa2cd416e836901b20f94144865505b20b540e88b31165619fc4e3831300022cb436386c51de201ec00983051e8200cc23684e680030e8c72f80031b222cec0008f3104de33640ca819d00123b245998e7700ca25e459a8eb51b4a0f946e780211de235240908599045a1b7438d86c9002e02ac17e871904c609dc01184c3129e0fc4182402387462cdc2198b3300ca2cd401e8b2b08360cac118841702ea00c406a84bc8043373c1d1800316762ccc0328b3500022cdc0108ef11e822ce41f2826f12f2369475a8e7700123b246c88cd9032a06747988e5f1a9204842cc822d0dba1c6c3648017112e02ac17e871904c609dc46b8673007605f4164402187463d0459d8b3300ca2cd41f2826f12f2369475a8e7700123b240018d9119b206540ce8e5f098635246e781210b3208b436e871b0d92)) (q (ReplayFast.packedGroup 3 0xecc14a8d4905462cb42e985a70b3205c4041830701460b6436086b3026a0b5c0038461003e00441d18001026236440518b3b165a174c6a486b30d82356409a800716561d6466c8cc301b22ccc0e88e771cbe0022008cef10599002605c828480070e8c75a80011ab22cb43608b2b19b21d6421183950512174c72f8e770d66330c00d828d0caa000c6d2800b001a0ad42008d9101060dec1688897012a0aec0048dcf020e03647788015074600046ac86c119b2108c1448e5f072a2cb42e986b300360a3432a8003056a020c1688cc316561d646d284011d6a36441bd8e77112e025415d8b350012373c08380d91de2) (ReplayFast.packedGroup 1 0x165e0004596800d00062cdc00580390032003c36380410375000e0018043000600140228dcf074600046ac81311b22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008004000008020000800000000000000048010000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008004000008020000800000000000000048010000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008004000008020000800000000000000048010000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 76, 87, 90, 155, 173, 183, 206, 219, 234, 250] 0x400040008004000008020000800000000000000048010000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
