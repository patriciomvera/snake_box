import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12c651278)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba16c2984b) (leaf 0x1fe3dc778df))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466891)) (.fork (leaf 0x13623c4688b) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x188f0a2ac)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1e220438869) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x14d69328a)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe21a432829) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d89d)) (.fork (leaf 0x16e2644b887) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1131c5)) (.fork (leaf 0x1021fc3c871) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc748b1)) (.fork (leaf 0x16e29c51827) (leaf 0x114e22442)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x13766727e)) (leaf 0x1762d459893)) (.fork (leaf 0x1c220430859) (leaf 0x60040))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a62cc4b893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822fc5c8a1)) (.fork (leaf 0x1f22043c859) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1656c3298)) (leaf 0x1822e45a899)) (.fork (leaf 0x1da1f43886d) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c2364688a1)) (.fork (leaf 0x13a26c4981b) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1d63346584b)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xced96242))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15a2ac4582b) (leaf 0x12163b272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 35 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 44 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 38 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 48 [44, 64, 112] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 51 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x130e5a4b2)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235469895)) (.fork (leaf 0x15a2744888d) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1e43b837) (leaf 0x119882))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1c230450899) (leaf 0x106605408))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1576a7290)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xde1ac3182b) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1c237c6785f)) (.fork (leaf 0x1b22644a819) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d234464889)) (.fork (leaf 0x14622c42883) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a444829) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14267d284)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xca18c22825) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23644c859)) (.fork (leaf 0x13225442815) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1021f43d875) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x16a2b452825) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x173ee02a0)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1de1c43784f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d2394718c5)) (.fork (leaf 0x13a26c4a81d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x19224444885) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b8c6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 36 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 47 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x13d84a)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xfa1842e85b) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x10312b) (leaf 0x1151d1)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2b7)) (leaf 0x1121bd)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1d21c434849) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e25c43817) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce33c63847)) (.fork (leaf 0x2022043e871) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1d22a453829) (leaf 0x11862926c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13be70280)) (leaf 0x3643c85d0b416628849032)) (.fork (leaf 0x1c61ac31823) (leaf 0x7c078))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2744a893) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1822e4588a1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10f1ed)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x16c6d129c)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ce39471863)) (.fork (leaf 0x17626c4981b) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1a23346288d)) (.fork (leaf 0x14e25c47887) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1622b45588d) (leaf 0x124e42274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 1 (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 3 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 39 7 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x133e604be)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0x1be1842f85b) (leaf 0x42004))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16224447889) (leaf 0xdedb636a)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x11a804))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1c62ac538a3) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1b43584d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x14a25444885) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1448d8)) (leaf 0x17a2d44a835)) (.fork (leaf 0xee19c31827) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x3283505a09c13025449014) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19231442845)) (.fork (leaf 0x1021fc3783f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x15e2a453827) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1538f6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021c437869) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1de33c6388f)) (.fork (leaf 0x15226444809) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x110a1f)) (.fork (leaf 0x1da2b45282d) (leaf 0x129e4c276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 37 5 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x12d653278)) (leaf 0x1de2c45788f)) (.fork (leaf 0xb614c2581b) (leaf 0x1fe37c5f87f))) (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e238468891)) (.fork (leaf 0x15623c45883) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x158900)) (leaf 0x1822f45689d)) (.fork (leaf 0x1e21c428831) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x15069928c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21c434849) (leaf 0x420740c815))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2644b817) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ae32463887)) (.fork (leaf 0x1021f43c861) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c4768e9)) (.fork (leaf 0x1622a453889) (leaf 0x11662526c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1408d0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1c61ac32863) (leaf 0x6604c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a2644a893) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1822f45c8a1)) (.fork (leaf 0xfe1f43d83b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x19216424845) (leaf 0x1da394668ad)) (.fork (leaf 0x15a29451825) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x168eca29a)) (leaf 0x1822e454899)) (.fork (leaf 0xda1942682d) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1762744d81b) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x19a32c6284d)) (.fork (leaf 0x18e23c44887) (leaf 0xd0599244))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1762ac5182b) (leaf 0x12363f272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 35 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 45 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 96 [94, 92, 80] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x13e8cc)) (leaf 0x1e2304588a9)) (.fork (leaf 0xfa1742681d) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b446885) (leaf 0x12681c)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1ee1e43b837) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1c629c528a3) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15aeae55a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1b226444819) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x14621441803) (leaf 0xc958b240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1111f5)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x145683286)) (leaf 0x17a2d452895)) (.fork (leaf 0xee1bc33863) (leaf 0x11221404805))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13a25442815) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x19a32462845)) (.fork (leaf 0x1021f43a86d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x152874)) (leaf 0x1762cc5583b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744a81d) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1922a444885) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b44682d) (leaf 0x128e4a276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 48 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 42 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x12fe584ae)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c49853)) (.fork (leaf 0x15a2744688b) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x2bf)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1d42a835) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23c474869)) (.fork (leaf 0x1422744c821) (leaf 0x105603404))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1546a1540)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf61b435863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1b22644b889) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1131c7)) (.fork (leaf 0x12621c42883) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1e23a458871)) (.fork (leaf 0x1d22e4588a9) (leaf 0x119e2c26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13f6774ec)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xd219431825) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1c236464899)) (.fork (leaf 0x1aa2744c895) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x400608be1782c050040)) (.fork (leaf 0x104a07) (leaf 0x11c808))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1181ed)) (.fork (leaf 0x16a2a452825) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x16fed829e)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xe21bc3384f) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ce38c51863)) (.fork (leaf 0x1422744d895) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1da3746684d)) (.fork (leaf 0x19222443885) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a2ac5282d) (leaf 0x126645274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(prev h 36 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 46 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 40 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x134e624c2)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x5602c))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c69897)) (.fork (leaf 0x1a625449883) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1822fc5e8b1)) (.fork (leaf 0x1f22043c875) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c62ac51883) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x161ebc296)) (leaf 0x1722dc54899)) (.fork (leaf 0xe21b43284d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1c23746c8d1)) (.fork (leaf 0x17627c4e89b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c668cb)) (.fork (leaf 0x3105209411821441004) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14585a)) (leaf 0x1ea2d452835)) (.fork (leaf 0xe21a433829) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b634c6589b)) (.fork (leaf 0x117195) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x19a31442845)) (.fork (leaf 0x1021fc3e879) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ce2a453887) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x15587a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021c436869) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1e2384688cf)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 37 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 96 [95, 94, 88] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x12ce52278)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c234464891)) (.fork (leaf 0x19623c4688b) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1578fe)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1e220438851) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1f23c4748e7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1468dc)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xf21a432829) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021fc38841) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc68871)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x115623444)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13866927e)) (leaf 0x16a2cc51893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822fc50841)) (.fork (leaf 0xfe1f43d86b) (leaf 0x11b806))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x14d86a)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1b43284d) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1b62744d88b) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1a23346588d)) (.fork (leaf 0x12e23c44887) (leaf 0x122814))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x12263d272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 35 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 56 [64, 40, 120] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 38 7 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x13165b4b4)) (leaf 0x1822c456831)) (.fork (leaf 0xba1542681d) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba35469895)) (.fork (leaf 0x19a27446885) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xf21dc33837) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1c230450891) (leaf 0x106e0640a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x157ea8290)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xf61ac3182b) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3846f85f)) (.fork (leaf 0x14226444819) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1d232444849)) (.fork (leaf 0x14624c42883) (leaf 0x120810))) (.fork (.fork (leaf 0xa213424811) (leaf 0x1f23d45a875)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x143856)) (leaf 0x17a2e45a895)) (.fork (leaf 0xee1a433863) (leaf 0x5209404805))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f236464859)) (.fork (leaf 0x16a2744a885) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021f43d85d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a29442825) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17a2744d81d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19226444885) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2c45682d) (leaf 0x128649276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 36 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x12f65727a)) (leaf 0x1622bc568a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1aa34c49853)) (.fork (leaf 0x15a23445885) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2bb)) (leaf 0x1171bd)) (.fork (leaf 0xfa1d432855) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1822844e899) (leaf 0x104e02262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x153ea053e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21a424829) (leaf 0x14226410819))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1422644b895) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ce31c43847)) (.fork (leaf 0x1021e438861) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1d22c4548a5) (leaf 0x13783e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x13e6754e8)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xea1a432863) (leaf 0x7f07e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646a899)) (.fork (leaf 0x13a2644a885) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1131ed)) (.fork (leaf 0x16a2a452885) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x14f86e)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1de1c43786b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ca38c51863)) (.fork (leaf 0x17626c4581b) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3446684d)) (.fork (leaf 0x13222443885) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1622b45582d) (leaf 0x125643274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 36 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(start h 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 46 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 99 [115, 67, 35] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 40 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1346614c0)) (leaf 0x1131b1)) (.fork (leaf 0x1be1fc3085f) (leaf 0x4e01c))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a625c4a893) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x118a2f)) (.fork (leaf 0x1f22043c877) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c629c51883) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x14b866)) (leaf 0x1822e45b899)) (.fork (leaf 0xda1ac2682d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c688a1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1d633c668cb)) (.fork (leaf 0x18a2944a885) (leaf 0x121812))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x15a2ac5188b) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14968b288)) (leaf 0x1ea2d452895)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be36c6989b)) (.fork (leaf 0x114195) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ca33462885)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x10914b) (leaf 0x1131ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x154878)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021c437831) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2744681d) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1922a444809) (leaf 0x124818))) (.fork (.fork (leaf 0xc216424819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17a2b44682d) (leaf 0x12a64d276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 37 6 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 43 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x12de54278)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x15626c4788b) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2b3)) (leaf 0x3783f05e8ba1682b04e03c)) (.fork (leaf 0xfa1e43a865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x14785e)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1d21e438869) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e25c49817) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ce32463847)) (.fork (leaf 0x1021f438861) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1622a453829) (leaf 0x11762726c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x13ae6e280)) (leaf 0x16e2cc51893)) (.fork (leaf 0x1c61ac33863) (leaf 0x73))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2644a893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f4588a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd216428849) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x10c611420))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x14e86c)) (leaf 0x1f23045c899)) (.fork (leaf 0x1da1f43682d) (leaf 0x15229444885))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d81b) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346588d)) (.fork (leaf 0x14e23c43883) (leaf 0xd159b244))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13a8c4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 35 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 1 (by decide))⟩,(low h 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x13365f4bc)) (leaf 0x1e230458891)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0xde5b524c)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x14a864)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe21b43584d) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x18a25442883) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1161f5)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x146685286)) (leaf 0x17a2d452835)) (.fork (leaf 0xde19c31827) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1aa2d44a885) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1aa32462885)) (.fork (leaf 0x1021f43685d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15229c51827) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x17aeee2a4)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x10a16f) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea394718a5)) (.fork (leaf 0x13a2544681d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446788f)) (.fork (leaf 0x15226448889) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x3f43f07d8f21d43685d07a)) (.fork (leaf 0x1da2f4568a5) (leaf 0x12964b276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1306594b0)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfa1842e84d) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1822844e821) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1488e0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf61bc35863) (leaf 0x620b414825))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1b22644a889) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d2344648c5)) (.fork (leaf 0x10e21441803) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1622a444829) (leaf 0x11ae2e26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1428d4)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xea19431845) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1f23846c899)) (.fork (leaf 0x16a2644a885) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x400608be1782e058040)) (.fork (leaf 0x10a17b) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x16a2b452885) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1706d95b0)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1de1c437867) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x13224444885) (leaf 0x123896))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1da2f4568ab) (leaf 0x126e4648a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 36 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 54 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x13f8ce)) (leaf 0x16e2d459833)) (.fork (leaf 0x10aa13) (leaf 0x5b036))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a626c4b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1822fc5e841)) (.fork (leaf 0x1f21e43a859) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x14c868)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1c43684d) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23746c861)) (.fork (leaf 0x13a26c4988b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b63346584b)) (.fork (leaf 0x3105208c11021441004) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1762b45582b) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c69128a)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xd219c24829) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca31442845)) (.fork (leaf 0x1021fc3e861) (leaf 0xc057923a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e23bc76871)) (.fork (leaf 0x1ce2a453827) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1857032aa)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021c434851) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1de39c718a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x115189) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1fe3ec778df)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12be50278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 44 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 98 [114, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x12c6514a0)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf61742d853) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e2384688c9)) (.fork (leaf 0x15623c4688b) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15787e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021c428831) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x14685c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21a432849) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2644b887) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1151c5)) (.fork (leaf 0x1021fc38861) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc74871)) (.fork (leaf 0x1ce2dc53827) (leaf 0x11562326a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x137e6827e)) (leaf 0x1762d459833)) (.fork (leaf 0x1c220430821) (leaf 0x43))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a626c49883) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1822fc588a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15229451885) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x165ec4298)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xe21b42682d) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c236450861)) (.fork (leaf 0x1762744d88b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x19a32c4584b)) (.fork (leaf 0x11e22443883) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb215429845) (leaf 0x112a23)) (.fork (leaf 0x1d62b45582b) (leaf 0x121e3c272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 35 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 38 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 48 [64, 16, 112] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x13165b27a)) (leaf 0x1e2304588ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15a27446885) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xb0559232))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1161e9)) (.fork (leaf 0x1822844c821) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1576a754c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf61ac3184b) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1b22844c889) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1d234464849)) (.fork (leaf 0x11621441803) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x142e7e284)) (leaf 0x1ea2d459835)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f236464899)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021f43d86d) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1ca2b452885) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x173ee05be)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1de1c43782f) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ba2744d88d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x15226444885) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1622b45282d) (leaf 0x127e48276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 36 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 47 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(prev h 55 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x13d8ca)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d81d) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0x10712b) (leaf 0x1b635469853)) (.fork (leaf 0x13a23445885) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2b9)) (leaf 0x1141bd)) (.fork (leaf 0xf21d432835) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c23045089f) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x153ea028e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1d21c434829) (leaf 0xc216410819))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ae31c43847)) (.fork (leaf 0x1021f430841) (leaf 0xc458123c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1e23b458871)) (.fork (leaf 0x1622a452889) (leaf 0x118e2a26c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x13be704de)) (leaf 0x10d1b3)) (.fork (leaf 0xda1a432863) (leaf 0x7e07c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a25449885) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x202304588a1)) (.fork (leaf 0x1f61f43d83b) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1121ed)) (.fork (leaf 0x15a2a452825) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16ced229c)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xe21bc3582f) (leaf 0x15a29446885))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d639471863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1da3446688d)) (.fork (leaf 0x18e29c47887) (leaf 0xd259d244))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23d474879)) (.fork (leaf 0x1da2c4568ab) (leaf 0x124e42482)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(pinD h 36 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(start h 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x13466127c)) (leaf 0x1101b1)) (.fork (leaf 0x1be1842f857) (leaf 0x4c018))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c69897)) (.fork (leaf 0x340580a012223044010) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x108177) (leaf 0x11a884))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c62cc538a3) (leaf 0x108e0a412))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x15eeb6294)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1b633c668cb)) (.fork (leaf 0x18a25444885) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x11ee3646a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x148e8a288)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xce18c23827) (leaf 0xb21240c809))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x111195) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1aa33462885)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x16e2a453887) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021c437851) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17a2744681d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de37c6788f)) (.fork (leaf 0x19226444809) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1141fb)) (.fork (leaf 0x1da2f45688d) (leaf 0x129e4c496)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 43 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12d6534a4)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xf616c2981b) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e238468851)) (.fork (leaf 0x19623c45883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x18ff182b0)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23c4748e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x150e9a28c)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xf21c434829) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23744e85d)) (.fork (leaf 0x16e25c49887) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae32463847)) (.fork (leaf 0x1021f43c841) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1d22c4548a7) (leaf 0x116e2626c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x13a66d280)) (leaf 0x1762dc59833)) (.fork (leaf 0x1c619431823) (leaf 0x70060))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f23646b899)) (.fork (leaf 0x13225449885) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1822f45c841)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x19212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a29451885) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1696cb29a)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xfa1b42682d) (leaf 0x13225444885))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1b62744d81b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1ba3346588d)) (.fork (leaf 0x12e23c43883) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1762ac4582b) (leaf 0x13a844)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 35 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 63 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [112, 78, 46] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 39 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 96 [94, 92, 32] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 4, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x13365f27c)) (leaf 0x1822c454831)) (.fork (leaf 0x1ba1f42e84d) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea35469895)) (.fork (leaf 0x15a2344280d) (leaf 0x12689c)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1c62ac528a3) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x15b6af55c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1c43686b) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x116a2b)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x12a22442883) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1141f5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11de34466)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x145e84286)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xde19c31847) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15229c51887) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1528f4)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x108a0f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1422744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1a233c6388f)) (.fork (leaf 0x15222442809) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1da2c45682d) (leaf 0x128e4a492)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 37 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 48 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x13065927a)) (leaf 0x1e2304588af)) (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b634c49853)) (.fork (leaf 0x19a2744688b) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x63e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ea1f43a835) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1c23045089d) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x148860)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xda1ac3182b) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422644a819) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d2344648c7)) (.fork (leaf 0x14621c42883) (leaf 0xc6585308))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1e234458871)) (.fork (leaf 0x1d22c454889) (leaf 0x11a62d26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x142854)) (leaf 0x17a2d459835)) (.fork (leaf 0xda19431825) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1c236464859)) (.fork (leaf 0x13a2644a815) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x400608be1782e050040)) (.fork (leaf 0x10817b) (leaf 0x11c888))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ca2a452885) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1706d929e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xe21bc3382f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d638c51863)) (.fork (leaf 0x1422744d88d) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3344684d)) (.fork (leaf 0x15226444887) (leaf 0x123816))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b45588d) (leaf 0x126e46274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 36 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(finish h)⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13f84e)) (leaf 0x16e2d459893)) (.fork (leaf 0x1be1fc2f857) (leaf 0x5a034))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe05b924c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x1f21e43a869) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1626bd296)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe21b43282d) (leaf 0x1021f43085d))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1b63346588b)) (.fork (leaf 0x3105209411021441004) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11fe3846e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1458da)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xf21a433829) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f636c6989b)) (.fork (leaf 0x13225c49887) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1aa31442845)) (.fork (leaf 0x1021fc3e871) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x15229c43827) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1558fa)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1021c436851) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c718c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0x113189) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf216424819) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x12ce524a2)) (leaf 0x1622bc5388f)) (.fork (leaf 0xbe16c2981b) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1c234464851)) (.fork (leaf 0x13623c45883) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x18c7112ae)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1e220438831) (leaf 0x2023e4608b9))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x14fe9828c)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xd219424829) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746a89d)) (.fork (leaf 0x16e2644b817) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e32463847)) (.fork (leaf 0x1021f43c871) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc58871)) (.fork (leaf 0x1131a7) (leaf 0x13683c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x140850)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1c619c32863) (leaf 0x64048))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b899)) (.fork (leaf 0x1a62cc49883) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1822f45c8b1)) (.fork (leaf 0xfe1f43d85b) (leaf 0x11b886))) (.fork (.fork (leaf 0xd216424845) (leaf 0x1e23b45686d)) (.fork (leaf 0x15a29451885) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x14d8ea)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1b43282d) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da334658c5)) (.fork (leaf 0x14e23c44887) (leaf 0x122894))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1762ac5188b) (leaf 0x122e3e272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 35 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 45 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 96 [94, 92, 88] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x13e84c)) (leaf 0x1822c454891)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea354698c5)) (.fork (leaf 0x13a2344280d) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822fc5b83f)) (.fork (leaf 0xf21dc2b837) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1c230450821) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x157ea854e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd618c2582b) (leaf 0x1021c420831))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1b22844c819) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x12621441803) (leaf 0x120890))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x11d633270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1438d6)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xd219c31827) (leaf 0x9211404805))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b23244c859)) (.fork (leaf 0x1aa2744a885) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x19a32462885)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xbc571238))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2d452885) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1776e72a2)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744d81d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x13222442809) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1da2c45688d) (leaf 0x128649490)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12fe5827a)) (leaf 0x1822c4578ad)) (.fork (leaf 0xba16c2681d) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1b635c69853)) (.fork (leaf 0x19a23445885) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2bd)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1d432835) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x18a15424845) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1c22844e899) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1546a128e)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xde1b435863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13225c4a889) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0x1021c430841) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1e23a468871)) (.fork (leaf 0x1622a452829) (leaf 0x1378be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13ee764ea)) (leaf 0x17a2d459895)) (.fork (leaf 0xd219431845) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xe55c3250)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x400608be1702c050040)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1161ed)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x14f8ee)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe1c437867) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1da3346284d)) (.fork (leaf 0x15222443885) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x17a2b4558a5) (leaf 0x125e44274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 36 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 40 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x134e6227c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x54028))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a626c4a893) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822fc5e8b9)) (.fork (leaf 0x1f21e43b859) (leaf 0xb4561234))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c62cc558a3) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x14b8e6)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xfa1c436865) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c237c50861)) (.fork (leaf 0x13e2744d893) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19e3346584b)) (.fork (leaf 0x3105209411822042804) (leaf 0x121892))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15a2ac5182b) (leaf 0x11f63746c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x149e8c288)) (leaf 0x16a2944a835)) (.fork (leaf 0xe21a433849) (leaf 0xd212414809))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f636c698cb)) (.fork (leaf 0x115195) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x10c14b) (leaf 0x114a27)) (.fork (leaf 0x16e2a453827) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1e22043886f) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x10413f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678c9)) (.fork (leaf 0x3103205409812022443008) (leaf 0x124898))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1da2f45682d) (leaf 0x12a64d498)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [95, 94, 92] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 43 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 56 [55, 64, 120] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x12de544a6)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xc21742d84d) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1131d1)) (.fork (leaf 0x1962ac4788b) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2b5)) (leaf 0x10e1bd)) (.fork (leaf 0xfa1e43a835) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1478de)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xe21a424829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4b817) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x19231c43847)) (.fork (leaf 0x1021f438841) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e23b474871)) (.fork (leaf 0x1d22a453889) (leaf 0x117e2826c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x13b66f280)) (leaf 0x1762cc51893)) (.fork (leaf 0x1c619c31823) (leaf 0xf3))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13a25449885) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1822f458841)) (.fork (leaf 0xfa1ec3583b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x15a2a452885) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x14e8ec)) (leaf 0x1f22e454899)) (.fork (leaf 0xfe1c43786b) (leaf 0x19231444885))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x400708de1b836068060)) (.fork (leaf 0x17626c4988b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da344668c5)) (.fork (leaf 0x18e23c43883) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1622b4558a5) (leaf 0x124641274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 35 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(start h 2 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x133e6027c)) (leaf 0x1e230458831)) (.fork (leaf 0xc217c2d84f) (leaf 0x20238460881))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xdedb624c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee19c2b837) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c629451883) (leaf 0x108609264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x14a8e4)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe21b43582d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x360680c918c31044048)) (.fork (leaf 0x12a23444885) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1181f5)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x11e635468)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x144858)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xee19c31847) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ca32462885)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x153876)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021c43786d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744a81d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1be33c6588f)) (.fork (leaf 0x1922a44c889) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb215424819) (leaf 0x10ea1b)) (.fork (leaf 0x15a2944682d) (leaf 0x12964b494)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x130e5a27a)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742681d) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x19a24446885) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1822fc5d83f)) (.fork (leaf 0x10c175) (leaf 0x119802))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1f23a464869)) (.fork (leaf 0x1c22844c891) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x156ea6290)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1ac3184b) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x13225444819) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1d232462849)) (.fork (leaf 0x12622c42883) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454829) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x141e7c284)) (leaf 0x1ea2d459895)) (.fork (leaf 0xea19431825) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1f23846c859)) (.fork (leaf 0x1aa2644a885) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10c17b) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1508f0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ba2744d895) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x15224444885) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1622b45288d) (leaf 0x13b846)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 36 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x136e6627e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1021842c821) (leaf 0x5d03a))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a625c49883) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822fc5c8b1)) (.fork (leaf 0x1f22043c869) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x107147) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14c8e8)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1c43682d) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1c2374688a1)) (.fork (leaf 0x1762744d893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1d63346588b)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x120e3a272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x14ce9228a)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xe21a432849) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13225c49817) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x1021fc3e841) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16e29c51887) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1568fc)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021c434831) (leaf 0x1822f45c8b5))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e2384688cd)) (.fork (leaf 0x11e23445883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12be5049e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 38 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(inc h 44 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc0dace210367383c0d9cc971c2101ce0398e06836338ac0d8ce29036337140d8cc8d1b8d00560d68015802a37520d6c1ad036306ac6df41ad835a06c60be8dae835b06a40d6c1b11b3d00460928010835304940d4c1ad1b19049609281a9835e35e2092c1a9024b069c092c1a3024b358c092cd65024b3564092cd5b024b352c092cd37024b34c4092cc691a6500460088125835a04960d88125802a04960d5812582fa0496713812580e6049670381259c4a049670881259c1e04966c681259b3e04966d781259b7e04966ea81259bde04966e781259ba204966e281259b8e04966de81259b5a04966ce81259b1604966c181259b0a049609281b38dba30d2039c01500e706a4039c1af00e706b4039c1b100e705f4039c1ab00e7005c039c0730367034c0d9cdd30367358c0d9cded036735e40d9ce09036736340d9cde90367367c0d9cdcf036736bc6df4015802a06ce0d58dc0802b00540d9c17d1b6100560d88015802a36820d8c1ad036306c46c841ad835a06ce0d78d7a835b06a40d6c1ad1ad106a60d381a9835235320d3cd45034f05e46a340d39bee034a008c011034f06ac0d3c17d034f00540d3c1b1034f06bc0d3c1ad034f382c0d3ce0d034f37dc0d3c017034f37b40d3c073034f374c0d3cdc1034f36c40d3cda1034f36440d3cd7b034f359c069cd5901a731d46ad40739bee01ce6e280739916371a00bcdf7002f376c00bcc8f1bb9004600b80118362004600a8011835600460be8011835e00460d480119be200466f980119bb600466ee801180e600466bd80119b2200466d080119b6200466e080119ba600466ea80119b8a00466df80119b5e00466cf80119b1a00466bc80118022034e6a680d39ac6034e6ac80d280233514008c0111a8d01ce0d68073835201ce6b380739ad201ce6ad80739a9a01ce0398d46802f069c00bc1ab002f05f400bc015002f06c400bc1af002f06b400bc1a9002f068c00bcdd7002f376400bcdc5002f370400bcdb1002f368400bcd8f002f364400bcd83002f35ec00bcd67002f35a400bcd59002f353c00bc017036734c469b41b1835e06c60d88d7c835f35c40d7c17b1ae5069e0d581a7834e370a0d5cdb50357000c6db41a782fa069e0d38db282fb36940bec17d1b4d069e00a81a7834e368a00ac1b5002b06c400acd93002b365400acd83002b35f400acd71002b00546b941a7834e06ae0da8d96834f06ac0d3c1a71b0106ae0d781ab835635ba0d7c1b3035f06bc6ab41b3836e06ce0d98d42836f44640dbd1171a5d06d60d381b5836235fa0d3c1ab034f069c6b641ab835e06ae0d58d54835f06cc0d7c1af1a8106ce88b81b3a22a34b20d8c1a7036306b46b541a78356069e0d38d52835706bc0d5c1ab1a7d06be88a81afa22634aa0d6c1a7035b06a46a841a78356069e0d38d3c8357444c0d5d1111a5106a60d381a9834634ea0d3d111034f443c69341a3a21e068e8868d24832f439c0cbcc4d21c9002e0058fc8832b002c7e3419380163f120c8c00b1f85063e0058fc0831b3efc005cc431f790026004800b9982002a0c5c009031732fc00540078012001e65e800a800b0014003ccb9000d06260028189996e001a0c3c005030f32d400341858012061664d800a80070014001cc87000d00060008003990a000a0c1c0010307320c001417f800205fe640800282fb00040becc7f000505ee000817b98f2000a0bcc00102f331c40014177989e05de6228c6082eb31340bacc4318bd05ce6228173989e31720b8cc4302e3313462d416f966e002a0b6cb33001505ae598800a82d32cbc0054167965a002a0b1cb2b00150586593800a82bf2c94005415d95fe002a0a8cafd0015053e57c800a829b2bcc005414b95da002a0a4caeb0015051e573800a828b2b94005413995be002a09bcadd001504d6005813595ae0022099c00b02672b54004412f801604be5698008825b002c096cad1001104ae53c8006825329d4003412794e6001a091ca6f000d048651c8006822f28dc00341159466001a089ca31000d042e5178006821328ac00341079452001a080ca27000d03fe512800681fb288c00340f39442001a075ca1f000d03a600380e9942e0012073c9ed00050396408800281c7203c00140e19016000a06fc8070005037639d800a81b71ce400540d78e6e002a06ac7350015033e399800a819b1cc400540cb8e56002a064c7290015031e3838002818b191400340bd8c86001a059c641000d02c631f8006815f18f400340958c76001a048c639000d023e31b8006811b18d4003408b8c1e000a044c60d0005021e3048002810b181c00140838c0a000a040c603000501fe300800280fb17fc001407b8ba2000a03cc5cd000501de2e5800280eb171c00140738b8a000a031c4a700110186252800880bb128c004405b8942002202cc49b00110156236800880a711ac004405180120146226800a809f102c002404d88120012025c3d70009012600280498776001a023c005008f0ed40034043847a0002020c23b000100f611c8000807705cc004403982de002201bc16d001100c60a68000805f0524000402b828e0002013c091000900960478004804702240024021810a001200fc07b00010076000801d80ee000a00cc053000100560288000802701340004011804a0002006c0210001) (q (ReplayFast.packedGroup 6 0xc061808232864f1244193cb1f188d0c962db8c3086432edc609431f835e01b218acc35062b019418a431d9f960c764bc8fcc861b3f7c186cfe1061b0cb4186c33918ad08d61868308845f08bc11acca504690c5e034831780de0c2218ac0ab05a909565d98bdc84a7094c12ac2551881095e61c825784ae0c5625f8230861b3124186ccd513cd0c264f08c48813730d404dc09b061304140a0430592ba0c166768956860330e4180cc6b04610bce61d82f3812e0882081c10305e704340b842f1936a0bc64df8c58827701bc09d42ef976205da176c8fb05db24744ad42e9986a0ba609e82e9991204fa15ac383189107360e6817480d701a4035c06500d701ac15ac2b518910b9e1c28c4885cb2474172cbe71825050e0a18c3485af299416b42e3856630f2170cc3705c30664170c19d05c330c4170c5e30f450b7660d82dd976a0b764928c1285b70c3c1c142d9949a0b66521817285af2c545eb42d5827630d2050cc390143130c11640938142024e04981708593028c164c69d059300d407842c596ba0b165ad817685872da4161cb6d02ed08fe3b4823e85831d6461b42bf976e0afe5da82bf925a0aba120cc3d04830904452425184a20afe25f822c8577299415cc3ff188d0abe1578c3c837330640dc42b7988e0ade4b382b78bd20ade58e82b793f6269a15acc35056b2a2415ac71b0df10a8e15190688317062c85c42b1854641aa154c2a320d90a9e0c590ba85474194151c18920cd062e85a818b831642da135c26b20f90a86135907e853f09ac840429d850e30ea14cc00708c50a5e26b8297899e05d2149c651052719ac0b94291951e0a46629829188563122147cc41051f1c544aa428d98820a3638d828d98522552145cc4b05171c6c145cc2905172a24145c9fb15890a0636882818dae05ca13fc353188d09ee1f7827b87ce05c213cc8fd04ef245c4ae4275988209d660d8273924a2572138cba504df15bc629426d8eee09b60e28c3c84d741e4135c00520f509763a187ac83f31f240fc425b84c20a4a12cc15f02ed09564158c36849f20dc442424d8276092e0328c3084932f6c124cd1d17ad091e60c824794ba2f72122c007048b2d041224127981a049e0938c1280ab01540ba4035806a091e2f58c30848b25d45774121824205ca121ca9302e5090610f823f8eea05da11ec68d114508ee584823b962605da11cc2e104730bc40de4237989608de549823795022b2a115ca0704570ecc6254229885a08a62148229958a08964fd8c4884472b1c62541a1987206860d0822c83fb027409d41f783ee07f60fe817483f31f340fcc1f9044705dc111c18b02e908861468c3a843f30f410fc769043f20e4452421d988208760ad8954843725546204219974a086628d8c3a842f442c88d40018002411210ac0012085083600090408417000481f407380e63bfa104c0731df9081e0398efa840b01cc77c420180e63bda0fdc0731de900460088e8881a3034473a41f581a239ca0f9c0d11ce107c60688e6e83df034473641b18362393a0f6c1b11c9907ae0d88e4a83d306c472441e78362391a00ac0151c79079600a8e3a823f047c70f41e3823e387208ec11d1bcd078608e8de4814f029c6e541df814e37220d5c1ab1b7507760d58db882fb05f46d541db82fa36a2038c0711b3501b60368d8883b301b46c341af835e35da0ebc1af1ae9069e0d38d4a83ab069c6a441a3834634e20e9c1a31a6d07468868d22839f313c5d341cb988a25fa0e4cc4d0aad070e07f81c394fe05ca0e0cc4b03832b140e0cac7038303fc0e0cd1702e506fe1488c3a837b257462041bb856a30f20dccbb517b106b63b681ad8efa05da0d4c4d5035313740ba41839876060e04f828c800340ec000c001207901ce778807383063bca00ac11f002b388c00ac01500e5049606081258186049661e812582e204963498125830e05ca08fc11d023f049408f4015824a005600a8dee823b029c08ec11d1b99049608e8125835a3742053cdc5014f371c051c0a3014f30d4053c669014f029c618411f9bd6047e701811f9c0a047e00b8de4823b047408fc1ab1b79047608e811f82fa36b208ec071023b06a46ce407180da01c60928d8a80db360c036cd8500d301a4036cc3500db189c036c62f00db30c4036c06d187101a6034807180e20476618811d8c5630e2008c0d10023004473b40d19cd203460c28e6a80230044068c01501a306b4068ce6501a3394c068c1b701a30474068ce0701a337b4068cdef01a3376c068cdcf01a33714068411d83620476008811d824a04760d4811d82fa04760d6811d83560476732811d836e0476733811d9c9e04760da811d9c760476710811d823e04766c5811d9b3a047608e81b99b5a06e66de8dd0836f39540dbce53036f32546fb41b59caa06d672981b59c5206d664c8e2a823b049408ec1a9023b05f408ec1ab023b395408ece53023b388408ece23023b383c08ece11023b380c08ecdeb023b047c08ecd8b023b367408ecdad023b36f408ecdcd023b371408ecdc7023b04740dac6d91869047e708811f9c1e047e72a811f9ca6047e6c1811f9b0a047e08f81b58db630d2008c1b10023004472841b19c8606c60bf8e44802300440d8c1ad036300540d8ce3f036339040d8ce29036338ac0d8c1b1036b373c0dacdef036b) (ReplayFast.packedGroup 6 0x7c61a681f0835739640f840a7814e06aa1a6c0a71cb507b671c81ec867738dc0f641eb9c6a07aa18fce3303d507a618f81e882fb38bc0f440a782fa029a18fce3102fb05f4709411d82fa385a036c11d00d907860f0806c82fb05f46fc42b19bfa05f60be8dde855305f46f141a383460c7a153c3b9063d085e884821683a3347c0e842a39a4207420cbc34d032f065c19d42a185420dea0c5c18b06a50a86150837c8317062c1aa42a185460a9a0c5c2a103150a8e855837e854342a41ab429f853e0e02135c26b070508261048358853f0aa414f426b85460a82104c20904d50aa6154907685470a8c83a4209841241ca154c35d05510a8e1ad82b084130824151435da0b20e121add0570711082682a835a831b3e9c0c64207871e0dda102c391071508061c9838c83f70ea41d241ef87560d720f3c3a103cf3dc41d341df9e920eb2039c07306f10776104839a83b7081c1ce41d9840a0ed20ebc201076d07561af81d59db607ea0d5ce5703dd029e71681e680e301c4053417d82fa077a038c071035505f60ea81dc80e301c40be41d583b607566cc81d583b207566ae81d683a307540e8c1d11a690fde1fb840986da311a203c21918a5034e04280d284531084114424b8e9a092a1b1c363186d0bb61768c4084f309e46204405814619c2182c0a30cdd021e0708086845f08bc61c4179860a3102014c17900510ab61568c3c8807256c620440192b231021ffc957188105fe0bf870e86a30d4462343fd913e30f21fdc88118750fe64528c3c87eb221461d43f39592312a1f8cacf18950fb65658c4a87d3279462443e5800a29f21f1c9df18910f860c2873c824b02dc09243df800e2bba144c289187508ce1198c38845b08b461c43dd8f5630da1edc7a5186d0f663d68c3687af1e8c61b43d58f4e30da1e9c5c118610f462de8c30827f04fc61a43cf90fa30ea1e6c7a9186d05060a08c34870f0e1c62443cb830e0f3a09ec13d18690f265628c4a8037006c61843c7934e311a0a8c16b02a107e610181f884cf099c1e3c84b1879033e06680cf819e23da174cc3505d310a417443c598820f1648383c58e36256a04bc0b7012f025c07b43c393ba31221e0c0a5078300cc07843bf816a0efe05f8170877b061c51643bb96be0eee5b08c5886cb2dc41b2cb6f18b105460a883648347068c6b043b98346357a1afc35f1e090ede1af8f06876b0d7c78443b39ebe3d8a1d7cf5f1ec90eb67af8f6087573e1c7c543a99f0e3e321d3cf871f110d761ae8f9a874b0d747ce43a186ba3e621adc35b20bd0d661ac908686af0d5c858435586aa43021a9c35321910e761af8f0a87370d7c78643999ebe3d9a1cbcf5f1ed10e567af8f6a87273e1c7c743919f0e3e421c7cf871f250e361ae8f9e87170d747d0438986b641821c2c35b20c50e0e1ac908887030d64845437f86ae42ca1bec35521850dee1a990ca86f30d7c787437786ba3e8a1a7c34f21f9005600a8e8686770cec876434d869a43ca008c0111d410976019825d808a097612e8c3086eb29741bac8bd17b90dce2d083738b3631621b7cc3906df01bc1b7c4cb0459068610c81a18a1e2f5a086cc35021b1064086c10d0281044e3aa81138e9a044e61881139872044e03281a08217042c089c11318210db652d836d87f2312a128c3011861092e61c824b8eb2092e3aa824b84960942064cc3701931e94064c0c90f450dae61b836b962e0dae41487a286d330ec1b4c88506d3025443e42b3817e0aca118c23118710d96066817686c72f541b1cbd10f450d860328c38848b05ac0bb41e5812a23d20e9c837110d06de3ad8244836b066461841b18b7630c20d7cc3d035f05dc0d7c23f035f213445241a79876069e44381a79a0221fa04dcc350137026c0d3c141022304440b840d98bc603662f580d98bd2036662380d9813e03660ac80d987ea03c2069cc3101a71b3c069c07f01a705cc069c5bd01a7041c2e040d1847e2292036c0d31bfd0046008801581a200560d38015823a00560538015835600560be801580e200560368015835e00560d180159abe00566ac8015802a036673080d99ca603660f080d981b2376a0d3c1a70363047c0d8c015036339840d8c1b71bfd069e00a81a79cc6069e0f681a79cc2069e0da8e3681a7034c0d3c017034f078470040d381a6069e0d181a79abe069e0d781a780da069e03881a782fa069e0d581a7814e069e00b8de08347069c0d1c1a3036307440d8cd210363347c0d8c1d3036334c40d8cc631a6500560d88015802a07960f181e59c22079670781e583ca0d867148361992e38aa1afcc3706bf0d7c1b0cc3906c33c0c1b0c81f1e010d7e780835f84a63c0a1aecf9706bb24c47ca435ba0b60d6e0c3905c86b3314c1acc35906b730d41add08306b710b48424359a10a0d66148908286af42b41abc007215d0d5685f8355864e42f21a9d0c506a70024863434fa1f60d3e5f590f886770cec629434da1de0d368788bb68697192c0b94087810e0d2e03c8c58866b01bc19a43499f960d264b48fcc868f02e41a3c0bb18ad0d064518c3c867f1b4419fc84111e90cf64438c3a867743a419dc21921d50cd62658230850f30ec143c287066b06fc19ac519066b09940b84331897e08ca197c11b065f10f42ae432b9d160cae3bb8e8c86531dcc62c43019872))) (q (ReplayFast.packedGroup 6 0x2f6408bc11707d9119e5ee846797f20fb2052c0a508cf06640df402d805a315a126c65304990f6e61b83db87ba0f6e66683da81670ff4059c0b307f1119654f846596ca3052231cfcb08c70c447e641ff9d7e07fe0ff8ebc88c330ec230c83908c31d041fa445f955a304222ec09508b90ca63b7832888bb02341a0445b8742116e850845ba09a0eaa129c82504a7094c61c4459986a11660818140852f0a5c22cc1a905b900c60188c5685831f34160c7c902ed0676160819d833a30ea22bc14517ad115618583ca876f0f5c1dbc0c9076d114e23b84538746142a228cba308a32a14228c9730779113e625844f848610c2226cc4b089b090c1f643038606086a225d0d7089706a486a4441a026110680884418882112e4db8c58886310c4625431398620c4e034831380de0c4e192831392f23122136c5150625090e54c8242839b09b40e642c3830a0b0a224cba108932c4c5eb410f9c22043e0878e0e8883404c220c9c320210cde7f08337866e3f7a218c3ed0863344c11142db85b631221dbc14b058904860578120810f021c1dbc0d311e10ece61883b383620ece66a83d286af2ed41a0426384c606fa1a5c65f06950c6686b8319858643520a6cbd7029b05345ee41f182ee07c616281f19762304a0d1c34d0347068c0f8c31f03e307cc0f8ce8303e307c418cc1e906333ab418cc39b06330d6418cc3b3063307d418cce8506333a6418cceb30633005418cc01106333a7c18cceb506330cec18ccecf06330d7418cc3b706330d5c18ccecb06330d6c18ccf2506333c8418cc43106333cf418ccf3906333cd418cc39506330e2418cc383063310cc18cc38d06330e4c18cc39106330e3c18cc40906330e5c18cc1930633064418ccfd906333f5c18ccfd506333fc418ccfed06333fa418cd0090633401418cd00106330e9c18cd02106334074220431386260f2a013c593004d0a6618c8298804f247401342ad858a303a013cc1b0379008e013802380460ab2223d013088f26f480844459fe611167f78445881a1112042c08518b111168048445a00a111680f8445a03611061d2843f874210fe827843fa09a10fe207843f875610fe85082a0887b185c62c4099813210f605681708877163c6204439844610e608b81c087630ec462344379ffa406221acffd20290dfe7e88fe4814f029c7f541ef9fa23faa0c6c1ef0319079e0f3818c86ef0ddc1bf44339e620dfa0efcf3103bd075e0eb8f1683ab075478b443183ae3c721a9c3531d8510be7548ec288270d4c764439b9d523b221bdce7f1d210a9e1538e9683d339fc74b41ab83d206aa0bec17d0355063e1cd80a7814e063e0c781ef83de0de61bd837786f20d5e1bb81d783ae0d561ab835386aa0d361a982a7869a07c60f481f081a71b4c06941e9823a07a20d1c1a3082501c6153807088230a9c208406d854e01b2215c2a708250e6e153839a814f0a9c053418f854e063a0f7c2a703dd0dee153837a86f30a9c1bc4377854e0dda0ebc2a703ad0d5e153835686ab0a9c1aa4353854e0d4a1a6c2a7069907c615381f083d30a9c0f442a9854e0aa208ec2a702390ac615382b083c30a9c0f04425926a2eba20ecaab0ced106e5bb8b74882f2ddc4c0441596ee1e1a17dcb7716a9084e17d855e823710f408d421189d6084a08fc559042101b6036811e882701b470c42b180da104a0f0c1e1056110460f0841085530aa470a407180e23852209c2a91c350ac61588e1a882301c470d411d80e204721a7c34f2201065e86e8196875b436c0cb42a18542434a14fc29f0759103e14f90968003409400043a7a04a0e9a206d023074d102e7fb900c88133fd480643b99fee403a005c00b1fb90e660058fda871b0e647ed4207871a081a1cac38d07290e2e1c58394876f3ca47a043b59e4e3d021afcf271e8501ce769807286773b5403941ed9daa0d7a008c0111d71078e0f181ec823f047c19d43b383c60cea154c2a91bf501c60388dfa856301c415843afa206441a0e8cd3103a10a8e69882a2875334cc151418b83164342135c26b07510eb61359098875709ac8494209841242421d4c209212901c60388de080db01c403642a980e20aa21a7d0f7069d065e870819685434294150429fa0a60a7a000d03900010e9e81b8000842b40d410a43a5a0660852106d03104190e86817820c841740b4105439da056082a1cdc39b1fcd029e0538fd28737029c7e7400b9f76002a1cccfb9001506567db8194872f3ed40ca41939f62064a0c8cfad0321063e1cb818e831b3ea40c740a7814e06321cbc0a71f55081e7c28206872b3e0c10342059f0208121c9cf7f040908067be820087233dec10041fb9ef207ea1c7cf7703f507be1c781ee83cf3dcc0f740a7814e079a1c7c0a71ee90e367ae839487173d6c1ca43899eb20e5a1c2cf57072d0e0e7aa839887033d4c1cc437f9ea20eba1becf4f075d0dee1bd83b283bf3d2c1d940a7814e077a1bdcf4d014f029c79743799e66029e0538f1486ef029c78c40739dda01ca1afceef00e5077677581dc86bb3ba40ee41db9dce076a1adcee503b5076677181d886b33b840ec41d786b2075a0eacedd03ad029e05381d486b33b7c053c0a71d810d5e76280a7814e3a9a1aaceab014f029c74743539d26029e0538e7c869b029c74041f59cbe07d20f9ce5d03e5) (q (ReplayFast.packedGroup 6 0x3afc179c7bd1d790a8610282a187020a8622d82f2853f413c14fc29f05430eac15041a7907e069a188ca450623293c0b941cb988e072e62481cb8622072a191c32306a30d44618426b853e09ae13582a1a1420a821facf1107eb3c4c421432f907e0fd2122c119048b0cbc0e44197829e065e1228c0e831742840c5c1970317427c0c542f18ede0bc63b982f185e208fa1f2c9b907c9127e0e68e8a80ab028c02ac49f00ab21dc0df403b807601521b0c90706c324141b0c3611869124601980f888c70c9c231c53b17ad111662084459196086a21fcc41087f23fc20141b5987606d60cc81b486cf13bc1b3c49106cd104e248841389de10fa1bcc4ef06f3124425641a38922068e2778444808b118c022c4ef008b01140d1c491034509ae277826a831f118c0c7c045031d0d562318355808a0de21a6c045069b118c1aa407388c601ce022834c80230044039433b80220cea0f6c01103d901c602280708823011420842a9808a0aa208ec0450239005e0228016854f0114153c463082507d602282a683d3118c0f441ab808a06aa036c06d03e910ae022842a814f118c053c045014d0dde2318377808a0dda14fc4ef053d0dee231837a85431244150418b8922062a1d5c4ef07550826277820886a701141a9c46306a50636022818d88c606320ebc04503af118c0eb44f988c63a0a27bc4631d09005600a8e9e836b06d461d44f594ae0ada279c19909e730dc279c81d187113c65db84f18a6a2f6201ac035186d11fe121847f82e611fe5f48c10847b08f461e421f918a087e61e821f976a087a1e3cc47078f259c1e34435988210d645f82ec87a726ec1e9c9b318b10ef661883bd95260ef654c83bd86960ef61e983bd864a0ef635a83bd92e60ef60588242873b2ed4606405580b6015214cd01305332704808422588fe0a62105c9630779078e1ce81e38416078e2548434836710840d9c429036708946254011802a00460088ea280db0114036c06d036738ac0d9ce29036706cc0f144a9a04e12a6254902889df41bc277d07109df13bc278ca5f189513be83784ef87ee41c2248d0cf092312448664015802a118e61b84639cf2118e24f8e7a808b356c022c04508c7311c231cc3708c717d46ac40459ab601160228d5883c710ac0f1435188c60d461a88c46893b01a424e44ed923a2582260cbb317b10dd65da837485b70e8c16d44918982314a16dc2db18910c6e7e5831b86363f3220bc23f082f12440dd42db80ce0b6a187c2d31ed90ac620b82b19756073a0f0c3d303c30c940f0c0b103c3040412141b581560a7200dc06f0037178c00dc1b5003717bc00dcc470037178c00d401783c2005e00b82b0803730c400dc0ab003717c400dc5e3003730c400dc30f0035098e0c0826285cf0b9c276ccab070d13ae4e684eb938e0f42274c3d109d3024419244e79896139e39083c889cb3844272c6d11c1d031647980c5818a23da26fc0b308f9136e15d80f089b32f7c26ccd1117b9135e2c78c5289ab06040df4457877e133209bc13708ad0f1e2f483c689a70fc4269cbf908f5134620c84cf884e0efa266c46d099b03dc266ca5f056d13265f5826e898f22ec0dc413b885204ea262cbe51821129662584a587e6129668783ec881f25d41ef4241894a09021b3cff306cf40241b3c3a706cf312c1b3c48506cf426c1b3cfef06cf12b41b3d00506cf404c1b3d01106cf40841b3c367081f0e94207c175081f413c207c337081d12ee1d684b9a1ae12e616190d4895b312c256d09b09590b0e16181a8896f3f8425bccad1fbd0c8e7e5832386463f3222dcf1108b7099c78941b1820206c2207cfe9081f103c22dd00108b70a8422dd01d08b512d670884b58d92383a259ce8d0967124474544b19d7e12c60fc8ebc895b121422244ab9bb612ae0608ddc8953404c254ccb1202106de58781b6894f0a8c253c5a703a10d467e5835192e23f3213fc35104ff32ac13f42d998960b6612182d985b20fc20a7cc0f029f053c60841ad9d1a06b60d68e8a86673f84199c3331fbd12964568c3c89470e3c251d04d09470644251c3a109473f54251d01d09473fa480041258d1a0492250c2a3094316a40e8449f833a127e3a98c38893b1bd416a417f954605fa24dd0d5075900b601f802c89330efc07b4497925e125e5da83f8892b05d424ac4770a15124e5278bd6891f3cd424742f39e3e3ce2132c26505e512460d6849180120732247c37d091f0e3c0c8443f83de10fe803843fa04210fe1d2843f86fe10fe801843fa03a10fa246c2bb091b293c246c0f7091b05cc246c005077d122e047848b812a23c2244c18902e5121e5dc8bde890b4234242caa5211d120e061817089032c245ec447d8486304223dcbdd08f733d45f0447195663042094c47902e5048609481208527312c149c651052719ac149c471052511e612184799766304223acc4b08eb27ec23aca57079111ce6258473889e11ce522817288e3291422643cd986e0f3616283cd8e860f360a883cd8f8e0f361e683bb8bbe0eee2eb83ba82172ecc085c10b17b90b5e07b82d788da0b5e16b8c4688df1364237c4d102e911b607b846d98e603ea235c0bf08d70f9c07b4469986211a63a184698b4a11a63688469909e11a61e8846991e211a62eb84698f8e11a63e28c58822f312c08bca45022f) (ReplayFast.packedGroup 6 0x311c009c21b002730e4009c4bf002708cc009c22d002700ec009c013003f00f400fc01f0607142c181c39f18ad086e0ad821b9186086e40e821a8577025c15dcc3d057723ec15dc8c30577146415dc2850577086415dc58f0577163415dcc4b05770aec181c15b05d90aee52e82bb85760c0e461830394ae0c0e2468303988e0c0e4208303986e0c0e1e0830398620c0e3aa83038ca62222173c6a705cd025e28780979186025e10c8097812e0c0e6238303976a136204bc303012f025c243cc35090f1c6c243c58d1895025e61b8097924a025e10c80978a1e025e461809788aa025e1818097812e120e38d84fc88ab2c2424340978606025e22a80978432025e2878097850a025e28c809791f6025e28980978a36025e27e809788da025e46180978a3e025e5228097949e025e29080978906025e27e809794be025e29180979796025e04b84d78f16135e26b81bc89070014241c04909071064241c10d090705cc241c09b090720ec47c4097877e025e1fe8097812e120a291cbdf17691486461852185821486589852197be2ed228fc2190a3f143c28fc8c305fd147661c851d89ae0a4228dc7210a371634625451391f6144e1418513986e144e46185138662144e48b85138b1e06f2198c25306632074198c331187113f62c68c4a8607163c181c8fb0607230c18144559186115647d845582b61156183830388062492061c15b0187094c18140b7877e02de05b80c285ff2ed417fcc1b17b9086e47d821b8b1e086a17ecc05086107ce17f81f382b607ce46181f398360bb200ac2fd002b094c00ac91d0379002e7a3800b80da002e74c800b802a002e758800b9da2002e1ae800b9e46002e79e800b870a002e1c9800b8676002e1da800b8716002e1cb800b801607ce7ec81f3885607ce18f81f386a207ce74a81f39d5a07ce76681f386b607ce78f81f39e7207ce1c081f3872207ce0c981f39fae07ce7f981f3877207ce03881f382fa07ce1bd81f3873607ce1ac81f39e3607ce79a81f386fa07ce1c781f3832207ce7ea81f39fde07ce80581f3874e07ca1d8c8b704f10b9e15d80f685232074148c8cb037908ae11583b0814330e4050c06f01410166624805980b20a4603182e682cb0a440b2c1651869108e7fd8423896e3fe2189c313079504960a18125859e08c2090cc3d02430d5c090cbb502430484608406b98a601ae03581258b1a312a035c4fd00d73104035cc1b00d7219c035c87300d701ac092c1bd123901ae61b806b98a601ae27e806b988201ae38d806b986a01ae04f806b82b601ae43d806b90e601ae129806b903a01ae61c806b998601ae09d806b989201ae211806b824a01ae15b806b986201ae035845589e608b2092c4fd024b3104092c721024b1c6c092cc35024b027c092c15b024b0494236442389fa108e62084238e42108e38d8423986a108e04f842382b6108e52b84238576108e623842381ee049627e81259882049638d81258e4204960ad8125986a049604f812598a6049661b81259986049628881258b0e049640e8125987204964a181258846049660d812590f6049643c812590c604964338125880e049622a81258a260496092851b877e049e21381278796049e18982d4824b2e84092cc3d024b0d5c092c50d024b06e4092cbb5024b0494093cab3024f0904093c1270a2b059c6084513806a03c2061c17101870efc061c0c306ad144661a851198a6144620c85118282144602782708a132fac138445587de1156284827a884715ec62940a987de02a6054842388461152238c1b908e32ed4238450d978a14363c583f88a130efc05bc0b706ad13f62c78c52802b005475b44f7802a3ad2036c06d09ed10b66ed842d9bba10b6255842d824a30f20d2c765034b30c40d2c1a5085b1d8461d4165885a314a0adc15b02cb30d40b2c71d02cb0594620448d948a1232131c2631875125e24b8c3c862701941894451949e1142052c0a51875118e20384628943128461844f982de0f8a16cc9fb05b1128e7f084a393263f7a1a4d0010693400c1a4c4fd1ff507ce21581f3863e07ce0f9834989f20d2661e83499e8e0d26255834987020d26038834987220d260be834983260d260f4834989de0d267eb83499d8e0d267f6834986b20d2680283499e360d2681083499e6a0d261d2834986fa0d26251829e802300441a4c3b5069301b41a4c4f7069300541a4ceb506933b3c1a4c35d06933c8c1a4cf3d06930e541a4c38d069310ac1a4c31f069307cc1a4c4f906933a6c1a4ceb106933b2c1a4c35b06933c7c1a4cf3906930e241a4c39306930e5c1a4cfd90693102c1a4c2a9069305f41a4c1e906933ab41a4cec706930d641a4cf1b06933cd41a4c38306930e441a4c19306933f5c1a4c1a306933f541a4c19106930e3c1a4c37d069310cc1a4cf4706933d141a4c1d506930cac1a4c4ab06a5097e191825f86923122129c25304bf097c62045059882141648b84028a072c74281c8cb17ad14066208501916a1406492840289ff3c4427fc2671e25012e078804b809603ea27ecff909fb12dc1bf41e5811e0792082c105022113ee10a84fb853e13ee826820d8742083610684fb8952405a1abc357187913be7568ea2895b2f84256cd0117b107c660b81f088b730d422dc2d508b7050c22dc42702050d460f984f885e7)))) (q (q (ReplayFast.packedGroup 6 0xbb226ec4dd181d0c8e0ad83238e420c8e19182d487571c841d5c81d0755140662085018e421406610850085b70b6c624451b83be146e1a681d489db314c276c58f0a45123e217848f8322123e0ea848f89fa123e0ef848f9fde123e0f3851a8757308427642099896082652e802e805313fc014c48f09f900960128028831713ec0c5c3ab031708240c5452398a6148e33185238c9a148e62085238b1a148a294cff30a530e3c294d0090a4f0644292c4fd0a4b3fbc1a445239896148e3908523985e148e52e844e8a43064c28fc1910a3f135c28fc4fd0345147626b851d89fa14767f9851d9fde14761dc851ba0160d260f78349a00e0d261a4851ba042146e00082b88913383c244c105091310dc2444513886e05ca287c00702e9140e1c085038706140e7a385039e6a140e195850389fe140e1bd850387360d62211c19309ad0ed675f83b585823af2082ce11020b04147074303876a0c0e0f7830388460c0e8038302895f0d6427f432f8e820cba209c19109f908c60fb823182ea08c6257823084d310dc707425f8736097e1ac825f89fe097e79a825f86fa097e100825f8326097e26b825f8186097e27e825f8322097e1c7825f83f6097e7b6825f83be097e0ff825f885e075210cc065045905b658b801e82bb05b40ae400b8432002e12f800b84d2002e0b6800a80230864008c16d002309a4008c25f00210d260b6834886a309a41a8429f84320a7a1b3c21906cd0ed60b683b58432104a1bcc21906f1068e10c81a2808b09a4022c16d008b0864022418f84be063e134818f82da063a1aac25f06ab09a41aa434d84d20d32039c26900e50a9e13482a683eb09a40fa41ab84d206aa0bec26902f90e660b6839886ff05b41bf40a784be029e13480a683df05b40f7437784be0dde134837686a709a41a9418d84be0636134818c871b05b41c641d784d2075e12f81d683ab097c0ea41ed83da0ed612f83b486bf097c1afc1ed06bd13fe12f8f1a89fb05b47ea44fb8432412a142c2851d9d01b60368e9a89ef0a1476844db84be3c7a26cc25f1e45135e0b68fd689ab05b47ec44b78432413224fc219209d121e0368e9888c74014231cfe906074084181443b859e3db221bce110dad107e0ef81fa824330f4090c8b70241030e10c80c39fe6030e7f780c3a016030e80f80c3874a030e00080c3853e030e0d180c3a09a030e21180c2837f09840dfcc3b037f027c0df43f5988e0fd613d83f5805a09fa1e2c50314ad0e7e130818286db05e41b6c3ff06db056c09d404180820bd219dcab307fd0c8e20f8c4a863b312c18ed09b063b121415c431b893e3a32181d0010573086415c42f198720bc60378230834f069c61d42bb8e360aee616896083c710dc0f142b9a03a13ea068c0d11879044608e811180e204460e881119c2204467078111896a04460128111822230d213fc27f188d07b614281ed83da0ae619d82b985e63b62142c06d050b13dc751425f87ea097e27f8c3a82db097c0b6cc4702db0c8c0b6c16d189107b676781ec85072e841e7427d909a22a20e0cc4b03832a640e0406d80da09a672a826982b6394a127c411049f0c7c127c1eb049f38a4127c10f00e105b618e816d863630c20aec21902bb3fcc0aed00902bb0e9c0aecc3b02bb0fd40aecf2b02bb068c0aed01f02bb3f540aec3a502bb06440aec29f02bb0e3c0aed04d02bb0df40aec3a102bb3cd40aed01b02bb3c6c0aed00502bb0d640aecfed02bb3b1c0aecfe102bb3afc0aecebd02bb0574160416982da05a60b48c12849b0d6c126c1db049b3b5c126c1ff1d8d08ce7f98233a01208ce80582339ff208ce25b8fec84370bc410dc1490785086682482198456411a0f9c26909a906ee61a81bb814609320d2c8b705fd06760ce81a5834a30e2054c5190151030e7f480c38742030e803901a812f0db415c403d9156093a006c00d087500c606b823a805f312c017cc19089d007e60c801f94ba2f5a00ac15b002b1a8c00ac03509b5003660d800c802730f4009c1bb002707341ee400d801a004e46180138b1e004e2c680139896004e1e2891c801b143c006c2bb001b0864006cc37001b140c006cc47001b230c006cbd7001b004c006cbdd001b2edc006c14d001b118c006c097001b30f4006c8fb001b09f4006c283001b1464006c285001b145c006c01f001b0054006c1bb001b0b8c006c58f001b0034017c253005f06f448e400d962e0036006802f837a2472006c00d005f12fc017cc35005f0cc4017c81d005f00f4017c03b005f08b4017c50b005f015c017c05f005f15ac017c39f005f00c40a04015986a005609d80159892005625f80159186005600a802f822600be01780c38662030e40e80c38f36030e11680c380ca030e2c680c383e6030e061891c83e7312c0f9cc3103e7230c0f9c65d03e71c840f9c6b503e711440f9c3b303e710c40f9c0b10485030e23680c3986a030e58980c388d6030e1df80c3821a030e20c80c38136030e16080c391f2030e47980c3907e030e5f3823a805f2474017c58f0379007e61b801f91f6007e48e851c802730dc009c27d00270864009c50f0027230c009c2bb00272f74009cbb70027025c009c8fb002707cc009c1bb00270b8c009c00d002700bc009c0c30027118c009cbd700270a0c009c51700272c5c009c5030027) (q (ReplayFast.packedGroup 6 0x4ae623812b9ff604ae61e812b9e8e04ae255812b871604ae0f5812b871a04ae1a8812b80da04ae095836996120da658983698f160da611d836986320da61da83699d460da6746836985320da61d68369850a0da675883699d2a0da61ae83699d960da6756836989b20da61ad83699d8e0da679e836989b60da61ac8369870a0da679c836989fe0da61c9836987020da679a8369872e0da61c8836986fa0da626a836983260da61c783698816147a095cc4902570da4095cbd702572f7c095c09702572b04095cbb1025703c4095c033025730c4095c235025726e4095c40f02ed033e48e80cf83ca033e12980cf9896033e08480cf90be033e5d080cf88fa033e12180cf91ee033e47a80cf832e033e5e280cf9766033e067812b8f9204ae0b9812b84ae04ae180812b82560fa603483e998620fa61f1850e87a724741e9c0a307a721ec1e9c86107a708641e9cc3107a719b41e9c65307a704841e9cbe907a70c441e9c17307a72ecc23d41219196048629781218216048647a812182e6048609083d38dae0f4e00283d382820f4e26784cc84b3059412cc0ff04b32aec12cc1bb04b3070c12ccbb304b32f7412cc50908f9022662980898146022648e80899196022629780898dd2022609d8089a1ea022687f8089842e02261d7808981120d3a112c003044b194c112c27b044b1244618419f833e08920aec09702bb295c0aec31102bb03e40aecc4702bb194c0aec0331861036e12c8c488113094c044c1130113409c044cc49011320a4044d0df0113312c044c71301131ba4044c82701132064044c91d0113232c044c52f01131214044d09b01133b64044cdf70113028c044c0db01132c74044cb1301131e2c044cc4701133a8c044ce8d011311b4044c15d01131444044c08907a72fac296415d9eda0576795815d83da0576589815d961205761da815d850a05761ae815d89b2057679e815d872a05761c6815d963a05767fd815d890e0576758815d9d9605761ad815d89b6057679c815d871205761c9815d872e057626a815d88160576465815d807a0576197815d987a05767a3815d8632057611d815d895605761c0815d875a05760af815d853205760f5815d87220576172815d86a205760c9815d9d2a057626b815d9d5a057206dc11301b7247406dc8cb01b714bc06dcc4b01b7036c1e9cbe907a7051c1b4c24906d30da4188414797d6051e37481478146051e288814784e2051e296814788da051e1738147988e051e5ec814797f206ca06dc11301b7312406dcc4b01b71c4c06dc6e901b7247406dc8cb01b714bc06dc0a301b7079406dc0db028f2e840a3c449028f051c1e9c3c507a700f41e9c09707a72b041e9c01507a70c441e9cc4707a730f41e9c0f107a70f541e9c48d07a700cc1e9c42707a70b541e9c06904b30fa412cc3d104b301e41e940db9896036e04480db8492036e5ef80db865e036e55980db9762036e12c8c0e81130794044cc4b01130424044c85f011311f4044c243011323dc044c8f501132f1c044cbb10113303c044c2c10113065c044c0db011302242a2c3f10a8b039c2a2c3010a8b31642a2c9cf0a8b274c2a2cc310a8b175c1e84363802a0d8a29ecc390a7b14fc29ec53d0a871644629453f91fa14fe629853f8b1e310229ecc390a7b30dc29ecc530a77163c29dcc410a77247414841f383e630ea1bbc5af06ef16cc1e14219987208660cc821885530a14154c35d05531364154c487055310ac154c31f05530d44154ce9505533acc154cecb05530d6c154c4db05533cfc154cdf705530aa41bbc17d06ef0dec1bbceaf06ef3b1c1bbc35906ef13fc1bbcf3b06ef0e241bbc39306ef0e5c1bbc4d506ef10bc1bbc1d506ef3cdc1bbc38306ef0e441bbc19306ef135c1bbc0c306ef13f41bbc19106ef0e3c1bbc37d06ef0ddc29dc4ab1e8913ee61c84fb898613ea287c5b50a1f16cc1ea44fb987213ee05084fb80de13ee22984fb833613ee0c0823089e700d407840559e5a015675180559bee0156051805584c6015600a805585ce01561a680559e8e015614d80559132015602a83d4869b01cc1a6c37d069b0e3c1a6c191069b13f41a6cfef069b40141a6c349069b40841a6c1e7069b00041a6c1df069b0ae41a6c1d5069b40041a6c42f069b0d34279cfe909e73af4279c1ad09e70cdc279c2030a1d08561d28215842a13ce254901a893330e424cc253093313cc10c426b93ea0fc20c7c3a3031f130c28540a7893e029e0c780a7814e09ae801826ba03a09ae106826b83c609ae25b826b89f609aa10ecc41043b056c10ec21d093334241ff43eb87d6126229cc4e5091114de18f835083d710440f54535811e14d604a88f88a5714ac1a4447d83ca11f2299c425039d141645b85048a6312bc79a452b8a56079a149cc410527230c0de42378de208de3748237846e0a4a297c15b0a5f055c2014335866a30e2296c85f0a5b09c4296c427016d10866208421924a10864558402836706cc210c165084310841f844a58ca2129633584a58de2129612184a483830704111452b83aa077a25ac35103d70c7c0f5c1eb096b38ac25ac4b500e1148e0be837a89db0ea4008406780ce13b62c78c52864701640ba406789da019e62480678146019e32e80678cae019e66f80679882019e60d80679862019e03383238646) (ReplayFast.packedGroup 6 0xd6c062c4db018b3ce4062c017018b0c7c062c351018b3a54062cead018b3b1c062c359018b13fc062cf35018b0e0c062c391018b064c062c4d7018b232c062c47b018b0bfc062cbf7018b30f4062cf47018b435c062c4ab018b0df4062c3ad018b0474062c38f018b05f4062c191018b0dec062c4fd018b10bc062cfef0a55026e624809b923a026e062809b8242026e589809b9612026e0f2809b9892026e051809b819e026e04d80d7820e035e47980d791ea035e16080d781ae057612b815d8476057603484f88113028c044c52f0113314c044c13b01133124044cc4b0113101c044c109011302240aecbeb02bb2fa40aec26f02bb10640aec42702bb115c0aecc3d02bb2ed40aec45d02bb0c440aec40502bb2f640aec67902bb2c4c2994089821202262038089987602266258089814602260f2808988fa02262028089848602265e38089976202265da80898cea022633c8089981e02261f88089987a022620d8089884a02264fa808984c6022614e8089839e02260cd8089825e02260d48b728063314c018c253006300f4018cc3b00630864018cc3100633cb4018c1ed0063028c018c91d0063232c018c52f00631ba4018c13b00633124018ce2b006320a4018d0df0063312c018c7130063209c018c81900631214018d0f5006343fc018c21700630ebc018c34f0063426c018ced900633db4018cdf700630224018c3c50063311c018cffb006300c40aecbe902bb2f9c0aec05502bb2c240aecb1302bb1e540aec78b02bb1e6c0aec23b02bb0ed40aec1ad02bb3a8c0aec18502bb12840aec28502bb121c0aec01702bb0d740aeceb102bb0c7c0aec4d902bb3b2c0aec35102bb3cf40aec35b02bb3a540aec39502bb136c0aecead02bb0e340aecf3902bb3b1c0aec38902bb0d640aec39302bb13fc0aec39702bb3cd40aec4d502bb0e0c0aec40b02bb0e440aec19302bb135c0aecff302bb40240aec15d033f134c0c5c31103172f2c0c5c08d031713940c5c535031709f40c5cddd03170b040c5cf4703170cc40c5c34d0317066c25d415d986205764e7815d93a605764fa812b86e60f4202acbe700ab2fa402acf2d00ab07b402acc3b00ab121402acf6d00ab37dc02acbd700ab2f7c02ac31100ab2ed402acbf700ab3a8c02ac08d00ab024402ac4e500ab14d402acc3d00ab3d1c02ad0d700ab377402ac2a300ab0e2c02ac3ad00ab07ac02ac1ab00ab01cc02ac38d00ab0d4402ac1e900ab13bc02ac39b00ab01b402aceb300ab3b3402ac1db00ab0d6402ac4f700ab077402ac4db00ab13fc02ac4d900ab3cfc02acf3900ab3cd402ac38500ab0e0402ac39300ab0e4402ac39700ab064c02ac4d500ab135c02ac40b00ab3fcc02ad00900a900c648e8031814600c60f28031818a00c6018812b8136048661e8121834a04865da812181e611f204dc3c50137311c04dcc3b0137232c04dc52f013711ac04dc0cf0137133404dc18701370efc04dc419013500c6479803191ea00c60b18030819f232c067c52f019f30ec067c4cd019f042c067c121019f05cc067c267019f0014067c183019f14641df40c5923a03160f280c59876031646580c58a5e031605180c597ae03165ef80c581e603165da80c58242031661e80c584ce03160c180c58a321232044c40701130424044c1450113073c044cbab01132eb4044c2fb01131074044cb4d01131014044cbe70113058c062403d814600f648e803d919600f6297803d98a600f6374803d827600f6813803d989200f6715803d905200f6625803d8e2600f6413803d903200f6129803da1ea00f687f803d842e00f61d7803d869e00f684d803d9db200f67b6803d9bee00f6089803d84b200f61e9803d9e5600f6044803d807a033e20380cf8212033e28880cf90be033e5d080cf819e04ae5f5812b97d204ae5f3812b84e204ae296812b885a04ae0d6812b884e04ae0f5812b890e04ae29c812b86a204ae038812b9d2a04ae0be812b9d6604ae1bd812b89ee04ae757812b86ba04ae766812b89b204ae1ad812b9e7a04ae26d812b9e7204ae1c4812b872604ae1cb812b89aa04ae095815d828e0576193815d963a0576584815d8f16057611d815d978a0576623815d9ff605761da815d9d460576763815d885e0576281815d86b205760ea815d8722057627f815d9e6e0576219815d832605761c7815d89ae05760c8815d9fe6057627e815da01205767f7815d844a0576802815da042057610a815d893e05760f6815d890e05760f5815d86a2057674a815d9d66057627b815d86ba057626c815d9e7a05761ca815d871a0576038815d82fa05761bd815d9d5e0576766815d86b6057626d815d9e7205761c4815d872605761cb815d89aa0576205815d874e0576763815d86b2057627f815d885e05760ea815d9e6e0576219815d871e05760c8815d89fa05760c2815da1be0576625815d890a057684d815d848605760b9815d87e20576606815d845605764fa815d8a1605760d4815d833e0576618815d894205761b9815d86aa05761f0815d83ce05763e3815d83de0576181815d98b20576800815d8946057680e815d841a05761bf815d896e05760f1818a8257028c0ae403d9e5600f60f6803da04e00f6624803d905200f686f803d919600f6242803d9eda00f66fb803d878a00f601e812b865e))) (q (ReplayFast.packedGroup 6 0x38ac070cdf701c3061c070ca4f01c30534070c2ff01c30ed4070cc3d01c33d1c070c28501c312ac070c46b01c30e2c070c35d01c307ac070c46d01c30414070c38d01c31364070c35101c30efc070c07101c33cf4070c06d01c31064070c17d01c30e14070c14101c307a4070c4ef01c30e4c070c04f01c30134070ceb301c33b34070cec701c30e5c070c26f01c34044070c35b01c30d64070c4d501c3145c070c4db01c313fc070c40b01c312e4070cf3901c33cd4070c3ad01c30e04070c37d01c30e44070c38f0a4102d624280b5827602d681380b59e5a02d661d80b59c5602d66fb80b5848602d60b980b588fe02d60a780b5800a02d65da80b5876a02d661e80b5895602d623580b588da02d614380b59d4602d605a80e1877e03860cd80e184f6038621380e18a32038625c80e18966038607880e1828203861e580e1875a038621b80e1868603867ef800a80eb015403ad0df00eb43d403ac01700eb310403ad0ff00eb085c03acc5300eb30dc03ac53d00eb1bbc03ac8fb00eb15ec03ac3af00eb0d3c03ac0a300eb04ec03acc4900eb312c03ac4bf00eb426c03ac8cb00eb30ec03ac8fd00eb247403acf6d00eb042403ac09b00eb033c03ac13300eb04bc03ac12d00eb001c03acb1300eb052c03ac14900eb01d4070c94d01c31264070c47501c3045c070cc3101c3311c070c08b01c3000c070c09501c30244070c03101c31594070c14101c30b54070c04f01c301a4070c27b01c313cc1e8408b9896022e227808b978e11fa03ac40700eb312c03acc4900eb310403ac91d00eb0ffc03ac72500eb1c4c03ac3dd00eb0f5c03ac07501170454045c48b01170384045c1b5011730c4045c377011716bc045c9f501170f8c045c08b18b104560848115989604561218115880a045660781159822045633a811581ca04565e38115976a045620d8115882a04563c2811587e2045661e8115838a04564fa80d783522dca067cc41019f23ec067cc3b019f3a8c067c109019f101c067c485019f028c067cc53019f1bbc067c13b019f3124067c8cb019f3cb4067c1ed019f23f4067ced9019f2474067cfa5019f38ac067cdf7019f073c067cbad019f1074067c305019f1014067c08d019f0254067c091019f1394067cddd019f0d5c067c1eb019f01c4067c183019f0a74067c351019f05f4067c1b5019f1334067c29b019f0a54067c19b019f01b4067c1e9019f13bc067c2a3019f3d1c067ce8b019f12e4067c4b1019f3ac4067cecd019f3b1c067c18d019f0e2c067c3ad019f0a14067c1dd019f0d6c067c359019f0e34067c4d9019f136c067c4ff019f3cf4067cf39019f3cd4067c385019f0e04067c37d01930e4c064c39101930e3c064c3970193064c064c1910193135428e409b8212026e203809b828a026e0e7809b9756026e5d6809b85f6026e20e809b969a026e202809b82c6122a02ac01700ab310402acc5300ab30dc02ac53d00ab1bbc02ac8fb00ab15ec02ac0a300ab04ec02acc4900ab312c02ac4bf00ab232c02acc3b00ab23f402ac91d00ab141c02acb1700ab20a402ac21900ab0ffc02acc3100ab015404dcbeb01372f9c04dc8d5013700c404dc1b701132f7c044c03d05dd00c66298031814600c62038031821200c61378031883200c6213803188ae00c661e803186ae00c65da8031806206e202acb1700ab312402ac0a300ab0154044c1b701132f5c044c03d01132acc1564055989201564ff8055821201561ed805580aa02261bb8089876e2e7202acb4100ab2cec02acb7d00ab07c402acc0f00ab033402ac48b048500f65eb803d802a032200bcc53002f005c01ec58f188100c60468031822a11fa00bc53d002f314c00bd0ff002f085c00bcf6d002f37dc00bcc37002f028c00bc91d002f14ec00bc57b002f163c00bc58d002f161c00bccc3002f3b6400bc3af002f3e9400bcc4b002f426c00bd0f5002f0d3c00bc485002f232c00bc52f002f06f400bc403002f094c00bc829002f1ba400bd0df002f38ac00bc13b002f312400bd027002f00f400bcc3b002f3cb400bc219002f30c400bc01700630594018c0ff00632aec018c14100633a8c018c03100ab2fac02acbe700ab09bc02ac40700ab145c02ac51900ab068402ac3c500ab053402ac2ff00ab14e402acb1300ab08ec02acffb00ab30f402ac3b500ab12e402ac4a100ab115c02ac3ad00ab013402ad011002100c607f803183ca00c623e80319766070a00bcc53002f094c00bc03d002f30ec00bc219002f30c400bcf2d002f07b400bc0a3002f247400bc8cb002f14bc00bc6e9002f04ec00bce2b002f20a400bd0df002f206400bcc4b002f121400bd0f5002f43fc00bc217002f0ebc00bc34f002f426c00bced9002f3db400bcdf7002f00c400bc089002f0f1400bcc47002f3fec00bc09b002f2fa400bcbe7002f015400bc23b002f2c2400bcb13002f1e2c00bc185002f128400bc3b5002f06b400bcea3002f005c067c285019f121c067c31f019f0d74067ceb1019f0d44067c4d9019f3b2c067ce95019f3cf4067c35b019f3ab4067c395019f136c067cec7019f0e34067cf39019f0d64067c389019f13fc067c393019f3cd4067c397019f0e0c067c4d5019f0e44067c40b019f064c067c4d7019f3fcc067d009019f062c062c487018b3ac4062cecb018b) (q (ReplayFast.packedGroup 6 0x31604880c5a1ae03161d680c58242031616480c59862031615180c58eb603164ba80c5802203161ef80c589d6404a053cc41014f312c053cc37014f3db4053c53d014f005c053d09b014f314c053c6ef014f23ec053c57b014f0154053d0df014f0054053cbeb014f2354053c031014f0f14053cffb014f311c053cfa5014f3cb4053c1ed014f23f4053ced9014f236c053cebf014f0a14053c35d014f1364053cf3d014f0e54053c38d014f38ac053c8dd014f3844053c42b014f0c7c053c351014f01b4053cbe7014f2fa4053d0f5014f43fc053c217014f0ebc053c34f014f028c053c13b014f12fc053d027014f232c053cc3b014f2474053cdf7014f0384053c1ad014f3a54053ceb3014f3b2c053c35b014f136c053cf39014f0e24053c393014f0e5c053c4d5014f102c053c075014f0234053c091014f3774053c357014f13bc053cec7014f0d64053c4ff014f3cd4053c383014f0e44053c193014f135c053cff3014f4024053c3a7014f0484053cc31014f0a8c053c0c5014f0d4c053c1d5014f10cc053c38f014f0644053c4fd014f3fbc053d005014f4084053c215014f029c08ac795022b1e2c08ac3e10475029e5ef80a7976a029e5fb80a79d46029e7a380a7a1ae029e05383ac818b3104062c3c5018b3fec062cfa5018b3b64062cebf018b0a14062c35d018b1364062cf3d018b10ac062c31f018b0d44062c06d018b06b4062ce95018b3acc062cecb018b0d6c062c4db018b3ce4062c389018b0e4c062c397018b1354062cdf7018b13bc062cec7018b0d64062c4ff018b3cd4062c383018b0e44062c193018b135c062cff3018b4024062cc47018b11b4062c1ed018b0e54062c38d018b102c062c485018b232c062c3ff018b1c94062c713018b0224062c23b018b0454062c1d5018b10cc062c38f018b0644062c4fd018b3fbc062d005018b4084062c215018b1d0c062c3e1018b08fc062c76b018b3a8c062cf47018b0314099c0a70267025c099cab302672f2c099c3ad026703c4099cc0d02674354099c03f02671384099c4e302670d94099c17b068d048661d8121836a04862b58314822b01c408ac17d022b0dec08ac42f1d4501d60b9807586220952018d0f500633104018d0ff0063085c018c3af00630d3c018cc530063028c018c6ef006304ec018cc49006312fc018c8cb006323ec018c91d0063101c018c0cf00632c4c018c03100eb06d4618401580aa005686f8015802e0056620801598a6005661b80158a7a0056377801591f600562bd80158146005609d8015989200566258015897e005684d80159196005661d801591fa005676c8015923a00567d2801580ea00561e28015988e005600a8115903204564a68115893204566188115816a04560978115825a04560038115962604563ad811592ea04565eb811597be04560798115812e04565da8115987a0456131811588da04561648115819a0456274811580d2045626882d4819b312c066c243019b1014066cc0f019b0fcc066c675019b06a4066c9f5019b106c5b940b5878a02d67fd80b5988e02d648e80b5919602d608580b5a1ea02d687f80b5842e02d61d780b5869e02d662980b5814602d609d80b5989202d625f80b5890a02d681380b59e5a02d60f680b5987602d671580b59eda02d66fb80b581c202d605a80cd811a033604880cd89ca033624580cd9bba033615180cd83d603360d580cd86a203360f480cd89de033603680cd9d66033676680cd89ee03360ee80cd86b6033626c80cd89b6033679e80cd9e7203361ca80cd871203361c680cd872603361cb80cd89aa033620580cd819a045658481158f1604561da81158582045675181159d1a0456763811586620456281811583ae04561aa811586b204560cd8115872204560f3811589fe045625c81158326045679a8115875a045626b8115886614a2066c3c5019b3fec066c485019b232c066cbd7019b2f7c066c097019b0b24066cbb1019b3a8c066c3b5019b0b04066c331019b0674066c19b019b0f54066c4b9019b033408ac3ad022b05dc08ac299002100566208015989600561e28015988e0056465801591f6005661d8015802a0456589811597ae045604b8115859204561e0811587ae04563ad8c30802b310400acc4b002b247400ac8cb002b0ffc00ac713002b1c9400ac3c5002b3fec00acc47002b042c00ad0df002b43d400ad0ff002b085c00ac3af002b0d3c00ac6ef002b23ec00acc53002b028c00ac13b002b312400ac4bf002b121400ad09b002b409c00acf2d002b30ec00ac8fd002b3b6400acfa5002b38ac00acf6d002b37dc00ac0e1002b02d400ac091002b139400ac48b002b041400acb09002b0ed400acea3002b005408ac115024308ec090c19702430c64090c299024305bc090cab502430eb4090c23509d9045624581158006045605181158dde045609d8115989204560668115819604561ec811584ba0456078811584f6045620c81158282045618a811585aa0456618811580d204562d9811586ee04564fa8468802b312c00ac0a3002b058c00acb4d002b05dc00acb57002b1f1400ac0cd002b032c00ac7c7002b107400ac3d9002b0c1400ac5d7002b005408acc59022b2a7c135410597ae041601e81059566065a070c48501c3314c070c13b01c3409c070c1ed01c3) (ReplayFast.packedGroup 6 0x26e199809b8022026e022809ba022026e031831a811f3db4047ced9011f426c047cc4b011f1214047d0df011f43d4047d0ff011f085c047c3af011f0d3c047c031011f0524047c14b011f2c4c047c007011f04b4047c12f011f3a8c047c407011f30c4047cf2d011f07b4047ce2b011f37dc047c0a3011f026c047c0a7011f000c047c08f016f023405bc095016f024405bc4e5016f122c05bcddd016f05fc05bc357016f0a8c05bc1ab016f01cc05bc1eb016f098c05bc351016f112c05bc06d016f07d405bc3ad016f3ac405bcead016f13dc05bcecd016f0e6c05bc35d016f0d6c05bc359016f136405bc4db016f13fc05bcf3d016f3ce405bcf35016f0e5405bc389016f140c05bc38d016f0e4c05bc391016f0e5c05bc193016f135405bc4d7016f3fcc05bc3b9016f02d405bcc49016f409c05bc0b7018b0314064c25f01933d1c064cbb50193117c0dc40c59862031680980c5888203164e580c58bae13a205bcc49016f377405bcc4b016f121405bd09b016f11d405bcc47016f3fec05bd009016f0d3405bcf47016f2ed405bc1b9016f304405bc8a9016f2ac405bca9f016f0ca405bc617078502d662980b5885202d603780b5866a02d609e80b584de02d600c80b580c202d60278244814f0424053cc4b014f028c053c243014f1014053cc0f014f3044053c675014f2f1c053cbb5014f106c053c439014f30f4053c0e7014f098c06b4031987600c67518031821200c620380319e5a00c60f680319c5600c66fb8031814600c60e78031975a00c620e8031880a00c60468031812a00c6048803189ca00c66ee803186ae00c61518031835600c6039803183d600c614e803186a200c60cd803180da00c60fa8031897200c62588031896600c675880319d5a00c61d68031850a00c6217803183ae00c61aa80319d9600c6763803186ba00c60ec803183ce00c61ad803189b200c627f803189b600c679e80319e7600c679a8031872a00c61c480318a0600c62198031871a032200acc53002b163400ac0a3002b005c00acc41002b314c00ac6ef002b14f400ac13b002b409c00acc49002b30dc00ac8cb002b43d400ac8fb002b3cb400ac1ed002b30ec00ac8fd002b3b6400ad0ff002b247400acfa5002b38ac00ac217002b3db400acdf7002b312c00ad09b002b121400ac4bf002b15ec00ac3af002b0d3c00ac01500630594018c0ff00631274018ca7f00630504018c315006300c4053c3c5014f01d4053cc47014f3fec053c08d014f0254053c091014f1394053cddd014f0a8c053c1eb014f0d44053c46d014f01b4053c1f5014f3acc053c4ef014f13dc053cecd014f0d74053c35b014f1364053c4db014f3cf4053cf39014f0e54053c389014f0e34053c393014f0e5c053c4d5014f102c053c0b5014f029c05bcbeb016f2f9c05bc8db016f09bc05bc1ad016f3afc05bc517016f146405bc353016f0a9c05bc4b9016f02dc062c1d9018b0754062c04d018b13fc062d011018b3cd4062c383018b10cc062c391018b0e3c062c193018b0644062c4d7018b13f4062c0c3018b0eb4062d0df018b2c5c062c829018b02241ff40b5986202d658980b58eb602d64ba80b597ae02d627480b5812e0b22053cc41014f2474053c8cb014f028c053cc53014f04ec053cc49014f29fc053c0ff014f01d4053c48b014f3e94053cf6d014f3cb4053c1ed014f3b64053cdf7014f0234053cddd014f07ac053c351014f01b4053c4e5014f30ec053c165014f0c54053c091014f0a8c053ce2b014f07d4053ceb3014f13dc053c35d014f1364053cf3d014f0e54053c38d014f0f14053cffb014f13bc053cecd014f0d6c053c4db014f3ce4053c389014f0e4c053c397014f1354053c40b014f30c4053d0f5014f43fc053c217014f0ebc053c34f014f1214053d027014f029c05ad0df016b02d4062c3ff018b1c94062c713018b2aec062caaf018b0534062cc0f018b065c062c3b5018b05ac062c151018b038c062c0cb018b1f1c062c1ad018b0f64062cea3018b175c062c441018b0d94062c2a90935029e62080a79196029e58b80a79052029e08283fe80633104018c8fb006330ec018c6ef00630594018c315006330c4018c0a300630504018c49d0063314c018c13b00633124018c4bf0063232c018c91d0063101c018c26f00632fac018c04f006300c4053c14b014f0524053c055014f0234053c095014f13a4053c357014f00d4053c5e9014f03c4053c457014f0fbc623405581fe015623c81c280633104018cc5300630594018c6ef006312fc018c407006309bc018cbeb006323ec018cc3b00630c54018cc31006303fc018c8cb00632474018cf6d0063033c018c1cf0063437c018cbad00632c5c018c82900631074018c3ff00631014018c71300632abc018c48b00630f346074015a1ea005600b80159882005687f8015842e00566298015986e005629e80158dde005647d80158af600561d78015869e00566258015890a005684d80158146005609d8015a04e0056624801591960056796801591fa005676c80159f4a005671580159eda00566fb801580aa005686f8015802a00c65f5803197d200c646d803191ba00c646a80319d7e00c670880318062029e1e280a79ff6029e05380c5962603165eb80c597be031604b80c5862203165fb80c59d46))))) (q (q (q (ReplayFast.packedGroup 6 0x314c003c58f000f314c003c587000d0056101831a800f005c003cc41000f23ec003cf2d000f07b4003cc3b000f23f4003ced9000f43fc003cc53000f2474003cfa5000f1bbc003ce2b000f085c003c53d000f3db4003cdf7000f30dc003c0a3000f43d4003c8cb000f0054003c15b000f0564003c21d000f312c003d09b000f20a4003c485000f437c003c57b000f330c003c3af000f1264003c34f000f001c018c3c500633fec018c031008b2fa4022c8db008b2374022c8d5008b3afc022ce11008b0a14022c42b008b0d74022c31f008b1364022c351008b3cf4022c06d008b0e54022c38d008b011402dc08d00b7024402dcddd00b70d5c02dc2a300b7098c02dc07300b707d402dc02d00b713bc02dceb300b7112c02dcecd00b73b1c02dc3ad00b70d6c02dc35900b7136c02dc4ff00b73ce402dcf3500b70e2402dc38300b70e4c02dc39100b70e5c02dc19300b7135402dc4d700b7102c02dcff300b7402402dc05900b70cac02dcea300b73d1c02dc42f00b70df402dc1d500b70e3c02dc1df00b7064402dc1e70a4901661a9805983aa01662198059871e01660c8805989fa01667f78059869201660f3805986aa3a8a022cc4b008b01d4022c311008b03fc2334031988200c60ac8031989600c61e280319ff600c66238031a1ea00c687f8031842e00c61d78031869e00c661d8031919600c610e8031893200c64148031a1be00c62428031a13600c60a9803182aa00c60ad80319e5a00c60f680319db200c66298031923a00c67d280319c5600c67b680319bee00c60518031806201160018045811a011604a8045812201162728045891601166ee804586ae0116151804583d601161318045835601161a88045805a01160f4804589de011603680458896011675980459d9a01161d6804589ee01160ee804586b6011626c804589b6011679e80459e7201161ca8045871201161c68045872601161cb804589aa01162058045808a01660978059962601665ef8059976a01667a38059870201661c880598326016626b80599fe6016680480599d460156039805587360156298834c808b07b4022cdf7008b07ac022c351008b01b4022c1ab008b07a4022ceb3008b13dc022c4ef008b3b34022c1dd008b1364022cf3d008b0e54022c38d008b3b64022c35b008b136c022cf39008b0e24022c393008b0e5c022c4d5008b102c022c253008b0564022d09b008b314c022c1f9008b12c4022c4b3008b0cd4022c257008b409c022cea3008b04c4022c04500ab0aa402ac33700ab0ccc02ad01300ab404402ac17500ab0dc402ac05d00ab05c402ac51904dd00c66208031987600c61298031905200c66258031878a00c60128031923a00c64658031821600c640c8031814600c602a8031808600c661e803184c600c60188059805a01660978059825a0166589805989260332021c91d00870694021cbb5008703cc23f4031988200c648e8031989600c661d803184a600c64148031878a00c6012803180aa00c64658031821600c67fd8031988e00c624c8031a1be00c64138031903200c6796803183da00c676c80319f4a00c67b680319bee00c60518031895600c6131803183d600c61a8803180da00c60168031897200c62598031875a00c674a80319d6600c601880438962010e27b80439d96010e19380439612010e3ca80438f36010e1ae804386b6010e751804389b2010e26d80439d5a010e79e80439e72010e7638043872a010e1c4804386b2010e1c680438726010e27f8043872e010e79a804389aa010e1c180438816010e1c880438326010e26b804380860166813805980b2016e079805b979611fa02ccc3100b3312c02cc48500b3426c02ccfa500b3310402cc44f00b30fb402cc3c900b30bfc02cc10700b32a8c02cca9f00b33d1c02cc37d00b30e3c02cc19100b313f402cc0c300b3404c02cc29900b3271402cc12b02ed010e6208043923a010e0378043866a010e0c7804385d2010e00c80438582010e01d80438352010e23780438086016602d8059852e01661a38059864201661078059855e016608f805985ee0bd2018cc4b00630154018cbd700632f7c018c0f300632ec4018c2430063303c018c3f3006308ac018c0cd00630b0c018c009092900b661d802d833600b628b829c804b311c012cc49004b10a4012c06f004b0dbc012c335004b0e8c012c059004b0ba4012c19b004b0604012c019004b0e1c012c175004b0134012c477004b114c012c46f004b00ec012c043004b0a5c012c053004b315c012c02d004b30f4012c3f5004b02ec0124007a1ea001e6208007a1fe001e10b8007875e001e1a7800791f6001e61d80079196001e10e800791fa001e24c80079052001e86f800782b2001e6258007890a001e41380079032001e1298007a136001e0a9800782b6001e79680079db2001e6298007923a001e7d280078dde001e71580079eda001e6fb8007880e001e08480079d46001e0188007800e023e589808f811e026e5f5809b97d2026e46d809b91ba026e46a809b84de026e75f809b9c22026e0b2809b8852026e20c809b884e026e098809b822e026e624809ba04e026e216809b84ae026e116809b82e6026e23a809b806e026e001809b811a026e048809b988e026e7fd809b8896026e0b8809b86ae026e151809b875a) (q (ReplayFast.packedGroup 6 0x4e6238013806603c2005c00b0027310447d400b8016004e2c68c4a8017002c009cc3700273104009c8cb0027150c009c013002f30f400bc1a5002f249400bc275002f2ed400bc0f3002f087c00bcbdf002f117400bc075002f08ec00bc78b002f2f9400bc57b09bd004e62080138016004e2a18013986e004e1e280139ff6004e62380138062004e05180138276004e6248013897e004e2428013800e004e0ff8013850a004e08780138856004e7158013863e004e1a8801380da004e87f8013a1ea004e46580139f4a004e10b80139bee004e255801380e2004e751801382fa004e758801383d2004e27780139d96004e12680139d8e004e0ee801389b6004e26c80139e7e004e1af8013802e004e12980139052004e40e80139db2004e2bd80138b1a004e1ac8013875e004e84d801389fe004e1a780139e76004e1c48013840e004e1c68013808a004e3c580139d1a004e1bd8013885e004e0ea80139e6e004e1c18013840a004e1cb801389aa004e2058013923a004e02d801381e2004e01980139862004e32980138cda004e121801380ea004e223801381e2004e7d2801383fe004e1428013821e004e21580139c56004e18f801386a2004e0368013821a004e75180139d62004e765801383ba004e26c80139bee004e255801380e2004e0be801383d2004e2778013849a004e26d80139e7e004e763801386b2004e27f80139e76004e1c48013885e004e0ea80139e6e004e1c18013840a004e1cb801389aa004e5898013864e004e86f80138276004e81380139882004e465801381ee004e2358013877e004e21380138026023e25c808f875a023e04780959e56025612f80959e8e02565da809588c202561ce8095982202560b3823a811f0034047c25b011f0f2c047c26f011f0604047c345011f2fac047c54f011f05d4047c4dd0a15016e620805b8a86016e61b805b800e016e051805b878a016e623805b821a016e1f7805b877e11b2022cfa5008b07fc022c285008b043c022c42b008b38ac022c31f008b0d44022c06d008b028c022cc41008b0f14022cc47008b3a8c022ceb1008b3b2c022c1dd008b1364022cdf7008b12ac022c071008b05f4022c1e9008b13bc022c24d008b136c022cf3f008b0d7c022cec7008b2074022ced9008b0d64022c4ff008b3cec022c389008b081c022c38d008b20a4022d0df008b04ec022cc49008b12fc022c253008b044c022c827008b2064022cffb008b232c022cbd7008b2f7c022c0f3008b025c022ca45008b2ed4022c0f1008b3d1c022c035008b00cc022c381008b0f54022cc31008b0814022c653008b0e5c022c075008b070c022c4d5008b102c022c04500b7100c02dc71300b72b0402dc13b00b7312402dc44700b707fc02dc28500b7043c02dc42b00b738ac02dc31f00b70d4402dc06d00b73a8c02dceb100b73b2c02dc1dd00b7136402dcdf700b712ac02dc07100b705f402dc1e900b713bc02dc24d00b7136c02dcf3f00b73b1c02dc35900b713fc02dcf3b00b70e2402dc38100b7081402dc39700b7135402dc09700b703c402dc03300b730c402dc03500b7121402dd02700b711ac02dc48d00b7116c02dc42700b701a402dc01300b7036c02dc97500b725e402dc4b300b712e402dc3cb00b70dec02dc3ad00b7003402dcf2b04bd0116620891c802f150c00bcc41002f30dc00bc8cb002f06f448e400b8016005e2c68c4a80172e84005c85f001730dc005cc410017232c005c5430017002c00bcc3d002f249400bc275002f2ed400bc421002f143400bc241002f12b400bc45d002f2acc00bc311002f15ec262400b8062002e87f800a802709b422c400b8956002e2a1800b9882002e61b800b8146002e09d800b897e002e242800b90f6002e795800b9742002e084800b880e002e813800b800e002e0ff800b821a002e715800ba1ea002e7d2800b821e002e10b800b9bee002e009800b864e002e58b800b963a002e5e2800ba1be002e623800b9ff6002e2bd800b8b1a002e236800b88d6002e1d7800ba136002e1df800b88b6002e751800b869e002e213800b87de002e1e5800b8282002e0dd800b84e2002e078800b84da002e1a2800b8686002e187800b8486002e5f5800b8972002e259800b9fbe002e608800b982a002e1d6800b924a002e161800b8016005e2858017844e3b62009c54300273104009cc37002712fc009c8cb0027004c00bc253002f207400bc57b002f005c022c403008b051c022c471008b150c022cc41008b30dc022c0a3008b12fc022c007008b0434022c8cb008b011402dc46d00b70efc02dc52d00b7109c02dc14105a5011605180458276011662480458a8601160038045986e0116623804593f6011652b8045878e011627880459862011603280458602011622d80458286011615e8045858e0aca00bcc411239004e2a180139882004e61b80138146004e09d80139892004e25f801390ea004e0038013821a004e4658013888a004e13a8013837a004e11c801386c6004e2788013895a004e6028013802e004e0a0801385aa004e13880138596004e03280138a9e004e17180139862004e0098045877e011615b804587de09b2018c543006330dc018cc410063232c018cc3900632074018c905006306f448e4017884e005e0d98017877e005e2368c46800f) (ReplayFast.packedGroup 6 0xae203802b89923042011cfa50047001c011c06700473cb4011cc41004730dc011c09100472074011ced9004738ac011c08d0047094c011cc3b0047314c011ccc300471264011cc310047197c011c58d0047312c011c7210047192c011c20900473124011cea3004730e4011c0a10047066c011c3350047150c011ca5d00471134011c16500470704011c22b004701bc011c3870047018c011c31b0047121c011ceb1004713dc011c35d00471364011cf3d004707b4011c0a3004704f4011c43b00470e54011c38d004700dc011c1750047437c011d0f5004743fc011c217004715ec011c3af00470d3c011c44b00470eb4011c2b5004740a4011cf470047008c015c38500572c74015cb1300570e4c015cc4700573fec015c4b100570e5c015c30b00570cdc015cecb00571354015c48900571024015c35b005710ac015c4db00570c7c015cf3900570d44015c38100573a54015c39100573ab4015c19300573b1c015c4d700570d64015c02906cd008e2a18023800e008e6208023986e008e0488023903a008e62980239986008e03380239876008e24c80239862008e32f80238b1a008e62580238e42008e52e80238c96008e226802382ca008e05180239872008e10480239892008e0378023827a008e0e080238456008e1c38023809a008e1298023866a008e03180238276008e01580238142008e0cd8023833a008e66580238af6008e46480238342008e278802397b2008e1ea802384de008e5d98023839a008e5f58023859a008e1a580238392008e0918023923a008e1098023816a008e17c80238082008a048c0070123314c048c58d0123312c048cc4101231c84048c543012330dc048c8c901230ffc48e408f980a023e1f6808f8862023e0b282da811b314c046c08d011f1634625408d986e0236620808d90520236003808d8a860236464808d8e4202361ff891c808f0a640614045864e011658e8045831e311a021c28500870d74021c4d900873cf4021c1ed00870e14021c20700870e34021c487008710ac021c31f00870d44021ce9500873acc021cecb00870d6c021c4db00873ce4021c38100870e44021c1930087135c021cff300870ee4021cead00873b1c021c359008713fc021cf3500870df4021c38f00870644021c4fd00873fbc021c0c30087402c021c3490087079c021c1df00870754021c42f00870dec021c17d008701c4021cddb00873774021c68f00871a442204031880200c66798402802f0b64625400b808e0faa003cc53000f163c003c587000f30dc003cc41000f232c003c543000f001c005c6e900171bbc005c4031239001e003800b9882002e61e800b924a002e61b800b9196002e5da800b88ba002e00580178a86005e2bd80178b1a005e6258017802e00c60d28031948a010a00bcc41002f232c00bc407002f042400bc405002f19e400bc425002f073c00bcb13002f2f6400bca4508fd001e2a18007800e005e00580179876005e87f8017a1ea005e61b80179882005e4658017842e005e0518017873e005e20380178ad6005e28c8017802e00c62bd80318b1a00c61d78031989600c61a78031878a00c66238031802600c60ad8031806201164928045976a01160d2804587fe01165ef804581e6011652280458f16011646b804588fe011604688a88063028c018c5430063001c018cc3b00630e7c018c56b00631464018cc410063101c018cc3700630984018c561006300c4022c58d008b312c022c3c5008b311c022c013008b054c022c155008b437c022c517008b005c022cdf7008b15a4022c8cb008b3d1c022c045011f30e4047c1f3011f112c047c3ad011f0874047c253011f015c047cffb011f3e94047c10f011f10ac047ce2b011f0c7c047c351011f01b4047c4ab011f01c4047c17d011f07a4047ceb3011f13dc047c4ef011f3b34047c1dd011f1364047c24d011f136c047cf3f011f3cb4047cf39011f0e24047cc3b011f0a84047c397011f1354047c381011f3b64047cc39011f07fc047cec7011f0d64047c4ff011f3cd4047c37d011f0804047c193011f135c047cff3011f4024047cfed011f4014047d021011f3a8c047c261011f0294047c1ed011f081c047c38d011f102c047c39f011f145c047c407011f3104047c8cb011f237c047c025011f016c047d027011f0e9c047c08f01230924048c31d01232c4c048d001012312cc048cfe901230dec048c4fd012310bc048c1910123075420f40579872015e19b80578666015e118805783ee015e081805780ae024616f809185d60c32047cc4b011f1214047d09b011f3fb4047d005011f4084047c215011f0c74047c29f011f4004047c4b7011f3fa4047c3a1011f13f4047d01b011f0644047c447011f07ec047c311011f077c047c091011f0754047c2a3011f01cc217405b9872016e037805b85d2016e1678334808b150c022c007008b30ec022c39f008b15ac022c519008b101c022c0170a7d00c66208031919600c64148031843a00c60868031877e0b5a00bc543002f001c00bcc37002f310400bc8cb002f028c00bc58d002f312c00bc3c5002f311c00bc013002f14bc48e401388d61162005c5430017002c009cc370027056c21a400b8a86002e051800b8016004e37480138cca004e61880138b1a004e6258013846e004e2528013812e))) (q (ReplayFast.packedGroup 6 0xeb4023c485008f426c023cfa5008f3db4023c1ed008f0e2c023c38d008f0e14023c393008f0e5c023c4d5008f018c023c139008f2f14023cb09008f2c74023c4b1008f3fec023cec7008f102c023c1db008f136c023cf39008f0e04023c391008f064c023c4d7008f3fcc023c079008f0f64023c81d008f3b64023c359008f13fc023cf35008f0df4023c38f008f008c023c191008f0dec023c4fd008f05f4023c047010b128408e407981aa01e603c8085847602165f3808585ca02160b5808588ca02160728085810a23c2031cf2d00c73a8c031c1eb00c70d44031c06d00c73ac4031c4f700c73a54031cead00c73b34031c1dd00c71364031cf3d00c70e14031c39300c70e5c031c4d500c707b4031c38b00c70e34031c19d00c7001c031c3b300c71214031c8cb00c70234031c54300c7018c052c3d7014b037c052c079014b2074052c441014b3b64052c35b014b136c052cf39014b0e04052c391014b064c052c4d7014b3fcc052c3b9014b097c052c37b014b05f4052c071014b0444052ce0f014b10dc052c4e5014b061c052c311014b1304065408798a6021e2c680879896021e6618087811a021e0cd8087833a021e61880879196021e20380878a86021e003808787fe021e21f808784a6021e40e80879032021e4138087810e029619380a597a202965e280a5963a029603d80a58766029621880a59546029654f80a586e6029611d80a597ce029617280a582d602960d480a591e2029628580a5817a029611580a5805e029607e83c8810f314c043c58d010f312c043ccc3010f0674043cc31010f101c043c08d010f150c043c007010f018c043c087014b03ac052cbc7014b295c052ca45014b11fc052c07b014b0ecc052c0b1014b01e4052c59f014b02f4052c17f014b3164052ca9f014b27d4052cc11014b0fcc052cbeb014b0594137408798a6021e2c680879896021e2c380878a86021e003808797b2021e5d98087814a021e1d980878862021e03c80879546021e54f808797f2021e0438c58814b314c052ccc3014b1634052c09f014b101c052c08d014b150c052c007014b3124052c07b014b01bc052c429014b04ec052c0a5016b0ba405ac26f016b054c05acbeb016b02d4063c6cd018f034c063c6d7018f1b44063cc59018f05cc063c079036102ee2c78c52808330dc020c40700830234020c0410177178c05dc1b51861018e0ce83d4808303cc020cc370083039c020c8cb0083101c020cc3b00830234020c5430083001c020cc53008303dc020c58d0083161c020ccc30083312c020c72100832974020c6b500830104031cc3d00c72494031c50100c7035c031c4c700c71a04031c3ff00c704e4031cb1d00c7094c031c81900c7209c031c79500c71264031c0ff00c702ec031c07b00c71bcc1924041986e0106073804191960106629804181ee01062c680419896010652e8041800e010639080418d6a010666180419876010604f804181e601062038041811a01062a18041873e010613280418156010614e8041923a01060ce80418082018e21f806387fe018e12980639032018e413806380c6031e58e80c780f6031e1d980c780ee03fa03dcc5300f7027c03dcc4900f710a403dc13b00f709bc03dc15500f7054c03dcbeb0049018e62980638b1a018e625806394ba018e00380638e42018e35a80638af6018e66180638b0e018e04f8063880e018e04680638a86018e031807b87aa01ee03d80c781fe031e62480c78852031e09d80c784de031e0aa80c782a6031e5f580c7816a031e01280c7818e04060698101814a316207fcc3101ff312c07fc43101ff2a8c07fca9f01ff10f40f040f7987603de04f80f7986e03de07380f7919603de20380f7811a03de58b80f7905203de170829c815730ec055c199015702ac14e40f38b1e314a073cc4101cf163c62940e397621202023c319008f05dc023c047075902be05780e382a223c2070c39709a9036e291825e81af310406bc92501af22d406bc50101af1c8406bc7e507fd033e2538c30819b0dd462540cb9c1e032e27285128193148c21740c591a2031646f8c128177101c05d408d98a602362c7808c8177040405dc2b1039502de62080b7903a30da053c15b014f1c6c053c46b08b100061d380018002029e254901e814b312c052ca9f014b27dc111408d987202362a1808d811a029662080a5903a30da04ac0951881028676384ae8137312404dcc3701372ed404dc1b901372f7c04dc3dd01372b0404dc21b0469025645982728123057c048c16105b9004e04f8013873e004e20380138a32004e2b58013878a004e0098c46811b3104046c08d0123232c61b408d9882023661c808d91fa0236620808d837a2472033c40b04bd018e52584c0800f001c031c58f18a5010647e83aa80473db4011c3b500470e3c2474007800e008e01180418b0e314a003c543000f30dc003c00700833104020c8c90083019c020cc3b00831bbc020c65500830a3c020cc3100832074020c4990083330c629402b8b3a3162011c54300473104011c0070047019c011cc3b004730dc011cc53004715ec011c58d0047330c011cc4b00471c84011ca5d00470244011c81d00471264011cc310047192c011c65f00471134011c24300470594011c02b0047008c61e402b86ea00ae5da802b924a) (q (ReplayFast.packedGroup 6 0x60c034caa300d32a7c034c27b00d3099c034cc5900d3013c034c7cb00d30ba4034c8f700d31b9447840639876018e0738063923a018e04f8063986e018e465806398a6018e04680638a86018e2c7836c808f039c023cc37008f20a4023cc3b008f027c023c8cb008f2474023c04700c7314c031c08d00c7150c031c36d00c70c1c09d404791fe0aea008c011008f15ec629401198a6004600880478b1a312a008d0ff0023314c008c047002330f4008cbb50023039c008c9250023150c008c21700230ebc008c08d0023101c008c04100233a8c008cc3b0023027c008cdf7002330dc008c8cb00233cb4008c4850023018c008cbd3002304e4008cb1700232c74008d0f50023437c008cffb00230d3c008c58f00231634008cfa50023426c008c06900230a24008c0850023099c008cc490023409c008c3f900231434008c0d100231da4008c3ff002309d4008c17900230a64008c16900230244008c3190023056c008c72500231c4c008ce2b00230eb4008c07900232abc008ca9f00232ad4008c32900230c5c008c309002308d4008c0810023050c008c7f5002301f4008c07f00230ea4008cebf00233b64008c22f00233844008c43b002101e65da80798a2a0e72034cc5300d330dc034c06300d32c5c034c58d00d3426c034c58f00d33e94034ccc300d3150c034c21700d30ebc034d0ff00d32f4c034d0f500d30d3c034cb1d00d33fec034cc4700d3437c034cbd100d304e4034c32700d31214034c04700d330f4034cbb500d3039c034c92500d30cac034c48700d30234034c40700d33a8c034ceb100d313dc034cf4500d330ec034c09f00d3232c034cf2d00d307b4034c00700d30674034c19900d3066c034c18100d312c4034c4b900d33b2c034c3ad00d30774034c4d900d33cf4034c38500d3081c034c38d00d301e4034cc4900d3409c034c3b300d3021c034c25300d32074034c81900d3209c034c50d00d31e2c034ced900d30374034c3fd00d30d6c034c23b00d301dc034c0ff00d3136c034c2a100d30024034c29900d3056c034c71b00d33ce4034c39700d305d4034c38100d31354034c33700d3102c034cff100d31034034d00900d3407c034c3a500d30a7c034c4b700d30e84034d01b00d34014034cfed00d3135c034c19300d30e44034cf6d00d323b4034c12500d33044034c06903c1021e81380879892021e7d280879e5a021e61b8087808e021e61e80878656021e2438087811a021e75180879d62021e27b80879876021e0cd80878962021e765808783ba021e26c80879e7a021e0f680879e8a021e1c28087840e021e1c680878332021e61880878302021e0ce80879ff6021e6238087890a021e5da808781ce021e49280879196021e2a18087800e021e1ff808784ea021e1ec80878e4a021e38980878ede021e3b98087847e021e22080878012021e0ba8087866e021e2048087881a021e04380a59db202961ad80a589b6029615080a59e7202961cb80a58702029626a80a59fe2029680480a5a03e02961d280a5853e029625b80a58742029680d80a5a00a02967f680a589ae02960c980a5872202967b680a591ae029606280a591be02961ab80a596ca029660880a58652029630b81e0810f150c1d8407998a601e666180798b1e01e604680798a8601e61b68079885201e61d1807984a601e6137807980f2142a031c40700c730ec031c09f00c7018c14e4085811a02162a1808586da02161298085903a0dba031cc5300c7011c031cc3d00c72ed4031c0e700c72494031c54300c730dc031c08d00c7101c031c8cb00c730ec031c00700c70674031c19900c7066c031c18100c70dac031c3d700c7094c031c81d00c7163c031c58700c7330c031c4c700c703ac031ca5700c72914031cc4700c7018c042c085010f3124043c3b3010f0294043c403010f2acc043cc11010f11fc043c8ed010d029600380a5989202961d980a5987a029649280a5919602962a180a5987a02965da80a591ae029623f808781620d5a042cc53010b10a4042c4fb010b09bc03ccbeb052d018e62980639986018e2c78063811a018e0c080638332018e0ce8063987a018e5da8063924a018e4658063880e018e2a18063800e018e23f80638006018e424806386ae018e04380638162018e38d8063876601ea023c04700c715ec62940479876011e203804781ce011e61b80479196011e0208047813e011e1cf8047811a011e14e8047833a011e05d80478306011e48e804786d6011e05580479862011e01c804784ce011e132804798a6011e2c680479896011e043804782b6011e38d80478276011e6248047899a011e023806385363d1a023cf2d008f0234023cc3b008f0104023c09f008f101c023cea3008f12ac023cdf7008f0e7c023c1eb008f0d44023c06d008f3ac4023c4f7008f060c023cc37008f039c023c265008f02ac023c29d008f099c023c039008f232c023c19d008f0dac023c91d008f02ec023c087008f056c023cc31008f314c023c58d008f312c023c71b008f04ec023cc49008f1334023c295008f3a2c023ce95008f3ab4023cecd008f0774023c4d9008f3cf4023c0bf008f001c023c3b3008f409c023ce2b008f1c4c023c725008f066c023c44b008f437c023c543008f085c023c3af008f43fc023c587008f43d4023c34f008f) (ReplayFast.packedGroup 6 0x23400dcc3b003700b400dc0430037233400dc04b0037004400dc5430037001c00dc7210037297400dc01f0037091c00dc0470037330c00dc58d0037006c01dc6b50077030401dc0630077094c01dc0b70077206401dc8270077126401dc795007701a401dcc490077011401dc13b00770cd401dc03b00ab0afc02a40638a86018e1ff891c8037012c00dcc3b0037023400dc54300371e6c00dc01b00c70ffc031c2fd1891015638a843e80a7014c02ac58d1895014e0ad8053811a014e61d805384c6014e01680538086014e46680538096014e00880538a86014e00380538886014e52e8053803e014e1938053986e014e1e28053808e014e0768053988e014e661805380aa014e077805380c6014e1298053816e014e40c8053904e014e3ca80538932014e03480539892014e03780538852014e022805384fe014e19a805380a60c8a034cc3100d31ad4034c3b300d310c4034c07700d32a8c034ca9f00d310f41de40638a86018e0ad80638086018e46680638096018e1ff891c80ab010c02ac8cd00ab004402ac01f00ab091c02aca5d00ab110c02ac15b00ab012c02ac54300ab30dc02ac3c500ab1e6c02ac5e300ab311c02ac3ff00ab023c618404b8b1e314a023c8cf02d9010e62980438b1e310200acec7002b0e6c00acebf002b3af400ac01506f50106804804184663fea01cc15b0073055c1ff4011802200e62bd8c528023004401ccc4b00731634629401198760046203801181ce00460208011923a00460088039806a00e604f8039986e00e64658039808600e63c480398f3600e601c8047976a011e023804b809601561fc805584ce0882025cc3b0097027c025c18300970a6c07a4047812e011e2a084c680733cb401cc0e7007330dc01cc0430073023401cc4070073010401ccea30073004401cc78900733a3401cc0470073409c01ccc49007330ec01cc91d007300d401cc09f007330f401ccf4700730e7c01cc183007302ac01cc29d00733db401cc039009730c4025c19b0097175c025c5e900970364025cc4700973fec025c81d00973b64025c48700973ac4025c4f700970d74025c4d900973cf4025c1ed00970e14025c20700970e4c025c399009737dc025c4ab009707ac025c35100973a54025cead00973b34025c35b0097136c025cf3900970e04025c39100970654025c4d50097102c025d09b009720a4025c44b0097437c025c82700972064025c4850097150c025c21700970ebc025c8cb00970234025cc53009743fc025c58f0097161c025cfa5009743d4025c19300970d3c025c4d700970eb4025cff300974024025c04b00ab253402ac8ff00ab38ac02ac06300ab3afc02acebd00ab12c402ac8d900ab1f3402acb9f00ab384402ac05500d3033c034c08b00d303a423940639fe6018e80480638002018e84d8063890a018e763806386b2018e27f80639e6a018e1be8063871e018e0c8806389fa018e7f780638346018e1818063888e018e220806383ce018e551806383be018e218806383aa018e0758063948a018e1888063885e018e0658063819e01ca025cfa50097121c025ceb100973b34025c35b0097136c025cf3900970e04025c4ab009737dc025c08d0097150c025c52f0097100c025c0f10097012c031c71300c71c6c031c3ef00c71104031ce2b00c7044406d40438082010e7518043986e010e02380439892010e0318043987a010e81380439876010e0738043923a010e2a18043842e010e1d780438022010e04f80439196010e796804398a6010e87f80438b1e010e2c680438b0e010e1ff8043837a010e84d8043a1ea010e0ad8043869e010e0348043a1be010e021807d987a01f601a807d91ae01f603e807f892e01fe3c784c68087232c021c179008738ac021c3ff00871c94021c15b008706f4021cfa5008730f4021c32b0087121c021ceb1008713dc021cbb500873d14021c485008700d4021cdf700873db4021c27900873b64021c35d00871364021cf3d00870e14021c39300870e5c021c4d5008701f4021c4c70087038c021c13900871e3c021c3b500870fe4021c8d50087211c021c8d300870b74021c23b00870c64021ce1100872d9c021c043075901f661e807d976a01f604b807d81d601f6522807d81f201f623f807d909208f2034c8cb00d3150c034c58f00d30ffc034c71300d31c94034c1bd00d3330c034c58700d33124034cb1700d3141c034c9ff00d306e4034cab300d32aec034c39d00d32df4034c8fd00d30864034cc3100d33334034c09b00d30eec034c0830469018e04680639876018e203806381ce018e0208063923a018e0088063806a018e04f8063986e018e465806384ca018e05580639862018e2f48063988e018e2a1806398a6018e2c780639986018e0bc80638a86018e62980638b1e018e10e806381e2018e13d80638832018e1378063809e0502023c08d008f30ec023c407008f039c023c011008f00d4023cc37008f150c023c06f008f011c031c4c300c7018c034c25300d32074034c81900d3209c034c49900d308b4034c2f100d330c4034c19b00d30604034c5d700d317a4034cc4700d32474034cc3b00d3314c034c42900d309bc034cbeb00d30184034c17500d3114c034c47700d30a5c034c1a900d3014c034cc3d00d3303c034c27f00d30e7c034c26500d3)))) (q (q (ReplayFast.packedGroup 6 0x12ac007cdf7001f07ac007c351001f01b4007ced9001f38ac007c043001f1634007cc4b001f0044007c3c5001f3fec007cc47001f232c007c485001f426c007ccc3001f0554007c153001f0874007c253001f1264007cea3001f3ac4007c4f7001f0d74007c4d9001f3cf4007c385001f0e4c007c397001f1354007c40b001f0024007ca45001f293c007c001001f032c007c427001f1464007c0a9001f01c4007c07b001f09bc007d027001f05f4007c1e9001f13bc007cecd001f0054007c35b001f0d64007c4db001f13fc007cf39001f3cd4007c381001f0df4007c391001f0e3c007c193001f0644007c4d7001f13f4007cff3001f3fbc007c379001f4024007d011001f111c007c349001f0174007c075001f079c007c31b001f033c28d4001949e00060f68001871600061c680019ff600060f5800186a2000603680019d62000627b800186ba000626c80019e7a00061c28001872600061cb800189aa00062058001988e000629c800180e200060be800183d2000627780019d9a000600a800186b600061ac800189b6000627f80019e72000679a8001870200061be8001872200061c78001832600060c8800189ae000627e80019fe600067f78001a012000680280018002003e1a4800f8076003e810800f83ce003e15c800f83be003e800800f83aa003e7f4800f9fc2003e7ef800f866e003e19c800f865a003e0ba800f803e003e217800f86f6003e039800f9d1a003e745800f819e003e0e8800f8546003e0e3800f8622003e62b800f800a003e0078170803f3afc00fc2031d7900267b6800983da00261c58009871a00260f5800986a2002603680099d62002627b800986ba002626c80099e7a00261c28009872600261cb800989aa00262058009989600262428009a13600261248009829a00265898009896600261da80099d2a002600f80099d960026756800982ea00261ad80099d8e0026004802389b6008e1ac80238476008e79c802389fe008e25080238702008e79a8023823a008e1c8802386fa008e0be80238326008e1bd802389ae008e7f980228027314c009c5870027010c009c58d0027312c009c01100270094009c32b00272494009c1a500272ed4009ca450027293c009c8ff0027012c009cfa500273cb4009c08d002707fc009c285002730ec009c01b0027027c009cea3002737dc009c4ab0027093c009c351002701b4009ceb100273b2c009c1dd00271364009cf3d002707b4009ce9500273ab4009c24d0027136c009cf3900270e24009c20700270e34009cc530027161c009c04300271634009cc4b0027150c009c01100270f14009cffb0027311c009c39f002715ac009c5190027029c009c8cb00270ffc009c81d00273b64009cec700270d64009c4ff00273cd4009c38300270814009c39700271354009c40b0027094c009c02d0027098c009c44b0027437c009d0f50027085c009c57b00270ebc009d0ff00270d3c009c3ad00271584009c04500270664009c10f002701c4009c26100271214009d09b002738ac009c013008f05f4023c155008f054c023c37b008f015c023c42f008f3fc4023c1d5008f4024023c433008f0004023c201008f064c023c4d7008f3fb4023d005008f4084023c2b9008f4004023cfe9008f13f4023c191008f07ec023c355008f033c23f40258086009647f80258086009602580259876009600d802598a600962c380258b1a009662580258a8600960088025878a00966238025873e00962b58025813e009628c8025814e00964658025811a00962bd8025805a00962b08025923a00961ff8025903a009676c802584a600967d280259e5a00960ff8025850a009675180259bee00962558025849e00961a8802580da009675880259d9600960ee802589b2009679e802583da00967a38025870a00961038025871a009613180258896009686f8025a1ea009610b8025875e009687f8025869e00961d68025808a00960cc8025986200960ce8025821e0096038802584c200967fd8025890a009684d8025998600967158025802600960be802582aa00960a9802583d200962778025849a0096763802589b6009615080259e7200961cb80258702009626a80258816009602b802586b200967f8802589fe009680480259e6a0096000802586fa009610080258326009626b80259fda00968028025a042009610a80258572009614f8025a002009625b80259fd2009627e8025832200960fd802583be009646f802580b600960ea8025804a011e8138047885e011e1d0804786f6011e0398047a036011e74680478966011e0678047888e011e3c5804792ea011e1ef8047862204da022c1bf187500ee623803b9ff600ee199846280533cd4014cead0141006e00d8029987a00a6008802998a600a62a180298b0e00a62c680cc803f07b400fc285003f0d7400fc4d9003f3cf400fc395003f0e3400fc06d003f3ac400fcecb003f0d6c00fc4db003f3ce400fc389003f0e4c00fc397003f135400fc381003f0e4400fc193003f135c00fcff3003f0ee400fd009003f000400fc051003f0cdc00fc31b003f3fb400fce95003f401400fcead003f408400fc31d003f3b1c00fd001003f0d6400fc0291fd1006e629801b8b0e006e629801b9876006e04f801b8036007e2c68c4a803730dc00dc0530037) (q (ReplayFast.packedGroup 6 0xf3a022c0a3008b027c1e7404386fa010e21980439e8e010e0ea80438656032201fc8ab03a500f6070806680770ebc01dc543042d00e604f803989a211b2018c2c1041d007e142801e805b13dc00f402780da3aca012c06d1d61008e0be81e8803f0d7426c401b83b6136a00ac35b09b5004e2828c40802300c4620400f827630d2004c66d08a1000661b800198a60006004800180860006000800f9052003e025800f8a86003e465800f82f2003e684800f804e003e1468c4a80130024007cc4b001f163462940098012003e021800f8002003e414800f8096003e2a1800f9196003e0de891c8013010c004c001001320a4004cc3b0013027c004c04b00130044004c08d0013150c004cb170013232c004c009001f314c007cd09001f0874007c36d001f0ffc007c121001f3124007cc31001f06dc007c587001f0924007c03d001f0224007cab3001f0b14007cbe7181d00262bd8c52800330dc000cc53000315ec000c58d0003312c000c5870003330c000cc3b0003027c000c04b0003010c000c01100030234000c5430003001c000c8cb00030024000c001001f30f4007c925001f0694007cbb5001f0254007c291001f100c007c52f001f2acc007cbdf001f1264007c483001f04ec007c079001f2c4c007c79b001f1e54007cc49001f0344007c23b001f03741d940018012000662980018b0e000602180018b1a000662580018a8600060088001878a00066238001919600062bd80019876000600d8001813e00060258001801e000648e80018a76000620180018a5e00060de80018906000623680018182000600080139e8e004e0d28013976a004e5228013949e004e559801397be004e23f801380f2004e3c5801384fa08ea007cc3b001f006c007c09f001f314c007c009001f161c007c043001f1634007cc4b001f150c007c011001f0f14007cc47001f012c007c39f001f15ac007c519001f029c007c03112390026021800998a600262c38009919600262bd80098b1a00266258009802200262a180098012003e61e800f924a003e22a800f834a003e5da800f948a003e527800f97be003e589800f801e004e23f80139092004e0598013835e004e1a0801385ca004e5f380ae801f150c007c011001f010c007cc53001f161c007c8cb001f15ec007c009001f30f4007cbb5001f2f7c007c1a5001f2494007c58d001f312c007c04b001f30f4007cbb5001f235c007c8df001f125c007cc11001f1e2c19d400998a600262c38009808600262c68009989600262a18009802200261e280099ff6002646580098af600262428009842e00261d78009a136002687a80099986002686f80099876002600d8009813e00266fb8009809600267d280099e5a00260f68009811a0026255800984c6002601680098896002600980099eda0026684800991fe002647e800983d6002687f80099c56002676c800986a200261a7800980da00261d68009800200267a380098656002622a8009834a00265da80099d2a00265228009949e00265ef800988fe002675980098196002658980099092002627b8009876a00261ae80099d96002626c800989de00261ad80099e7a0026763800989b600261ca800986b2002679c8009871a002627f80098712002679a8009872600261c18009872e00261c8800989aa00260c980098816002626b80099fe6002680480098012003e1ff800f8072003e559800f85ce003e03c800f8536003e152800f9922003e155800f882e22a2004ced900131264004c0cf00b1000661d80018036000604f8001811a00066298001805a000613180018896000686f80018b0e000687a80018a86000610b80018af600061d78001a1fe00061a78001875a000625580019bee00060f5800186a2000603680019db2000671580019eda000602180018b1a00066258001802200061e280019ff600066238001919600062428001a136000602580019f4a0006796800183da00060038001871600061c68001801e000623680018242000605c8001802a000614a80019d16000674a80019d66000627b800186ba000626c80019e7a00061c28001872600061cb800189aa00062058001803e000614e8001833a000675180018012000604b800181e2000601a8001807e00060938000803f006c00fcc3b003f027c00fc46d003f0a5400fce8b003f314c00fc08d003f04ec00fd027003f048400fc46b003f38ac00fc4ab003f163400fcc4b003f121400fd09b003f37dc00fc04b003f3e9400fcf2d003f15ac00fc519003f050400fc111003f0efc00fc17d003f013400fc4ef003f0dec00fd011003f3b3400fc35b003f136c00fcf39003f0e0400fc25f1d45005600d80159876005604f801598a600562c38015808600562c68015989600562a18015802200561e28015988e005623680158172005604680158242005671580159eda0056016801584c6005625580159ff600564658015890a005684d80159bee005602580159f4a00567968015830600562b580158a320056751801585aa0056004801580be0002007c04b001f3e94007cf6d001f3cb4007c1ed001f0e2c007c38d001f30ec007c01b001f027c007c08d001f314c007c02d001f098c007c44b001f437c007c587001f43d4007c543001f085c007c57b001f0ebc007d0ff001f0d3c007c3ad001f) (ReplayFast.packedGroup 6 0x2600280098072002620c8009800e002661b8009803200261298009803a0026620800980b6002661c8009897e00260368009801e00260128009809a00260008009801a0026004801b805e0152006c001001b230c006cc53001b0274006c033001b03c4006c3e7001b0174006c043001b1c6c006c3cf001b2e8c013400998a600260b28009803a00266208009986e002600c800984a6002602d80099872002625f800980da00260078009804200260008009809a0026618800980120036000800d9186003602b800d80aa003648e800d834e003619e800d82ee0036420800d91da0036475800d848600361f28128800b314c002c007000b0074002cc41000b30dc002c019000b094c002c05b000b30e4002c4bf000b01b4002c001000b230c002c005001b09bc00d4005803a00160078005803200166208005986e0016629800584a6001602d80059872001625f800580da0016002800d9bee0036255800d801a007e003801f8042007e5f5801f80da007e000801f9882007e461801f809a007e02b801f80aa007e176801f923a007e0d3801f808e007e017801f867a007e1e7801f82ee007e475801f9746007e121801f8252007e53f83e4801b3cac006d0ff001b015c006c03b001b314c006c587001b43d4006c34f001b001c006cc37001b0064006c253001b0074006cc41001b016c006cc39001b12fc006c06d001b3b64006c829001b437c006c819001b209c006c025001b426c006c021001b0134006c485001b0004006c8c3001b3e94006cea3001b3db4006c055001b0bb4006c91d001b006c006c1a7001b00bc006c33d001b0f3c006c71b001b1c4c006c26f001b0ed4006c177001b0c64006c841001b2e8c006ce2b001b008c006cbeb001b0eb4006c243001b04a4006cc31001b303c006c197001b09a4006cb65001b23cc006c01f001b1b4c015400598a600162c38005800e0016620800580b6001661c8005897e00161298005800200164618005809a001602b8005801a001604f800580ea0016137800588da0016618800597d60016004800580aa00161768005923a001602380058e3600160358005821600160b9800585aa0016002802980a200a61df8029806a0c4a00cc01d0051003e00e800f8052003e629800f986e003e624800f8852003e046800f80de003e003800f897a003e010800f8002003e00e800f9882003e461800f809a003e129800f80b6003e12b800f80da003e02a800f85da003e48e800f8036003e297800f8e36003e137800f801e006609f801985a200660278019808a0066049801983120062014cc4100530004014c0550053247414940218002008600e80219882008661b802198a6008601080298e9a00a661c8029897e00a6036802984a600a6029802985262472012c58d18a5008661b8021803a00860008021988200864618021809a008602a802185da008648e8021961200865d8802180ae008662980218002008600380218b0e008601f8021895a00864208021948a0086527847e803b163c6294019987200660008019974600665d0801980ae00666298019885200661b78019866a00660378019899600660078019806e006609f801984e200660108019809e00661408019803200765f5801d80c200760e4801d8ab600762ae801d8422007608d801d8062007600e8118804701940fe4015804a0056016801586be005679e8015872a00561c680158046005675680159d9a005600a80299e7200a61c48029872600a60708029881600a61c08029872200a601e8029884600a62918029818600a60248029882600a61da802980520e3a02fc09d00bf01940a140578af6314a025c4f5188d011e5f580478002011e4208047807e011e0f280478ca6011e16882508083312c020ca5d09cd00be462802f8eae0a0a013c05f004f09ec013c003005d006e023801b99fa012a00ac0150037006c013ced9004f0bcc763401f803e009e21580278a6e009e03880278046009e01380419d96010600a80419e7e010603980419d5e01067638041895e010679d8041871201061c9804181c201061af8041872a01061c68041885e01060ea80419e6e01061c180418722010621180419fe601061dc80418082015e014805780ae018e0398063885e018e0ea806383be018e1aa806386563d1a015c2a3005700ac0e8404386c2010e483804280b30164031cc3d00c70004031c54300c7018c034c05900d3094c034cc3d00d3314c034c08d00d312fc034c00700d330dc034c06d00250176032804280b3163c629404b880e017201fc04b0679004e00080139882004e02a8013807e004a029c05500a7314c029c0691881004e02c8012809304b4024c13500a500fe461803e8087010c61a403f80aa00fa01ac15b0069002e024800a80eb016c24c406d82260002034c24b0001019e20884b480c73104031c8c300c723ec13b405f94be017e1fb8c4a80bb00341fd404388b6010e05680438132010e0818043883204fa014c023005300a4021405591fe015647d805480b7207461b405998820166614804c80af079c02bc1fb0a4d01560008c3480a706b461b40419fe6010201ec38d007901461f7805198e601461f38051877e014604980fa809b314c026c58d189500d601a804d8d4a03c201fc03f009b20dc025c06b1111011e2038047801a))) (q (q (ReplayFast.packedGroup 4 0xe00e8003809a000e0028003988e000e4fd8003986e000e01280039882000e52b80038516000e00c800380b6000e61c80038096000e61880038046000e0b280038082000e6298003897e000e12980038452000e4a18003929a000e04e80038366000e21380038832000e180800380be000e58e800380b2000e00080039186000e001800982e20026005800997b200265fc8009867e0b3a002c01d000b3104002c059000b0004002c8c3000b0134002c00500131c841764005986e001600e8005800a0026620800998a6002600c800980b6002612980099872002625f800980da00260038012800b3d1c002c01d000b3104002c4ab000b37dc002cc37000b314c002c019000b094c002c05b000b30e4002c4bf000b01b4002ced9000b20a4002d0df000b003c002c025000b426c002c021000b015c002c04d000b1214002c001000b230c002cfa5000b3a8c002c03b000b43fc002c007000b161c002d0f5000b0d3c002c005001310a4004c427001300e4004d02700133cac004c009001b3db4006c055001b0bb4006c91d001b019c006c1a7001b00bc006c33d001b0f3c006c71b001b05dc006c319001b2104006cba3001b38ac006cbe7001b0a64006c3ad001b090c006c489001b3044006c071001b2f1c006c015001b06cc7fd400998a6) (ReplayFast.packedGroup 2 0x600080039882000e4618003800600160ad82ec8007314c001c01d00073104001c0190007016c001cc390007003c001cc3700070094001c04d00070004001c0050007311c001c04b0007295c001c28b000730c4001c02300070594001c1b300072a4c001c003000f005c003cba3000f001c1054003801e)) (q (ReplayFast.packedGroup 1 0x163c629400198a600066208001986e000600080038a86000e2c7800380aa000e008891c80030004001c58d1895000638d8001986a00062a18001803a) (ReplayFast.packedGroup 0 0x10007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x9200000000000000080000000000000200020000000000001100010002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x9200000000000000080000000000000200020000000000001100010002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x9200000000000000080000000000000200020000000000001100010002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 40, 56, 60, 113, 129, 187, 249, 252, 255] 0x9200000000000000080000000000000200020000000000001100010002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
