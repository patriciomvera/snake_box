import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5602c)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c53867)) (.fork (leaf 0x1e61cc29833) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda13425845) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd219c32863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023c4778b1)) (.fork (leaf 0x15224444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdbdb024a)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x106a0b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcbd9031e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x102145) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11018f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10915f) (leaf 0xe6dc6250)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2744681d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc4581300)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1da1b42682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13a2344580d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xe0dba372)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b23544c859)) (.fork (leaf 0xf61b43584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844e891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239462865)) (.fork (leaf 0x1e61d439833) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11a804)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2744c895) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xed5d3254)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b634c49853)) (.fork (leaf 0xee1a433827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x79072)) (.fork (leaf 0x17a2844e88d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d439865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1e638c69873)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdedb624c)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x122814)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac738e3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16228448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe95cb252)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2844f897) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239464869)) (.fork (leaf 0x1ea1d432855) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc7d8830e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2444788b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc037e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xea1942a845)) (.fork (leaf 0x1662ac51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x2022043c861) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x124898)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61cc31833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb7d68236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f470881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf0dda256)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x6a054)) (.fork (leaf 0x1b22844c889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b846))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x11d88a)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf61cc35863)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1922a444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdcdb224a)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021e42c839) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcdd94242)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d639c71863)) (.fork (leaf 0x1021c43786d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe7dc8250)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ce19c23827) (leaf 0x12f82e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c64869)) (.fork (leaf 0xf21d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc658523e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023846e8a1)) (.fork (leaf 0xe21bc2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2744680d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe2dbe24e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1722dc1c837)) (.fork (leaf 0x14e29451883) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da394668ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x101153) (leaf 0xd5da4246)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1da39462865)) (.fork (leaf 0xee1cc31853) (leaf 0x139842))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb5d64234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2644b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xeedd63aa)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 10 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235462895)) (.fork (leaf 0xee19c31847) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d439855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3345688d)) (.fork (leaf 0x1722a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2444688b) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdfdb836e)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xde19c17827)) (.fork (leaf 0x1822844e899) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021f43d86d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd1d9c244)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x109147) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2644a893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeb5cf252)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1dc39837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc9d8c240)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d6394718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1288a0)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x133836))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde1ac2784b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd95ab248)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12c828)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c69853)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x5b036)) (.fork (leaf 0x1422644a889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de39c63867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xbdd742e6)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10b13f) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x15226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdc5b124a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d21e434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e434859) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x121892)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d639c718c3)) (.fork (leaf 0x10716f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11518f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe75c7250)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ce1dc33847) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x18620c21803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11f80e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023846f8d9)) (.fork (leaf 0xe21bc3582f) (leaf 0x13583a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2744888d) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12789e)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844e821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd4da2246)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xf61dc39853) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb4d62234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee5d5254)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ce1a433847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d439835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b85f)) (.fork (leaf 0xe21b43284d) (leaf 0x110619268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1101a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e634c59873)) (.fork (leaf 0x1962ac45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdf5b736c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21e434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xea1941a825)) (.fork (leaf 0x1822844f891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x104a07) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da39471865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x105147) (leaf 0xb0d5a2b2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xea5cd252)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21dc39837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x120810)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x148689288))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe45c1380)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ec35863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd85a9248)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61cc29833) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8d6a236)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x20238460881)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf1ddc256)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 14 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1a433827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x72064)) (.fork (leaf 0x1ba2844e895) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x128649276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbfd782ee)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac3282d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdd5b324a)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21a432829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc214427811) (leaf 0xced96242)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c436851) (leaf 0x13783e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1822c456831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x129822)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x19222424809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc758723e)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac3382f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe35bf24e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba15426845)) (.fork (leaf 0x16629451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2022043e879) (leaf 0x13be70280))) (.fork (.fork (leaf 0x108153) (leaf 0xd65a5348)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61dc39853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6d66234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e27c4c897) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12b8a6)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35462895)) (.fork (leaf 0x1ce19c31847) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1cc32855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1da1b43284d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744688b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe05b9370)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744c821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021f42e83d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0x1e61d439863) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb2d5e2ba)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12a8a4)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c63897)) (.fork (leaf 0xd219c32849) (leaf 0x130830))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e27c4781f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ee1dc39837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcad8e240)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d639471863)) (.fork (leaf 0x1de1bc3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1be36c678cb)) (.fork (leaf 0x1da2c45688d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe65c5250)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1161ef)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12589a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x87)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf3de0258)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x5702e)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbd5732e4)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb035e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43b869) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x121812)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x11318f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe6dc638a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3746a855)) (.fork (leaf 0xee19c23827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a473869)) (.fork (leaf 0xea1cc2a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc4d82302)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x116a2b)) (.fork (leaf 0xe21bc3584f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x109159) (leaf 0x12781e)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61b43582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x720dc1a833)) (.fork (leaf 0x14227448821) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d239452865)) (.fork (leaf 0xf61dc39863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb4561234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xeddd4254)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xd219c23827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d439855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1da1b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023fc4087f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1e638c59873)) (.fork (leaf 0x19623c45883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdf5b724c)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21a432829) (leaf 0x131832))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x102a03) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x122894)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e63ac71863)) (.fork (leaf 0xee1d439863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc738e3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16625449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe9dcc252)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c698c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2844f88f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239454869)) (.fork (leaf 0x1ea1d432835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19e2444788b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe45c124e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10a13d) (leaf 0xde19c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba15429815) (leaf 0xd7da8248)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61ec39863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb8569236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c460881)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf15db256)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c69853)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x6b056)) (.fork (leaf 0x17a2844e895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbf57723a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239434865)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11e23445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xce595242)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c437831) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d239c728e3)) (.fork (leaf 0x1622b454831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224447889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc838e)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x15222414809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1d432855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc6d8623e)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023846c8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2744680d) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe2dbe37a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61bc3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20230440841)) (.fork (leaf 0x15629451883) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043f879) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x103153) (leaf 0xd5da4346)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea39452865)) (.fork (leaf 0x1e61dc39863) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb6565234)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2644b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x10a163) (leaf 0x12b826)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xce18c23827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f44e895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d439835) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xda1942682d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2444688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe05b924c)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c64859)) (.fork (leaf 0xf61bc3686b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844e899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021f43d83d) (leaf 0x140850))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd259d338)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xea1cc31833) (leaf 0x138840))) (.fork (.fork (leaf 0x10c147) (leaf 0xb255d2b8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2744a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12a824)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21a433865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac5586b)) (.fork (leaf 0xee1cc33837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1da2b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe5dc4250)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61ac2582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd9dac248)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de3a4738c7)) (.fork (leaf 0xe618c29833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba56d236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12c8a8)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x5d03a)) (.fork (leaf 0x1b22644a889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x11d80a)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10ca17) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b1360)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e434839) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcd593242)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d639c718a3)) (.fork (leaf 0x108a0f) (leaf 0x118629450))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x12223c46889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe75c738c)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ce1dc33827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23a473869)) (.fork (leaf 0xf21d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11f88e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023846e8d9)) (.fork (leaf 0xe21bc3384f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe25bd24e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61b43582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd55a3246)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb5563234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2844e81d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1d439865) (leaf 0x13c848))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21b42682d) (leaf 0x110619430))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdfdb824c)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10c17b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd159b244)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61d439853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x107147) (leaf 0xb155b2b4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619431843) (leaf 0xeadce252)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfe1dc39867) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x120890)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de39c678c7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148689510))) (.fork (.fork (leaf 0x10815d) (leaf 0x128820)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd8daa248)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb956b236)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148860))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf25dd256)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xee1a433847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x73066)) (.fork (leaf 0x1422744a81d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12681c)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21c434865) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f89d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcf597242)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1378be))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1622b448831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16224446889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1298a2)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23a472869)) (.fork (leaf 0xea1942a835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc758730c)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10f18d) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe35bf37c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xda19426845)) (.fork (leaf 0x16629c51883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2022043c871) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215429845) (leaf 0x124818)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc31853) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11b806)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf05d9256)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba35462855)) (.fork (leaf 0x1ce19c31827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c72869)) (.fork (leaf 0xea1cc32835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2744688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe0dba24c)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61b435863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844e891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x123816)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61d439853) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb355f2bc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xecdd2254)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xd219c32829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcb58f240)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x10d18f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xe65c5388)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023c4778e9)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdb5af24a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de3a473867)) (.fork (leaf 0x1e61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbc5712e0)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x4f01e)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf45e1258)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28e0518a050bfa282a227c7490d5a113a230c5071421116e4418624889f169c4b086c088930bdc179826e888f100420480e3087a0a0a222ca0302c612b4171441185f61042221ca05139e1c3221dc163085510e65028157047510a6505879d1081109e4248ab9108d109650589cb0fda2102211c1d71405108646588cd04ed10764e58a10882f14f44ee8a04882b213c429828488230be4137440d940a14ec050823087f703fc080828287eb281411d8a5b046d0fc61b2836304dd0bb63f482ec87db0ef41f5c7e910d50fa61a0834705050f9675f8ece85cb0b9467a43cf85ca33ca1e4c2e519e10f1e1728cee878b0b94676429d853a30121d5c29d18050e9e14e8c0087470a745ff43a1853a2ff20b3c16717ed0e560b38bf48727059c5f9437f82ce2fc21bec16717dd0a961528bd886f70a945eb4379854a2f521bbc2a517a50dd61528bd086d3002c5e442dd85ba2de21afc2dd16ed0d6e16e8b74867f0b745b942a985522d62160c2c116910cbe1608b4685a30b4459d42a385a22ce214fcb2b053e0a8c58e432d853e2c62194c9f90f1d0c864fe85b8859f27ec167404793ee011a181c867157a21aa180c7a112110bbe40082ed911e219205ac0b504dd0bae07b89fe85d3342468582e78f46282a172cce9000233aa171c1d314050b8602e8a0285bf233c468827680cf0c54033831c85b31b1c54a86c4857f2d445a980998bce026450442bb8bf6282a152cbcd05162f3a0b3cbeb17da0596501816502ce28143488a0e85432f6c5298bdc853b2fe41478bfa85372ee45db8a4b171d002e5be800b05b60b745d9829b16d22de45c4800b05ba0aa45d9829b176a2e6c5ce8b8f170a2ddc16f8b6685372e945d18b5f148e2d82005c2e105c60b745bd82db16da0b645ae82c1169e0afc14e82a1054a0aec14d800b1d9a3b2c56f400b80162bb214dc29b15f50aee15d8b04854b0a9458942a185422c8a14ec29d16650afe15f8b4085c72df45c642e185ba0b6c1548b9f17422e3c5be8b8916f22dac16fcb5916a229045a9429f853e2c1c1438b08853f0a7c58542dd96de0a345b842db85520b645ad42a985b60b7415482a3053e2cb45978b2716362c7458b8b0b03622c2216ec2d116790b6e1608b4a85b30b6416882bf167d0b661608b4c85a32cd40018b3685832d0c1448b44857f0a741548b30853b0a8414e8b2085430a941508b10854b0aec1528b0285770aec15f8ecb1d922b7215fc00b15d50aee14d8af885530a741518b1e853b0a8414e8b0e85430a941508b00854b0a941548ec91d8e2b6a154c00b15d10a9614d8af685470a7414f8b0c853b0a8414e8afe85430a841518ec71d8a2b62151c00b15cd0a8614d8af4853f0a7457e829f05423b0c7608ad48543002c571429f85362bc214ec29d053e3b147618ad6853f002c572429d95e60a6e4fd8aee801727dc570400980122a4c005429980122a44005429780122a3c005429380122a340054291801229fc0054007801229ac0054005800a28b4003428f800a28ac003428d800a28a40034003800a289c003400180022894001428b8002288c00142898002288400142878002287c001428593fa27e450c428393f627dc50b427793f227f450a426f93ee27ec5094269801627cc004426393da002a128c9eb0015093e452800a849b1ecc003424b8f5e001a124c779000508ae3bb800284531dd400542278ee6002a112c6a1000d084634d8006841f1a5c00341fd8cde000a0fdc66d000507463018006839f17fc00341c18ba6000a0dfc5d1000d06f62e780068377172c00341b98b92001a0dbc5c7000d06ce2c780028363162c00141af800e162400241ad800e161c00241a5800e161400241a1800e160c002419f800e15fc0024199800615ec0004197800615e40004195800615dc0004193800615cc0004191801215c40054185801215bc005417d801215b4005417b801215ac00541798ac600220bbc561001105d62ae800882e7156c00441718ab200220b7c547001105b62a1800882d7132c0044169899200220a8c3c70011053e1e28008829b0bbc002414b85da00120a3c2eb000904ee174800482630b9c002412d85ca0012095c2e3000904a61708004824f0b7c002412585ba0012091c2a5000104861518000823f0a84000411d853e000208dc29b0001045e14b800082230a44004410f851e0022078c28b001103be0bd800481db05e400240e782ee0012071c1750009037e0b9800481bb05c400240d982de0012060c16d000902fe0b58004816f05a400240b5825a0002059c127000102c60928000815f048c00040ad816e0012055c0b5000902a60598004814f02c400240a5815e001204bc0ad000902160558004810302a4002407f814e001203ec0a5000901ee040800080f301fc000407780fa0002039c07b000101c603c800080df01dc000406d80e60012035c071000901a6037800480cf01b4002406580d60012031c0670009017e0328004806b018c002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x4153467d905a282233cc28b025d0e0e1c18a08870f0e1c5044389871228221c6c38d14110e2e1c58a088ce70a2404144cf850e00c20ecc1d914050bc600282f0885b10b45074435886a283a219c433141d10c62188a0e85270a4c26741d583aa280a03ac00300e90a561458672846b08d45024237846e2812119c2331409001e0038294847308e45024677853227a233ac847141519c64208a0a8cdf26745084009801227ba336c997142119ae4cf8a108cd3266c50846679332284207ac0f513fd03ce07989fe8a0b141450846458c8a27fa213c4271415199614485d48c8319044ff46478c8e27fa321c64313fd15a63998a0686f31cbc503435b801215a2168c37906b62f0414d8bb717722f0c3298ba517522e4c5be82d086b70d6c332835b16fa0b445ca8b7f067e175c15f832f054617fc1968b1514662c5a332cb8f17262df416846619b5e15746d8465f940e1d242b9465b90fa0c0a32cc2fd05fe09ba32bca11139a1ba42e5442585960b242128a0e8cab1d142f286288ca3280c0c5815d05c5193e4328abb10d519361ea826e81f303e44ff45ff8bfe2ca2253c4a71d2519262538e9086b70d6c5d742bf857e2d522ebc5d716c518fe4b6894e897739b4737863f0976283a110c21d14aa088231fce6d12ea39ba31cc14301de087a31bcd5b0692357231acc8f0e423242319cdaf10aa36c22b2c2810aca18be31f80f48c470284505889313fd187e441856b10ce1f0413b422b90ce08ac2c6461d999e0a04666461b993a327c6478c91190629a463d461790fe21e417a83148c2b27444e58a0f059210d2309c1630865184618e8a310631183e05880af05c5183615c83848ba325742e841db83b6280a305c2b90a5e1002304c851109a2872303c2b5087a1012302c2b90a3a1002301c4b30306120a300c6a90d6209da140ca070c020a0450146018eca27fa2cbc5f90c8110be0a4857a86d30e6442a8a0886a31acc35a827685b70f442458400855310bc50742a5850e165a150c7f70fe609da14ecd5b06a235720b3c86915862192005c2a10c020a740b382c117d20a940058b7d05522e141b4829b172d002e1b4829b05b62e6c5d8800b179518062f68c128543309c6128601182a0a82300c2c117ca0e541d5837b8bda3042160c37b0c020d6c5d882c105b62e72300cbc706b62eb45d18ba5178a2ee45268bb686b70b045cc8b7d05a30a7c5c042c1853e0aa45c3429f86b6180430182c105a217fc14f4603857e2d5a300c5d716c917fe5018b2700c22c922feccdb000e33722fdcd17000a34622f9cd250fa6349a2f8cdeb0aca37a2290ce63093a3992253c4a71d1e148474644a7894e28421afceaf05323ac216eceb700123ae216dc2a917160b742eb82db16d10aa61af85f1057e0aa22f8c5d716cd17b66038a070d6e3022174cd0b1a120ba41668a0e8bd7090c10e85e9812621f45044231846228122f3c47504ee1f1443245d982b207840ed45d796be028c5b041d7976e2ee4331865d0509074e2ce8624817f280c0e980bf03ad174e14682828ba3253c55f894a8b9f16742cb436182ca028c385823086af0d841ab82828b9b28140ad858a8b9728444cb8ac5133908ee11d8a048b9301f4040821a8b8f02b4053821a8a131424508447387d20a0c02984728b8328444e588c3132d16f645c88bb04ed16ee02c83328b731abc50345b38c9a0a122d8c1ff040209ba2d6c31d00ce1024200814b0b5916be4d488b1133d16b607182828b57121c2478a1a8b431e84425459f9486087a2cdc241027e08822ccc7c70f9a09da2cac48d07a610022c9c43d087e0a0a2c8c339067a28e426e89fe8b1f0fa418b458d905228220e8ca0b10960744420458b848208e22c4c231046e03042c3c243050516164b0896305720c52136c26d0e61160e32f86611439160648e8919122e246c14286590cb628722bfce41123e390a2bec3e9067515ee10d8a3d043d15e621a8a59085d15de50184f10966132419981d3024e15d605f828288eb203c23a4573940e1a9c37887308ae3272c4e78a0f088a28122b7c6e70dca15b63dd82768ad720343dd8866894f3a3474784a7136228222b3ca070ebe1ba439a4565912a282a2b1c7490e6115864008a0a8abb217c42d82848ab714bc1c2455994ae07622abc8451415154e46388c504ed15466218c588a97323c1238c908a93282c4e588070f3a151e4258a9f108903ee07d89fe8a8b20c45044543941e272c210890c849b39dc1498e7883a30744126453d8f6e21b229bce411c8624a449582848a5727fc294c27901f9149607e89fe8577282c449842681ef27fc52280f68147028c15d89fe8a3335fc6ca42919bee0a446fc44e39d32138a283c5070a3d142e53e850a8a2b0f4428242d7898e0b5a27dc735140d13c62598336852f0a5c75144e3852e3a82270c919122e287226ec8a11415136e4e389c3143913561e684ca89a7243c50744cd89660ce2265ca110a7611f2264ca030966108a25bce410882390a253ce8d0a623a3a14bce9d052e3a7a251c6f30de209da249c8090925128637786ed04ed127e356894e8927201c13b41dd83ba280a167c2cf05cf0b9c507447d9422080c23e424d849a0a1222dc74908b511f628f850a88ef203c37785d488eb203413b4473867629cc19b446d8dd22842233c2970a95)) (q (ReplayFast.packedGroup 6 0x51410c4727991e1c9c64847e7828a101a3f2c09f01711f766c28d8c8fb701440ea47d9939614fc50747d5856209ba3e3cda71b791eee6de8dd08f7333dc15e8cf885970b2c15341bd8d8206f436347b592ae257c50e47b38c02252a3d8ce230f5f38e472647ad86d20a0a3d5c6fd0df60a5c37f837b09c60eaa3d4cc6d19051e9e29185048f4b123430147a38bea19923aac5e50eaa18923cfc877110a13823cdc23514ae08da3ccc37915521a320c3c18704dd1a9e35586a704ed0f8e4698a1107c623245074795862e29bc18d47938e861e46356873a8f1f09bc2d8812e8f1b246c48e82848f1716e42b1478785021a322acca030ab2108a298c5230a62199a3c1c6ad12ba254a326c3d30c991dfe13a827b14351df60a2849b0572182c54083fe8ef70ab415347799412148c04683848eef1d7c5024775841a082c137477380721d4a3b8c2b1054d1dae14083788ed3057433c476787c20f7c137476583c207941414757812a0e123a9c2b909360c522bcc579141d174635685d08ea328444d488b70ccd1c2601b86ed831a133a371c7d110c91b6643f83af14111b5e70d8e368dab386c71843c79c16377c1e346d19b6a372235dcd891b491ade6c48d9e8d6335846bb46af9a6e352a2fecd371aa117ce2fe85f28d53325465446a5992a32ba351c54118fd1a866348c7e8c3b31a464245218a4231621bac375186917fe60d8c348bf70dd461745f1983630ba2f6c5d51c8e1bb471745d58b8a1bb471945c58baa171436c8e0c8bab17c470e45c58b8a0f1c36b8de08b8b0f1436a8dca878b0f143688db6878b0dfc35d8da086ff0dfc35b8d8a86ff0cbc3588d78865f0ba430e8d6285d30ba42fd8d4c85d30ba4197837f078a33fa174c2e91a710cbe2e2832f0d5e33022e2c5c30d5232aa2e1c5550d4a325a2aac5410d4632022a0c5410d4231aa2a0c5210bfe316a290c3a10bda31121d0c375074230c21bac37d06ea3072018c00f001a0a1c02c844900610efe1de83be898f20242ed82890dc617d42ea44c591461712253c97b0b850f0e4f2879087830f0c1e043e5898e131216ac54105a90b4e2aa82d2853f0a7c38442bf853e2ea415f8521177d0df614f837d07ca2eaa126c24d094d1c0612687008dfb1bf438047479c7e394a39ece3d1ca51ce671f8e508e6f38f472847359c2638a2399ce131c4d1cc66ea83ce8e5736b46e147299b56370a391cdad1b811c866d58dc08e3f35fc6cb471d9aae35b238dcd591ad91c666ac8d6e8e2f0e9c6a142e5996a0b9238accb705c91c4e6468ca08e23322c650470f991a328a386cc6118e9002e0058c508e17002c627470997520df214fc709053e2e0a384cb7f17290b7675382dc87573a9416e43959d4e3aaa1bdcea51d550b061608c38865b0b0461b400b8582002c61d42d1865a307a160c70906f60eac1ca82d105822f9a384c32d18451c0e1968c2085bb3aa416e42979d360a5a253ce8b094d1c0674484a68c933a1c32446ff9d0a1922126ce6104991bf672f824c8baf39742eb46fb9cb6175a2e7ce590b9d1be672b85ce8ddb38642f8c6d91c110f3e6f383ce879337941e442919bc60a442f88df085230a446ff46d98dae1b646ee85f11bd91b661488dfa8daf371c36acdb30da3367435dcd870d6f35d4358cd5f0c3b35242fdc2e91a690e9e68283a68747340c1d143939a020e4a2f9ccfd06fd0ba61e285f30bf633ec1748d0c8bf717ec68d45f38be634a2172ccc905c90dde6628376867f330c19f45fd997e0cba1e2c6af078a17f465e861d19a117f62fe8cde8d5f329c354cc930d4b31f4351cc670d43315c2ffcc410bdb30b41d0c37518310df65de82be86eb14842f683a106fa2f7c5dd83748bdb17b46054521974e0f965bf8b9085472c5c151435f962a0a8a16ec3e505ba0d7c75a42dd85ba3af21f2c3e50a420d7c759452185ba3aea126c24d1cea1484735424d849a39fa2ebc5d71ce6148473445d7849a39f22e7c5cf1ce2148473345cf849a39ea1e7c3cf0be237d21e7c2911c050f261e485f11be50f261488e00878f0f1c2f88dee878f0a446fe43a7874e0f1c1748d14878f17ec69143a78be634c21d1c3a3074e0ba468943a78bf634821d1c5f31a5d0e4e1c983a305d234421d1c5fb1a3d0e4e2f98d2c86ff0dfc1c982e91a1d0e4e2fd8d1c86ff17cc69542e585ca0dfc30e8cd886ff17f46734377879e0ddc30e8cd686ef17f4672433f87920cfc30e8cd4867f17f4671432f878e0cbc30e8cd2865f17f4670432d865a0e9c1688be307250cb62f68c0e857f0afc1d1837f06ee2f8215fc5ed18190a8e19f85d7057e0cbc151832d0bfd13766ed8dd909ba37641d78dda89bb21fc50443bd89ba0ef44ff45898b122812097c28b031605740974083851202ec05080828b3f1cbc503459b848204fc2cf859a8b5f0a1c2e7458b8b5e28422c1ca0502ae162a2c0c9171232160c2c04477851211da07ec2810ed101a64ff806900be03f207dc627153618b207bc0f701f51a7e3998a0681730a3405c45038a062842286c50d142110ae2158a0e8d3b1c545024385870a282234dc0010ef91a664858a0e8d2f244c5074695921a283a349c0050f691a464848a0e8abf244450742998532157a346c735140d1a2e3988a068d1320bc50446879092282a341c843141519fe4258a0a854f) (q (ReplayFast.packedGroup 6 0x21ac26b879b1411275e4498a0a93ab1ab4503479b90fa21aa329c021003228142c3809f0f350436086865313fd27463cd8a04939b029c056821c9393025c054821c8c5718a454a862a938f1ab43a489c30e7526664cc8564938b1b6443e8a0905720e0a4e1c6e70dca09da112c22505091f96010801f0032161c3f246ef814617e437749c19b5e0e7c6d845e997722edc086884d13fd135e27a84e509ae0ae42f486d910fa0e0c056821d0eb2021450386ad135926f64d888651126282a4cbc097132d1d36503874d137715a4558868a8f77369c3dd83c8936f1f2443247858b7a1e1434d49b59ab629ec6ae46d18da20f1a4d9c8651363201450549af940e1f3c3e889af04ee1b9434549af8f9e0d424d6ca070ad21a2c1408ab1046d2676476856d8f8215b24cdca070d1a0a043af8a0313fe017407a499980ba280a4cbc0a90435265635988c71291264643e8870931b283c21f815b101d26264bb82770f9e2192180c973060126160a3828293070864052821e9303281463c863512ff320c64c47b18df622643d8497b9c9a1bea2ecc5d9140500ee01d81e5038520b64d7882c8fcb0fec3f245878482161a377c0b904862812219c42b025610ca221ca050bee1bbc22149778ffe200c13b49758f9e1ffc433496d900617dc332496b86c60ab4179882a891300dc18a44858912121230dcc9f0c3631e464149679002224c327458b9396162a4b2c3bd0ac2193a41ac7f51069258e2ce82a492ab1fd42f3c87d10cd0b9e2f38864859b0b341734953863229b418b48c9884223224a2c48b0b1d183636c887d0c1a282248fc91f10d523e605d80bd04dd11062208457141e0a0c49488f887530ea450d49418db221aa49ec8991c4515ae2b588670f82128a49dca6d071124de0b0880e923f219c18183bd123d24ce50482b7122524c60798a4901e924be0518670925b1b6443c8388924b028c2ab44b5896a12ac50789cb0d2d248636c838c923f1f4c48549158f8a2272489ca09071a28fc1c34911940e1a9c2b14907832a064c4838a06921f0174278490d8db2219a420c3bd112621044ff48e594062394485ca0300aa12cc19b806d0991242602980f6920f1d0c353868a920321ac181859091ff1b7c4d789a091fb1ba44e689a08b1f0bd42c748fb827a086247cc003050923de15c85ac91eb1e7434d48f385de223c2f3c7cb0bcd236e27984f911b508d65028239148a08d216bc2d7059d23c602e89fe83b3280c0ec8a3703b504de09b88ef84ca0862476c88310cd239602e857691c304f420048df875a22e246dc8db0e92281a46dca030316236c33c813c91b3219437188d891b702bc50386ad0d161ba4502812f140523663e784a291af281c1408279109e1e622d0c88f0b41234e36c88790709233e13c82e288b7169c22d48cb916223264e589a0918313ec1408422917b0bac03f80f2917728444458a0b100219a22d9c64b0b6522e615c848b062922ce3db88ad910621a206fc21901be0872082c2b30639040e08181051435055609981550cf122ae0a6828291531a144ae86c08a2b284428e8514914f122c30548a5856a0ffa451c0a9012e085a450c5230709227644b88648f5712ec3d545d589ba20e415187b906be1752398c4dd0e610f1e41c84dd078d1be625d86f88b8b0d7c41c84dd05461ee42e28e3685231374148470386be1c0a2f9c7b90be50e4e3dc83928b870d7c15185c3195d0e8e3dc83a28e2f1ee438b432d86be0cb2168c35f05a10dd6151835f06e90b061af82c086ff0a8c3dc835f06fe367a174c35f0f720a8c17446a386be0a8c351455586be0a8c2aa432f85460d7c3dc832f1aed17ee151835f0bf514861af82a30a410e861af82a307410df61af82a306f90a6e1af82a3053515061af82a30a823212386c00b0e191bf625d86fc849b12ec126470189761c022ebc4bb0bad1bee25d86fa8e6b20e439a473390721cca1e4c4dd07910f3e26e8dd7079d226e41c8e0e913320e470848958506164c15a840291171f645054889941e221e0b182388ffb152c64e4481890239523fdc7fb0ffa09da440c4ad02be0b8a43ac6c915461b0a436c1d514be0772416c87d1059218e01b879490bb323c12e8c9090b70d1c01e831a90b3282404a852f0705215e50886e9139e19b2427c6e9140921365dc8653176d159e50386e9140e159c3af8aa90e5d212e151835f18561482424c87d10cd211e18b884586860d1450d4843911e21c2420c243048211cc41fc3e9058e0cf241ec2bd070202642c6483b8f8220d643c88668fe714bc3f946cd987a1b32419c4bb1c7620743a387010df61c2e14b86ff09c620d2005c35f0e1620ec61481e91066002a41dc32d001507a60f48c14907338141f18e0686bf2f6c0a48bdc85470a8c2d4835e906b3ab416e483385a20b02418c4ab0855013e0278033099d12f625e84ad1299041e5dc8107176d20be45b89a08c8319140dc8640905b17942c6404d80660134267482b85920a9a1d7c3af11162822414c5110a1d0d2e1a58282890b121450d48218bf219c240ece4d1c9e12dc7158e348fe702543f942bf987a07dc61f429f985617c214dc29f05360afa40ccd65102334ec6a746cb987a1b2c61f41e9987a07a461f45478a8e282a407ca0f055229cc219480d9c3e38d2404c37b0755201e6328c6c8fe7) (ReplayFast.packedGroup 6 0x1ddc1bc4abb993631943504ab992ba1ab44a5475194221fd43a84ab78f9221a2352c6a5067d2ace24e894a955729d41894a53827a294a553c14d01de0a0a3c9c75f0da61e4a552c0ab00d62612551c49b06252a860a28a52953f26d46a34a9794162a5c5078e9513b63a5a54bce950a7e3a5a52acd71136235ca30dcc890c3509763148a970c59096612e825905051da609c87688ffb314c1028c548dd7281463d8c870ff9081650386eb040a2812202c40914aa101254ec03f068e254a2c7c03f0b1d2a6e49e8e388f8b1f143e58276953316a418a4489875a122218fc4490ee50b6e1d6831e83130ae416d41878312061a54ac6a90be52a4e2f58945850600f44a24a918066254a547c2b90a3a1022546c2b906390c7e01e831e8fcf0f4428f87e69517282c2ab8ac70d051a6e13b89770d352a1625982f506652a0609e812e8ff71fec5044a7f96fa27fc5d1884d074129f62c3823a86fb2df41be451b98de320c28d4a7b90f20a844334a779176354a538c51d07a21454533850c8f6328343d847e7891a1f9a536c6db0dba09da12ac3e904aa21121bec37d053621345d2455f8e9215a2269c4d31572157a303c2b50c0e295420443579ab60d5c6ae4a6b867e32646564a2d81ce0a0a416c82d14110dde09c840082a305441c640a7870a029c1c6433f94660cfa172ca330e1e32241728c9d0e2e32c438e83770a3222ec3908d5313d635a439b8d7d145a1eaa2f9ca330be529a651983768e2b28cc38a4a6594660b92174ca3305d10cbe519832e94c70eb4504456f8c9a122c24140798f8215ba039c07300f208c221bc163086d297e50888010cd929660a1843f080d295e3198d9a900f327430d8635100d294e297821891ab127446a83e30801294661e86cf187d146e2a58c98844b06f411286c68533146c14c47b7941e1a4456586988dab21e43db886e88833924725857f1c2e1b521a5ce411c8624ac220429d9ab6357414e834a949b26a44654a4b8d922a643634a478eb2189229ec8790a79291639f874b1439290e2be842e81ab001414240d381a6035418a4a4185b6122c4f94a398482087a51bc21f04361d6404c862493e7038c20449d58946232a3f2c08f0fc920c64188a0e930f0fa4266453d911e14f22bec245047e286a08dca0b02361f24177411f813e275208dca0b023613b428083631412047408f887d130e27fc1f68a03140a09e42be4987802e00444f1457d80ba194c2c1857c90271f444fb45dd8fa2128a0adca050482056c11a44df867a28e419c411b86c62824505811b139e201426f87d1108e268423b82de89bf0d8c4aa8a08885712e402e833287530ecc1d4411b86c62824505847706c628245058805102627fc26f89a9130e00044c585dd09da046c08e811f024628dc0a4842b04ee1f444aa48139416224c2fc886b102627ca215c42b052928de200849d0d1e28da41ac7bf106928de51f887d07da0b8419945dd9416177450345f7946e283a2eec6e906a217dc2ee86648d1f130422e894e885705943478a03141e12e42154a3f8f920bb251bc4b9087528ce65d875919710b061608c2b1865110672084411c8503c610c80f1043524b643c86d9125a04c41c242c5858a0a9a21dca0f0a7610ea3d3ca1107e21e9a0f3c1e703c6286a154c8b7094626820b0ca0b0ce22b0434140138026003c50787670a7605841544a318506161c04984f59392273427a80b8945f25445558948945b364472687919b4e38e46de8a0d1279179e15085e68b5f1d7c3c842a58b4a16ba022c045054928ae17082e29453025410c480b9016282a509ca0b082a0a143cb867e8b5f06ec43a4195832a16ba4fbc801112621922d7c6010b5d2776647825919212266504838b14860e32423c7cf0fa212823d9c75f06f11c4e4ae87b28e1f1c4c3878c8f1922321c63d8a6918f121063e8894a8e6b16ac4234733911e2102398c7310e690f3e1e7873487270f3c399433f867e0e4a196c32d18950b061608c4c8e6b226439a43a7913238921d1c3a30f720e9c6a2490b8746350245dc3a31a7d0f266e983c889831304501453f9416277429f8a048dc31b8435687430d1515de48585768f0b00544fb419983321e12180c301141d1d5e504852f0ead222629d88ba8fb3273c50289cb0fb22222440c18b1101177e36e85df0cc91c2617d87088c27283c29d861285fb0bf4509496b87be25aa513c8030f45110622c844090db21b450147998f32281a194c2bd06511b363668c3e8bff1c0c2ff44778bba17dc23b4a2590fa21aa511c7d114431f3c13b4a1f939619aa50cc9cf0cd1285e4e789cb07ea283a50ac9cb141d284e1ee882a941b37441e44a0187c6230c28249fb94161fbc2fa842693f328443e882df0cd927de3b3882a93eb1dc413749f394161fb44e7867493e3169c2d4831493df167445449ed9186284248dca0f12361e5c34a4785832a1fac3ce878487af0f5c1ec826e87d721f41f549eb8e621cca4f4c5870469279e2bf8a0e93cb21144a949c19382282c3198a0880c3018450149e393620fc45058a091126278643e886a93ab27fc07c8a390a4913d603e80810439135e26b8a0709ea13944ea874913ad277e45789730f05226e6dc82919136373414849d7940e008400c85690d160a045588589013e28123cdc7491375135e4d889ff13ae)))) (q (q (ReplayFast.packedGroup 6 0x1a2c3798926952709045a148ff824a04b426f426d941628143fa8b0713ee23fc40986870f9e128c36c876b04da160c549456f855e15bc5a2c18b04dd2d0e0a1857a83e307ac0f8828296831b7c3a1868a95a719a45698666967f1d143454b3d993229a259dc3e31291072e0e582ea967335a438f4aeb95d625223a3c2f70e8d2c366a3863716190e561ca82dc956b19d455a8556966f27043684b35840a1b7c28146358d4a18d419f4b279b720f22592c90b1aa51a266dd83c8841b21e45934083841a020a2f1c5e30d110eae4d48b2486f70dec1d54b33853617c2598cd6915a92cbe6cc86b6965b0f1c5d24b2b8a46025410e4b299c4238d472786fb049a0e5416e8ae70df2392425b4b278ad620e2592c8b111f91b5644786d49647014c03a4b0b98ca31b430e8b0a964336a46de44e39c92138a58cc20d0819214e04f89308d0f224c435435990a61a1a12ac57d06b20d4a129c25504a621123bbc09f0b111036502827908191c5610287768b5f1d242d743a38e2a0e8a532ca6507451c5e38a8716958b299438b4395852e0e521bdc29706f51c7e562871e96032b146c94ad5958a3642196c32d15a90b061608ad494d332cc5344acb98922b2a4eac80113a92a9e58c8a108f671ecc5034a71840a1a2a397c72f140d27f65808a06930329c450848f1911e0ef444988f1066d06560c981948f0b00443c242718eb209c2105c3d9041500c605e803089a7134c507468f893a1a3a440c881140516de03089fd0b6d0c8603083208a37146c4c046a3815a2a9a2f9c6a30be524264ff810112112bbe14080f28f7736643dd47fd8ffa390a358c6af0d62363a04dc2c3054d021e04d808682ff06040bf826e8e831d3c3a084e095832bbc720410d93fe0434560470b9c9a3a0c3854b1f8462020411c4b1d8de6288a40ccc990d49146e40c851a86a70d4c2c3478d9b32368a349c4150f1a1a4c14245c3894620e219fc5c3067d2c6e449886a963314741f8850c8edb147c1eb8504894f129c3b64b178b36148c5184b1187d20a0c161833a936f223c4db46a987ae210a344c8530d1106962a8861c833f06940cf46a38d46152c35447b98df61be43dc482990fa20a23cbc6fb09c51e261f4831a83331f3c0cc46938f2e1e243494ad79ace2b5a40cc6351931192656b8c8314d62062089cbb902262eda271c24d0df20a5c324839509c60b7231ac63518f5174e58885f288af3904721853708b2115c2e94aa3807e2a8a105c17f04152afe13c80f28e8f00e418c45ed9c7217b43a38e1f1c2e15fc55f472f8ebe1cba58ac3a71c712c4e2d4862496232ba43544b0f9a66351c31b88f4961b353c57c4b0b9302152c64c4b0989f2136410c4b0790f21efc43342e58aa20b92582c49d08092c0e6588a6896031b4c3a2868c95ff0f342c98a6695fb311c5654acd929a2b344a441058682041257dc4d707d12be66b28ad695ef023c1f4490d921a0c52578cc9915e10d4e1a9857c95eb081c104826e85cb31bc1724af38db228d2178c34105e12bc66a78cad067e34ea577c7691c85293e10d8a4f04392bb62a88c6e95d723544a64ae98aa21a82573c64909c52b9669e8d4e95c70a4469d8db91a9e368c570cd6515ae36324c0cc6f13012b6600281d6957724f47418ad8930331e44c08c8315752b7e6d1889a95bb32b419f467385060fa41784087810e19ca56dc03f068e0c6256cce39157f3934385c6fb0e15141e1f188c30a0d2a5e40c8ad6946b0c7451a831a94ab147c0a2849b07ae10024dfc3e3115e1ebe24d88428b9f1cdc49e87af0b9d1da622b845905051c2602b80bd0e11082e1058768806300dc01843b39286219a14cc26b07660a62470c51f11c126e64df89b91439177e2fa85de91ff230c4e588fe91eb1abc35847818f0223d20cfc19f141610542f782ba926324c44ff4a4d940e1ab436f868a9467027c1414a25827a19e2493ca2312a916be37485ae92470a343c6420f941e247434084d3041e0b6244fca070d5a1a2a3c1c8af0f05212e102868a9033351c699863710311ee612686490f7120e63f68a4c8013227c004432f8fd20cba419c23f047509666478259192120a6511889310e10f160a283c484bb03ec2d4825d157e18a2404c5351051012e019804a8ffb248c4938a1c8f730a5c27188088883283c7158e3508811bfe37f84e28f57144428b8a1a878f1fa44498a24878b14cc4d4840086bf1d6434542a394aa2df43fe8a33078e1ee4151835f078a3722172ca55152e0b922f6ca97106517563fe8b7d1095173e54b87aa89bb1ff45be8a551466175225dca550ffa2df451984bb06be20e426e87b9054617b42e745c594aa1ff45be8a330b891ac652a86b08b872df43fe85c28e3f295438f451994aa14621bacb7d06e90dfe52a8b7d0ffa28cc1bf46a396fa1ff4351455596fa1ff42aa45fb96fa17ea290cb7d0ffa14821d0cb7d07410a6e5be829a8aa31ff42a845418ffa2df42a0470d8ffa1c32005c7fd0016318463b4297952e0a5a271ca9709c52b5e52a8d7a95ab1ff462f4acb8ffa3172562ca551af90cbe3e4832e94cf051428f840a8097012c267450d942214345338504958721f44334ac1813e03d255fc3af0629210e0a2851f08010cbe43e884285d31ff452a8b7d05d21ac454f832e8e172a5c380870a957b152c63c47778406) (q (ReplayFast.packedGroup 6 0x10bc49c86c0813b001c03d848b0c220d0c24385b917060f44259811d1416001c03d8b830b72027436e8743022d04764ff811d0e8604d4288851702c21eac081856908fe1b743698a0514161b6c18587e913fe09e402e8611166a288c486816716da159419980f7045a214c0638b48826b04743698a0514161b7436d86df13fe01742458611090e08141e884610a0a14e429a854d108a040c18581eb06460a9c087813516a107ae3698a0513fe09e402e84b3066624c4429822f03d607520b0c6d3140a153c29c8b3481a727fc502827900ba0a645a7801f01a504764ff805d091618440c5818d040a0f4403b851f05321d644dd8a05169e09e454980d3810e214c153409d891618441a083470686121c10283d10a3e0a6403b8759147a1d340698569140a0a042c38a9307d2282c04e87e91126043c16581610dde028c079858880ef0a6428f848b040a0f4457b88bf0a9e28143748504800f01dc003818b141607144ff805d0f0a1fe443c8b83040a12cc3ac874307da219c28f8127066601e408e8a0511f22e1203bc0070316282c0e289ff00ba1e143fc85b9096621bc199811d11f201dc140856890df0ef4437400790f22e0c00386db0dba15b450587e910cd001e5c18b5d170e27fc02e8879040a0f44259851f14161fa43c2800713fe282c43c83ec800f049c48780070b7226ea003ca0504f22a4c49883fb013e0a0c2b5834d00da0d3c23085050a7214d4116854d1686286c51e8006970f07145054b5d90f2062c5c1820507a201ec3ac87430a3e2e1c5ae81c514152d764ff805d149223e4505809b0fd20fb43c2856b10ce243c230850500f2153c2a68a05152614d413c84f512620d34036834f045a2d725c3c7430a3e2e0c3ac8879040a12cc5c381c514152e1e4ff805d14161fa41f6878510ce049c03c8a05170b2a4c48484f497071d24356868a9703112c228810293e727cc2004087810e09ba3c2c7e90da9049e093890e884b03b406c81de82c3282c00882a7059610940b080f30f0a11841018a048f0b03cc4e789d908c2283c3c28af4810f2bd447c808696ff0cdc093c12706652df63ec8a0a96f71d2434547e1859a1f84199425b8502096a57bc61104a615ec110814315ed2d561998077082f047447c40f3882e282a03bc0f3066601dc08e810e899f02f426748bf9526122c3088347068213d211dc15716a9055602e8a111352162c50c8a0f140a058c164858716f222fc5bd8205094608ec14380a1013e09bc08783e302a92dee50886690f1615c25bcca110cce19ac10287d896ef016c1374b758946199a5b9c14f0b550eae3fa83aa96cf146439049258f162d9c3cc4693940a27fc13c82030ca6027c29a80f50212286a20aca050406161c4438a0f14161054349828d0506160c21c841712492dc6102868a890f121c5b7c3450c210a662a68298969f281413c8203169d2dae50282030a6a2daa5a7c345068e0d041f485870b0614d429c884502062d3a5b6c3bd02cd2dae122823696d315b4433425386820d1c12941198ebe04623d9c6e70f651dfe163842c84eb060c3b281de838b1fa416941198dce1e6204eca05040602744e885390a6a286c3bf826104ea04640e2800684af14cc2bd425384ae094a5b3c28105c52d9613c86509037206c2ab415582aa0b1c1414b639262028432c478394461e0a27ac58709ea0a0a5b0c9cb0b952a060ff8a8096bf09bc2d88a8096bb001c50d4b5b8e921a2a5acc7490e7501ee356807a943328443748a1880f71d2403d8a110d161bc4379892714212d5e087826f00b611120f7c1ef05052ac61408ab096a302842954833848220ca509c6cb14a2284a5a3c055066d20ce121894484eb09d44194b45877a21aa0f6c1ed03d6286a2c5ca110fda162a5a1ca1b0afa098410e4aef81c6085a558c7490d3d1bb625b8e488adf1b7c41c43b384f2111209ac9ff04f2017425988f9025e04d45118a3f02ce0ef4478885306650dae0ab886c86171f1417642d39126193a08bc8930d16059c36d8a22821f06345a2407b85ea282c28f83d116a227fc02e8b43096601ec2a7854d0fd21d2443e865b10ce0fb447f833309e20b3408b830b05720d141a183470d5a15a43458281040a2ac45028a810afa221c16782d306d615bc4ff88f905021fa402e84170a6a21141d9818d04de0284038810f01e915be2308b4706cd0c2e50587e90cb60ccc08b84f110fa21ac3a483d106161ab42b4868b0502081455880f3140a188c54086ec87670a0425983b3127e1a4412dc16505c5095e12d8257050501ee505851f07a22d444ff805d168612cc53784830d5a06342b782090a0a01ec03b874910fa0fb4577856890df21e43df886e8cab281413c8b4a853f0a7c0f48afc821f045408786550439214e4ff832310a60fa2376c6ed04dd2d560f7886c837f169407d81bf10e92d4e47c811706652d461e38a0a89eb023c27a4b4f84c22d225a6c5f50ce1277e3e489de8bd71b642f58a931289215616687a106711bbe50586710a8e21543774b4b940a14ec0b18230886f14ec21b4887940a14ec4434a7b8e8629b4345497f98da25fc56e46038dca20ec03c8a7a891f12443014299891e0a6214fc5ff053e2b2a5a4c1eb000d2d1e23080770b11165e3af85968aef0ef42bb4b438d5a2d0a08fc9ff01fe047a5a1c7490cbe) (ReplayFast.packedGroup 6 0x67640088ca827f083450482ad140e083450482fd0126005c000801509ee136427384f90a9a153c54485110cb220ac16582a70136282c50789cb03661b644418899146a0fa4193832504a6124409f8315043e095c3ac81a9033a2114460839d0de60d4454580a3135906ce50788b11002281c04a80930132219c4358891112622344ff81b30ad6232c4d383c50b021d0431443c5941e272c25a8695140605940c1876503b106ce5038095012602642488a9d05060eac37484a3140a06cc523859a8757024c5038a0303061d94259805d0e92230217ec20d09ee136427c854d0a9e0bf41568a0885fb0e1436c8a4f002e005432c8a0b1002094c17e41bf9406060c25981be85fb21ac18183bd1416224c4ff890f1405083610682ae84af097c10f420d85f22a2427b82a7059a281c26c8a0b0a360bf44e587f50002139c27c8491078a14f445883ab107208344ea8517140a21240d98adb013621f443583c70b0e223444889ff04ae08d404c81650a4e189229eca890f5d149e3a086948a3713dc17e8a0e841b0eac50287f5002e0054106856f0922104404d8adb04ca161c27a813f0af5145e00b80150fea08345078659105514460a28594888338ac7108e350882393c3cb407780ee2842243ca03096601745b2447793321a32199c4c105c20ccc233ca75066910fe568894a884b282449d838688432824056893b07a50a7e3818a03185630cc14f441798da1bac6448806882b1efc456407d80fa02141c3440f8bca21f431443d3815a02941c343b782aa280a1dac37d0e0630cc57e8c6f0a82146c0c3435394221fd4333434992ba252a1a1c5550c6907363fe8e40839727fc0508abe811307340e54079811201e219fc64d16bd0b5e19a8a7906750a4e1a78292857f30f461f8a03057e07ba136c6e90cd909761f4895284af081436f8a4e845b284440085c083d728444e58a5e83bf07dc36141bf83ca01542ac418786fa1c0c6198afd0be215445858c650aaa0cfc55e86a482eb061c2488482800f0bd4003415585ea001a03bc53b08c1001e0038a1100ee1d0c526407b8b260b1c21a4077800e284403d84b30fea06fc4ff805d11ae05541f183d307960f545418a0f0cae05d432b8a0513fe28443fa88f9141601dc08f89cb0c220fa42e5866b02860904102825682eb1d2443e865b168a049c199890f141628141a385870686283c50889ff11ae01743fa84b30b16272c5bc85cb0a6608140ba8a05028610e40ef83fe82eb0fa40ba82d7076d05d6299887d13fe043404f80fb04ba03d44f88827139205d41da41559416001c0aa8a1112aa1fd450887cf0bba17020efc0a1021e109203bca111416272c3fa883b10f2259429e856b066624c45698077059a028c40d866482ab282c0aa87c905d905560ef8a0b141e058c0038a11037e27fc46b805d0fea01ec259874910fa21ac5a288f1024e0ccc2458733068e1ab40aa8405081e164c04f89bb0465077e0038a11140a1ba43fa8a0b139e255423b89f8838b050c21f8402837f0f1c50541358a4e119a079ca9309e9034e0a1842507fd01e60a288ee80ef28442108b60800f2e0c00380770db621f43aa859d14da1f3c2f3407780ee27fc02e8749170608141e884b310fa122c35680f309660f4424586ad000e21f428f807713fe01743a48b83040a01ec0c189bb0ad228141408079060621ac1de890f024e0ccc1a3834306920d1416680d3051e29040df841481a70a0c04f8653021a03d429c86271392034c34940f38906153c2a6856913760a0412d811d0606219c435893f12860ef4487833306860d1412982cd0d26221c34883e901e6160a08ec7e91415034e0ba89f080f31fa45054077878e282a003cb83000e1b6c36e8a0b0fd2288c561400780ee27fc0038b83040a0f4403d84b30a3e01e4502827915022a4c069807700f2281450587e91706081428f8a9307a22a044ff827900ba12cc43c86d5023a0fb41998417022d034e24587090c22120c0698341068e0fa42728776823b01dc03c8a0514161fa436a88791706081428f8a9313fe09e402e800707a212cc1f6856b1262049c19b8461013e08bc141806d03bd045e4ff82eb024e0fea03cc51f000e2e0c10283d100f612cc08b80791415045e24582990d5a120c2a7874d15ed01e65c1807910f21fa4433409d827a15ea03bcb8300ee1d0c36e86ad022e282a03bc077000e2e0c10283d100f612cc28f809d0a3e12cc03b87f9000e2e0c10283d100f6180c24582990d5a120c2a7874d15ed02765028a93013a122c3088afb090502760e28a0a80ef2e0c03b87430dba1ab408b8a0a80ef001c5c1820507a201ec259851f00ee07145054077890e01dc24582990eb20984356861109061d342b483470682153c502828106a621144438535141e09b423040079706027408e80070da61b6c36e8a0b13fe281413c805d09660c2c09a8a2316d904d64ff818b16a9001e08e89ff00f6001c24586111706081428f813504f222fc54983e9023e031c0658314826b281404e8b830b7201ec0038a0b023a147c14c89bb0dce1b944ff805d0916062c10284b30eb22bdc185827f07762d5208ec09d14161fe4003807b0916060c2dc8b83112626cc43586170b52047436d86dd14450476245861106820d1c102851f023a1b943d98a22823b28142f585870eb2))) (q (ReplayFast.packedGroup 6 0xb341aa833686bb283c1ae8671077a09d4501435d8f3a128c143826f055a0b2a1aac3bd0ce10b5e511886684eb160c1f4890e8473281c3568b7a845706240498421084a086c04289ab1416285c4d04127940e1d2444f411f941e0a0450184b3017e096c1f488550d2903761918074815709e408f405185722902025c04b0285013e001855c8097012c06e822b009e281c3a486e9113d013e028804f047204fc27b886b0db2226415c40519416223c1de8a050cbe04fc27384f91406121c46b84b300ba194c1aa828305ea049a027ca070e92012c06e822b06ba02ac32f813f09ce13e454480030032236c50188d700a20d541de88650fa600cc13a80a101d2013a13aca031416261c25982cd04ea280c503816316961ba44924275941e272c338867f06c2157434a892b0916247454740ab940602ac505813f09ce2a2405180a1013e236c141826f028e0534094839900ae15e421383bd05ad02ae02e88d7027e139c27c8a0705ce162414185870dd202ac1cf82750f32283c3838565084d0d7650286e9113d0b9e505813f09ce2a240a3814d02520e642bc89cb05ce0bd426642e78b42282a16bc88f05ad013e137810f009d00ce43586d90c9e00cc14482e686ab280c0288a0b06aa0a2405088f301ea01ac17a890e86ab280c087891f0db2220c17a803284271044548826e81d70c0c2bb886a809704fc505889310d61b6417a8567140a037411c822b09ee136427384f9140609e432988db06aa0d74109808d13a2043c13780eb00950d761c282b886ab160c50583170506084c15989d10fb20e3405183990ce9037611c822b027e13dc26c84e709f2281c4ff856701ba245444b889d06061f2c36c84a30f320a04501858314160d5418b809906b9037650389ff0ace2814115813f09ce13e417a8749140612cc1c08213011a024c4e8810f11b6028c137805b0ab203741f4898709e20b341de8a0b0ce2263c3c387d8870327fc11c813f09ee13641c0889314150e0643586d9070a0ae21aeca2712210c5e212838502620c5c1414355940e1f2c251813f06061b643e9864f11b600cc1448910806709bc01988b8864b053c1df4317803202142c442a9912610a2153c6410ab909560ad847284730edc503422b8456281c0aa8a02845708ac4c58a070d5a2dec503422b940e1d24060813f09ee136427384f90a9a153c5448a03055a00040d189a109f6244411c83850db2219c3e9822a84730264332821301461c144e8422b9056285450541a3940e280c00b8001002a263c37986e909461a9c502859d0d3e1b041408411054e0b3425981a3141605941b082390ce2076447841a3802a005c20882a7059a20ac49a8690827f200450540c1951203042468843027e0ae4504419d8f7e23b209fc13f033a03043f38a89091a210c09d84d909f21fd40d1813f01822a242468843057a02641c087f510fa25542c6898b128e1a2a0d1ca4f01de21f443583bd0456068c0c18a028347281c4aa887d0fea068c3798a0703461bc4511422b940e0a0c2c380a901022814374899a83471a34140891e827f281c3a440c185ea068c0ce84d909f215342a7813f149e03043fa821f10fa21ac1de8253121e280a060c4f909b2067409f8a4f0182068c27b854d0a9e0e1436c822b1002282a115c30310d60ef4129890f140504fe5038099027e28243fa89a912aa21f433e886b0456282c41b87d1055104fe23f81a3064a124409f808d11b609bc01c89530682024c1ae83aa80db01b42ba40c188fe068c09f80c1062e0acc5058a091002095218bc3551412023446d826f0126280c02b87650992235a060c19d09b213e42a6854f149e094c18b803f09f213640ce8a4f08fe068c27b80c10966280a060ca030182282c21088f107d5030606088ff0262087c21243ab940a280c02b876504f213221aeca070dd20eaa1aac7f504ab26a443e883c83b3090412a40c194060a0c3b280c103b10c5e0d1832509220c5c4a986d914121fd410f886b077a243c5014255848609541aa835d05050f160ad829585060fa416384de84bb024c2108a4e834727fc0d184b31405068e1e283250886281c0d186f30de2288a0d1c4910fa62a740ce813f09f2280c0c189471286167c1af872f0502281446d8b1706820acc12e874704de0a240468b0903460a540ed425d8042008c3df825c888728243fa887d0d0e282a1e2c9f714150e7624880190036163a14ac7d10292059414a8a20870f23fc48981470252137a192c7bf11da200450542fd84ca28a213ac16304f208f210fc7f50cb508360ab8274833b067415e82b914121fd4416419d85ea282c50184b30306083436c8a070dbe13dc26c8a8910fa1d1444180a709f628d4140849107d217642d6819d141d08361068801141508364338a070dbe251c59f41b3891a0dda0d4c0a70b5904fe27b84d909ce13e4544820d027e06a400b80150cb220ac04d81b3043e282c4008a0f140e1b7c50181830eca0bf450184b31396281c36f81d900ba05942ac84c905021a34221869d0dee232217ec9ff13ee251c59f419d9356067210fca070dbe1ad459f41b39416005400b86591056283c4e588010596281c36f8a0900fa06cc1cf80ab0cfe151c4ff8a070e8a11da0d9c0a70db201f41e98a070dbe0e1c04b874510d6280c1de899b13a106a610682ad1411) (q (ReplayFast.packedGroup 6 0x281a2a8cb65140508ee11d8a0282330464503454796f6281a2a1c59713fd150659f8a06891f0bd4247453d8bc62822293cb290881146e3f5878089871304261450b898225e2281ca110a16140a28bca110cde2b2433342e785ce281a288c99f1421020e1b2808287ab0f5454044fb877a1f8227cc9bb140d13de3f785de87030e046d744e7943e2842270c01d00320afa26cc023003e0afa118ca070dbe1d143454121940a16c412940b585021d7c118402f824200bc05a44b5828a126c30544ab8916019a1e4c3c91b7236ec3198d850d6d0d761ae8a08894f22c450f44778c9618aa136c26d1421119e50386ad14f5110e53d8a06887f282c4ec8820886b0a3c330442f8982253a215c88b11122b3c336442996ea2842210c1db062e28b2209c33b14760cf20e7c9ff0c96073c32343c1940e0efe3538a7a876f283c21a8a5b08610eae01983d10f490806046820104310e7e07e84a706410e6636786c2846702b40428232870336c44e087ac850b27fc2d982850bde191a1bfc74913e21b021b0ca0905721d5a1aec2ad0709086e049821a858b0aac16241e383c607cc16c41e585061d940fb82d883bf07940ef4355940e1d14536868a843f087c507432586820c6c18987d305ee127416b822a847b02b4042823c862f076c02f82e285cf15a4556837885af10fc4a642a384b60a4e52e81d484eb12e402e8467085509ce45b8ab884e327dc02e89fe84a729f450242499422200450c8acf10ad020e0458082848b122c546423981460fd2115ca0f0ece087e16385f684270fa412981d98126293a0e8cda90e5627ac39b86fd072a1bfc37d8e4d1c7224f450681a38f1a36fa0aac9730f9228ba0a7c3bd0b2228ec19d413f877a1584432412f850209e4503884f06f101a605f842300d20a0a093ca0f0a7624da08fc347154500ce0198a0281d70dfc36882a3018318cc6c2407b941e01ec14140b7940a161c141857b016e08d205cc283056a111a019ca07006628240aa404f95ce110436b86ed0df100ce0198993140e1d2444f404b9b760a42019c04b029204fc27b84d909ce13e45038a89031219ec3428749006627fc02780b9140e013c17a803313fe1d2409f854d0a9e094c44f80c1077a2362060c90f140502e610d809311b6227c503898f0de61ba406083bd10ca02e43538a03049224bc4e840c1940e1ba45018a0505ea09e413a40b9940e1a7c1aa89ac809f281c093804b09b205240c4867b0de61f141778a0a8067281c27c84d9009605240c487490cf604fc27b84e71512159c5028a03025e013c0a786f30f321a2c35c80330132025431686310cc900ce3a4814f0de61e1c44e87d3112e087c501858306061b6418b8385055a00ca027ca070e92068c0258149140613640c4868509ee13e45038155009e024c21089970b8e172405c404f809605245018a89140e055417a86f3131e13e42b38a0509b2062434286810cf604fc27b854d0a9e013c02581491406016c5038567140a06341438011001a2a240aa82f50de613e409784d903121a1433d813f09ee139c2a6854f133a030450382f50ace026404a80eb05261ab42b440eb8c4a03ac35c8ab08183109410d80f1048a09040ec82e70506084c5b984f0809f047c0278099011a1e3c00082ad059609dc353859d0d3e282c31688930c6219c2027ca0309660304503815505ea159c502813f09ee136427c854d0a9e109410d8b0901e2076413882730782013c02e805506b9068e356868a829f1f1444e404f84820bd44c384f1059a04a450583bd0cfe013c2c3411f85ea052404a83ad085e10940788385048a09040ec82b30506015401e8a0b09e2259c0a78734809704fc06084f709b2139c27c8a070a9a153c544804b03a227fc2b38a050472280c097822b0e920624049808d023e0b5c15681a285af09bc087828700b6281c54484f909ce136427b813f03a227fc11c804b0ace2814501812f04561d240c48093011a047c37982d7140e159c14986ad0ad10b5e435889314150a4e17a8a030966281414087630eba096c2c18445130e283c1668a0b0f3e150a08fc2f5140e280c0aa8567140a1e643c3878b0ec61d742c1811f05060acc04d826f00b6261c0758129124108ae1498239009607444ff8a030966030450381550ace281409f84f709b2139c27c854d0a9e0bd4212822b0dbe086c58480f103b209c413983c106ba015419284f08457281c501815503121d242b38a050f321e1c3c587630eba08ac08f83610db20b5a1b0c86b1126282a1aec58702520e441df833c85af160c18b411f85ea280c02a891f1416111443b88850ae2283c270811e8527281c26c8a0302aa13dc1d68385057108e650381d113fe04fc48a889d0f96128c3a486ad0d15016626f833700a6016414182c304dd0746503874906ba1364025813f018208e40c484f709ce13e42a6854f1512236c5058a070cbe1d2439689d706aa26b437988f30c3e0bd4374828106aa08c40b28a0503b2090411f8b6b05ae1b640e884ab09be0f14163841308e60ee42be87350b56019414941d1910a21dc396898f03a20b3426f84b31405074650787490d2a1edc48c8917123a13041288a1d044e1b2450185a511e207421aec6ad0ad10d5614086f30dd228144c780a30142104450588f306ba10444b5815b095609bc1f484df00b2) (ReplayFast.packedGroup 6 0x1c0a0bdc29b0bfd04d60bd813481030204501419383261762250c4a11421156e1de855a876b1de450841db85ea076a0c3c3b5030d04ce0c581328f1f1e3c50144a7894e28423bbc01f0eed10e621c8a048fb3230c47e443f887e282a3dec7d9140d0f9e1f38a068a13142450846f980221be236bca0b11261b5a27fc3e309fd172e00785ca8a371ef428d47ef912625dc43847818e1e1e023e6cb0314c91e063c08a64832b1f340ca471185361c0a0cac5b503290a7e6528ac50fe6002c3f787110e1e31c4632829f140e1d7c4fe429f974a0a6c14f47f398560cb2393ca0518f6152c39347f1856a1842388cc7b140a002c2a587108fdf002c639870e895312a419b47eb8de2249a3f3c32d18ca002c638870e8fc30084011801d0a7e276403d40738fda282a031c063050500b6039802d04dd17ce2f98b0e8fb7220c33f47d98e862932335c2e10982280c0ea8a5d0cd50a8e501828102ca0a8a3e5c6530d7d1eee1018a928f6f0bd408781da826f02542918207026d19e61ec88e083970ae4244407993fe01740e54015802a003457a80788b8b255c31f455581de15ea027ce171c3e207437d824d009e0e5226ec5c509ba392a118ca070d6a08c20a9ca0303ee054a1f3c6ad0aa90a4e50184b902c61e8c13c805d0525054e50182790fb504ce099815307ce19e23d9c04300821b021c5c38b142116366c286bb0b1901ae58689b515f1018e031806b01ed1eb6508851f079a080c03b450f8a46142401983db0a1d1abe57c8ad7153e1aba3c3c78714110d8650483ad06c11eae504878715e90d76531835c8f4b08142b147a39406017425c87568f3f283c16485f68df300541578a548d8b281c35687248d07223437c455b8bf21a0a046ca09011a156a305c60b0d891e6e032803510d91e5e50389c30e5d1e3e02e84c88e4b1e6c50344a1939e128433642478e4a091c5024789898212b456646d592ba0b62268c29305c50e2e1ed86d4846f351c31b871c814b029c05284d1046d029605680a507151e1e1d686a48f0b18245054781882e2c0a3bcc7e9100a282429185088877281450783db087514262848a8908c11dde00c802114611a6e3ce869a886b10d41c0459d8b3a21d221dca03141e184c21d812b01011dce50782c7087a0eda3b6c80114151c6e50483650ef11c6638c871b153e354a2f8c37d0be11b9e0b186e68ec7223c45947579406058c46747558fd226423a7cc3315f91d063e881948d3314bc549433f85f612220c2ca09067e1d5a09ac1850afa04d2303c6070b0d151650487e90a891a56507869515a21a6239ac8850cfd1c9e6438c9c8e0f27bc2dec5bd06911c1633f886b1006288a320c641158e1052323c7bf0cfd190e1d68a090db21fd443544db89b628744d189a0883f0f8c0b2841f0d29127e4ae849e816b27fc3218647014602d237cc87710d505661c882b3070502065028163062e221c5a5808102b1165e2cb8a108def200446c46e78dce280a377c7490d5a1cea21fc893087d1bb6511886482bf280c0af86e789720b8a36bc80316991b56508853b0a0512be2578a2285570aac04d44af94da176a1adc4af06b51b3e1f1845f15651afe1f484b9168e16aa35cc3e9058e0ce21adc53906b507e629c84bf06b5078e0f181e7143607e416c46178682185a352ca09012a148c1ae467792b21d3c44289a70ced0a766a3829d0e390dbe6d789c10cc20dbc147878883d7284437881ea8d3b2844379822c8cff21a456388668cdf25dc4db400993a61d8c4b88008896312c4508466b898228aa21cc2410871199e36c88b88ccb050c51c465b8d5a2d6232bc0990849192e44789b28c8b2694522427f92c209fa320c7bf11d918d62f486cb15b20afa249c9b1136e282a241c8eb06fd0b7e46882df09261e8a0edc48b0966120a076c8011635036607680d903b5176e2ed8a268b4f169c36046318a3e23ea2cfc2810b3d18ae3c58a068c5305243024563940e1ab42b146258572047a30fc205140e1ab42a3461785660c6a305caa90d7d0ece501818d00ae0eca301c56d10d1172e09e801715ea147c4c1451b918a146a13fc7bf0bd50776501827f0b95076e50181db14760772300ca070d5a17ac3e787d1088517ae35682d68553282c2fc89d90551178e2f586010bc61f4416b45eb918a1f3c4a845e38c02154c4a745df93fe17e4449875f0c89177650386ad0e5d176604c80950ff619922e5ca03097e01741dd833707d203b406c81d4896322dc25845c7956a282a210c66100060e020acc42102b20a0a28bc7bb127912c64d58516894b12942588a1a83c307840a081c28b67284428e83cd00ed16b6507853b079a26322d5c83f0505168624e82d70915166e15e853c80ff01fc4e844ff840a13fa2cbc9cb09ce2abc3364595844e1b222c7c2910b1b2cbc6dd44ff89fe19b22c4c28105cd0cfe158833e819f033c5c740c9818603241c243438a760d0a2c0c2fb0ee515e613287f2843714bc10d457794b229bc0e2453f8a7e283c4ed8a0a8aeb152c3938a0488570bd454c432d865a30f416082d1182a298461f43679412282c3f88366808f16a40234343885628420c3c343030d15c65ab8a028adf0c9c42945218fd220a21dac5210769159e5ad8a068ac31db4508455d8e92281a1d9c3b3140502ae05589fe866725cc19945559682))))) (q (q (q (ReplayFast.packedGroup 6 0xd4224897d062602c424e8aeb05ae142a03fc07f0ac61b74507872d0db616644b98949159a0f8c16b849d0dbe2844176867f092628241d78605042a0e1203fca0f0ac61b7c508872d0dba1b6c3148a2305ae19fc24e83af10fa282407e807f07c622bc2a98605151e0a1c09c83f707f20fc408f407f81fa158c31486db0dba288c33f887d075e1cb41a486d3140a0a04030872d0db61b745118949098213440ae8157054618dc6a38ca50c7a1c446158c33108620b45818d3314ee36145988a090f9a08dc59c8a0f05ae12746e28e550dbe3a0c5088e170572189428e83810e4627ac03f828707e2029c28b882680ff1b6c36e8a230cfe283c3698a05040a01844c48a6d0c761e7434d89ff0b6e16fc1e18329000a092c1418695013e14fc03f8564823f047c1c640fd8ac618a431b8d47194a18f43888c2b1866210c369882d160634cc53b86db0dba288c33f887d1b0a2cc450487cd046e2ce43968a0f05ae12746e28e2b1caa1b7c7418a1118f6281460a895d1666385c15c851d01fa0f8c2a989f3050e36640d18d8d152e22ac641867907e20f8207ec1af0ac61cb450786db0dba288c16b895d1c2e30ac31e8c15166618a431b8d47194a1c4461988430da620b45818d3314ee19fc43e8d85166228243e68237167221dc1d7849d0e6a37147158e550dbe3a0c5088c7b140a1d144a4825101fa0a1c0d881a10eba26f40e683e103a10686504851d0b2a13bc1eb8385011602640dc86350c5903f639686db0dba288c4a48251141e0b5c4ae8e17185618f460a8b330c6e351c65287111866210c369882d160634cc53b8b310f9a08dc59c867f1b8a38ac72a86df1d0631ec502898914da18ec34d85b70b7e13141e1876f065203f40d081ad0d9a14dc57681d0835f158c36d86dd144619fc43e8a090dbe28443968a0f05ae257428e82b90da608143a281af07c6154c50088d5036e06c44de89b30292098c11386c8835f158c3698a050db61b74511867f10fa282436f8a110e5a283c16b895d1b3218a415c8d331b0a0ebc24e828100c2252426081af050e0b9438d83d685cb2844302860f154d06be39686db0dba288c4a48251141e0b5c4ae8e17185618f460a8b330c6e19fc6e28d471c56395465286df1d061b4c50287111866210c381800b131229b431d854b0d3616dc2df84c507861dbc19480fd035e06840d686cd0a6e19841724595836e18141cf81490b2907460e88c831b1a22ac54b4227844e0e7a468caf9100d1fbe44187bf0fdd18d6114839e8c531efc3ed462788fe11121f0c63506c22e3a016c3e10059029e15c851d014d047e24d8a090a3a0ae408f80a71051022e50483ad01160e120dcc1b911a2189c04c860c83772c9445d41b7837606dc47e86c9093a18a240dcd3b103518d657686350bb123f60dd81b70d8512ae50482b9119e091425580a7130922b657688ac91e72bb40d2478198da1e02468c1b911a118f65d2863d174523be0b184b909a1206e3fe881a91d725bc4ab894c91c306a4200846b0c1e10422c0c881082106ce15c858103650dde1ec837691b71d7c58f48d1836e18b2467ca09057214741c644c9830613221c2ca09057214741c2464b8c96282a465c3d708112326502858716f9231656d8889023d2306245849d0d5a252a1e5c593079522fe0c68a0280c722f403145d3940a31ec2a585d281e7147c07948bb8c6e2cc2459c54b12fd22b664188ab8a9629aa450c6331b36368a054c095114101fe054807e913b17a415f48998d66252a44bc7d3077a2192445c4b9140522263e986d910cd1fe669d87f883b70f440ed4885810609ba40fcd3d0bf91f5e10381330505015e02b87748653207c3eb83288863283c2168a87086121e60778aee84a728145198252831f063c501487596662ba20ecc24303b1206e598881b00cb2a7c6a7403580ca00d40ea48239b06208c6c2452993fe028402e83fb017614a2326c48b048a254c36c8b12836709bc32681b290d3122c43440458fa20112437caf9103220423f8c3410fe10c66422831890d30d0415a831890af135c3d6475782921a1428e81888b4f25a42d3441b8b721d5a20cc2c7083610644f445678de6159a303c2430b26181a1e5c3cb08090df61be8acb185617c2429caf115f113462688a028d631ac46d145398a6a14e4422484f87d2212601e87948e57069453587790bdb152c41541a39b4e1cac4f581a31b4607445068e411c8617b44958291084236e22fdc9ff174621342fd484395fa07a40bd45ed874e17b2418cae903d217fa2f7c4c10966253a1eec3dd059220c21acca0b0bde0d6241fca050eea195241ec56d0fb5074e3a481d290770fc4287482d8d421baa2ddc6590b7609ba287c53b0406143a415cc7915d10bc615a82f0880f101c537840290532a3c4f988aa904f2b0439c86fd072a1bfc37d8e4d1c7238ac1e684469043281463d854b0f03320c59e417b82f62b2c6158b328e1b1c343c047cd8c3a1a8438786eb0f99136e45884da86eb1c441ba481b9ad62b52403cd6b16011c7e6b5871e900b35a4580471992161c623fec90b1aa91fee45d87188ff322ec6aa47f3993629a23bccc9b15b90cb61968c708e070cb4639400b865a002a160c2c118e11a861608c728c3b0b0400545d58baa18722ffc5d50d4117662ea8c6e86fb0df42ff429b86fa) (ReplayFast.packedGroup 6 0x1cf444d82dd1b620dec42f8291069625ea074c291072903966c680c281a30b7423540c387b6368c4f583dd08f5015e50586ad00ae224c06189b30fa21f3c22140c3806a282402b80c304fe0eb450888cf014e022c074849d0c01030e3c98a050dc2282c4498743141e16cc4d987d10f9e29b444f40579412284428e874313fe0eb415c80570122029c1c189b1010a017444f86db0dba1b4c5118a0504f224c41de886480af015c5088035035e28141b089b101861f3c3e88466818727fc02e82791412020c13f82b9075a1ab428e82d7093a039407488f7070629d418980c301a2225c17540e985720eb428e80e8835f282402b827f0d5a2844369836106ca082c24e82d70f9e06ba105ca09006a0eb428e80e511ee181409e844881ff1f2444789b281d30394414803d068e0c4a072c2b907b20f5c224848880eb25b4511405793fe1ab45048a110a3a1d0c507836106c612bc0b1853b04f2015c3148a0a80af0eb415c8075012203fc04f83830962149402b823c80eb00d450482b9075a28441b189b1141e27fc28e8a0b0656292434588f909621b6c36e820b01d20394511844710ca006c01e888f0d7e29d41898075093a07dc37a86c68657282415c83ad1422283c29d83cd097216b42fb807b10b60cac4844447941e0f342c984470c26127425e44b1817a13e441f44af8e862814369889e861705ec0f4830a88831cdc598844088f71cdc5068aba88eb387c21d41b38e421f1c4f581b288d70dec37d829088830b743e383950f620a4221dce1707c2207437d829106f60936126842b8e7a0fdc25b8e2a8833226c37d8e1f1039103670f83e087870f6c6d189eb07861cdc50683b5153610261ca8e4d0df60e7a1d3c3a70e710fe61d38e3a87ef24f439c43e1927a38ea1eecda91b7d0f6e6d387288787369c6df43bf8c3a1c3a1dace810df90e7e74086fe85bb3a0c37e42979d061c02148ce830dfd09ee1de82810c5d002e25d832d05a230cc2f88acb18da186c5818a771662369c6de8a0d127a38e46418a6b1a76353c57c8d8d1b4636e41488e1f1c6a393c2eb8ae700161c3c38b87fb0a321c844f5873d049a0b7414b8eac84ef1a6c13b417d8832281209ac17d0269064e0cb8192814f029c50441f984f607e21c6c6e7140502a60548a0886eb157c50343558ace281a19fc8010769088e1118a0686530f745074133840e04ca190c5d506fa1762174c3bd05d5047e6c282e90b1a1adc14884410da203ac210811f1a8d0c2e1ba8afc86030a0446d42e785020b9a17fc907077d00d601a862914150bb63af8798822f0ef44478116854b01740c682ff099d06e65028163163100d601a86ac816b283c3b3879f04dd00d601a87cf0fa20d5201ac2a506020a941768a05141606e40b1853b0e8a19fc42586210c3222a401a8293140900d64ff8893016a00d42b44301941e22bc1a442ed8d5a1c92172c28108750b1644986b3128e1ad44bb8864854b001c50486850e860bd44ae86ad0f66237a151c7cf095d09a627b82230a41098e15c833e84a30adc5c0840883df1aac4b141df84ee1a9c2d181df03de1b0a125c2770d4e258a06ac6cb14a20352032c80500ca201a123cbb90cc62eda113c8af0ba1088e36d86b30a810856356895f05ad083638d8a5483a7179443e81d30bcd02e628f820d0171084628f8576841b147c52c41d19922091c64741cd804600841ab41bf8032006c1ab41b994221b7c25840d581aa0afa0dbca09040e0fc43d541b3941a3a0c2e740fd81fa320a0d8c3e3116e140a0d7c90708cd06b64bb89b6835730543658874834f11d443341a38d5e36320d0cc33108504e663d88ad1409047e50787a112e61a5c108830081fb17640f48aec81cf0834141407f80de1ab4173406f8ac61b6c36e806f0ada1f6c505406f80c20a042b182050dbe1b4c502803500fe284429d8163163e21b444380e7023e11140c6818316960f6c440872d0dba1b6c3a287c500de2814000810f0c4621943ff8a0a80df29b42da848b13fe103450585810616223c33f8a09136601bc1f88a0502c616d42ce89ff03ee103407e8282823f11140b1800707d20bd450484cd07160b1c23182830f36254a07ec2c504dd01fe2b1807f0dba1b6c41e8a0a80ff03f403f85630dba1b6c1858a0a80df0ebc5048a1107a2147415c8515014e1834467811f151e2384037846b08f60534038806881fb282c01a807f0fc61f7c2b186df14221b4c502872d0db61d14030867f136621941d789770362282407e82f5050204e42648765014d04e650487570d92147411d84aa823f282428e84aa80ff00d400385630da6282c5048a0f00fe0a040308035140a0bd436f8a110e5a1b7436d8205144619fc1d7811f092213240df81050eca148c2c38093034e06ac111411f8e8a0a944f787570f06262436a82510c76089a07ec2f5020a122a03fc0350ac61b7c39686dd0db61b4c3a280071422282c1e88a090a3a014417a848b0572288c33f83af095610ac1b28363137a26cc0d982630b2900d650585630da6281403f81630e5a1b7436d86df040a0a043a280610c52288c33f83af10fa282401a878909a21c1a01aca05142214ec1408163163e221c03083cd0b66147415c8365092626f44d989ff077a098c37384b911de09d40ea81b7058e039c190839f05061afc1f484c504d2)) (q (ReplayFast.packedGroup 6 0x6ec20083a3046e14646e28e550c6e09e47158e1701ba006c26c858313e62b042758164823f28244aa87d10f9e128c2b1404d89361f4c4aa8d8505ee0ae46e28e170c52200454b88c511123634560820d0099037670b83db13d638ac6d183dd141a2a6c39e8ba513fe03742708113023d037670b8ac107020372033ca0b0a5e0ae45038097141e280c4ff86c5140a09e402e89cb0c5220040338145093612d446283ff09fe086c3b488c30d5a158c1aa88d908062524260866b09f6107a033c637171e0a6c63282c10d8a1c9c2008ca516060e8c11b8d47012e281c3148d3314ee2ce4400852f1b8a283c4618e55140627fc502854b18f601745d28e2b1c2e3054356865f0ac605ec1aa88d918da249c20183bd19063614460894910ce29ac5988c2b09820ebc54b85f116fe36340728a95161e1aec1ee8a0d153636641ed86b7078627ac0258067166e08ba0d3c3e9050604ac2094165971e0a6c63282c10e4e100458183a3046e351c502854b18f62e940bd8c6d190629ac59282e91a6634ec54b806507b627fc6c68da307ba0e4c39b83b5072a0e7c37d8e4d15362c9c34482470d6e0e8419540d390aa19c204bc6c51406283c06988c3140e0eac04b83bd027e282c3e881eb0d3a2622069ca0f1186280c259848b05ea27fc3628a0504f2017406985b908f218ac50383550aba001c1028403141204fc15c852f114e2a142788b7f13e610140a482cd068e0fa44648253051a05943488695126a24a411240d394061b1450386ad01a604fc3e887cf0781034e4ff805d140a09e424584b3000e282429782b901a61ab417a84f107d20d5404f8093080603d455289c5084a202c4334097940e0eac0a284b305ea27fc502827900ba13c45bf834701ce007c04f80f5154a025c1af852f0832271435a86b3128e069a1afca090fea2b0c3e887cf128e10a4251853306be228a20cc14501ce1d2410d82050d150eae17a83aa881317244cb80f484ab19fc1f687d304a902be08980ae80cf0ae40338dc51c2e23dc56084f30099100e3a485731445100616083be835f122c17a82b506820c72048ce2b141e385c0dd809081a3368c0d78b2101a10fe67158e1700ca0f6c0d989eb035f38ac5078daf138218cc3ee81ae87c3135450843d991120c4a1e1ce1707b61adc4f5804b0e7a387c117881d1c6a1b443dc8daf1b622704724885f06950f0650384a30a8d0dee504887d15820d2c2cd88c48403080c332814513060fa415c82010e8e2952195c5d3161d0c065c785fa85ff14bc3be42e98c6e2ce216dc7e9136d0ade59e85ed0fe50ac64378d8c8437090c10d42ab9c420fe2154c48b0572120a123c113048e10d2021c3a70085075e0eb85fe854b12dc4f3426394120ae4245867907a214bc33f89b3075e06a438d841084a31d8c505424d804e0fc20e7c9ff039e11da11ec801136d08be39e8526809f385c0258e1f07f2013c3688661086a074408980ea84171c0c3754035806a281a0f4c34705b5079e45b834883bf284440088c30b2d062e1cf839481a3283454d8723113627ac70f873d1c6a393c06840dd9536393437d8723113627ac70f83a71c6a138a061ce1703661f1c22b8a0d09c206fc0618ae915f20372005c4dd001506160f4837c82c3395437d415d8e9e25fa056cd33103602b20a9ca0b0ffe0aa208bc801136216ca072cae9113a20c206eca950d62226a06bca230e25032606b82e910c9030e70b84748167385c10540af95821c2a056ca9701c900d63a18a0b006a1fa444f86db0dba288c56140919b1a022e0618e411c861164034c3db13d6368c1ee8a0d15361cf406182dd1c860e5449582910842106201ac0350dbe1ab42a040578aa21964472404d9b320f0a021c3b5081100d63a18a09006a284428e805707a2010c02683ad09160144131806905ea1ab425588f706ca0d8c1f887b70eea05742b484e5060101a63c98a04809b282c021889300ae2844026864f1362200c3ff82ff07821b6c14386030db20614045404d80861e4c5024043942200d402b83d1141214743a189ff015a27fc02e805709662844504851d141608f404182790086024404f80ab126202f41de864f1362200c3ff86a708861f0433f86510faa234a021c04d01ba1b7436d8205019200d450487431422015c4ff823d01060f4428e850d02c214242a6853513fe09e402e84b31412194405f878f05c61964117896112620ee40f3804300020aac0ef404391f2010c4ff82790a56094403440ad875a122c15c818900a21c2417a84ab11ee0d941b183f101221edc05780b307061394056889f0da608d206ec743113d01365088a0906c626c4064805713fe08f4041827900ba12cc5058651017e196447c81170c9d010e32c8a0911f209bc152804d00860a0c15b8933029a0e5c1c88403090a05240f9860a819300d45048a1100ae27fc11e808307a21474505818d0316063c08783f1154e196400082b108c60aac4f9824d00ae063c3a18183006a282450889ff047a020c08782b107a214740c6818b154e118c2008149149627cc1f8865905560fec3b8827900ba12cc0fb832b040a14240a9822f0a5624c406480dc8657063c345424d8506024446984430f8219fa11eca050da61d0c44f420b87c2207437d8291049a0e520f4c1e90e9d06be70b8da307ba283421d8a9b1c3e) (q (ReplayFast.packedGroup 6 0x1d243568b7113fe282c1e6852f0aee0ae425c807d0d8a281432a853b022e027c44b83c480fb27fc13a82c70506135c03e86c50ca902be1e684cb00ce2812048c3cd141214bc2bb82b901720fa414182c706721124182871a811b002c4ff8a03140e1ab409786ad06aa1d241e686c50a8e100c5b88a05110e264c4608606808f1524251400b801628440238a070ac61bcc20189f71415022e42389f880a3319460a837d18da0c841d080fa8017011c00583c71415002e6cc8a0b00a2011c501800b1412281c652851f028a062472a8d851a8e2e3c14d8c6508020b040338a0518f61c9c2a58b0318560e8c11b81850a3231b46418a6b01a234cc6e280e080a3011c0058a0909360ae433c8a0b12ce200444989410e360c7c354400b8016011c1e38a0a801736145c7829b18ca0b0460a837d082e31b431b8047141e351c5038a0b1b32224c65280670e1a2c0c5028c7b0e3a152c641851914d602346528c65171e30541be8c6d1406011c503806718f6320c502854b14d6361431b8d4704061d246158a0b1126366450482b90116147c4268e2b1c2e0bd42458033151206242a6854f07aa01443568dc502920dd420a80c31a662a5c131805d00b601546c689391746278c1c08da306fe142444d83a50a6a387c0f18c3d0015023672a827f011a2a5c6e2809080cb36645058e1707020192046c56310022362045c04714160f1c31b8d8518ca2e3c60a837d18da0a6c1608417141e011c5018109140e023441086ad0e9229c450281a508020e8c11b85191caa31ec6418ca50115023650482b90d5a1d245388a0b11261d7c0a9865b138e1b9414387d11366158404683af0e09022e6cc8a0b1a8e37140688d3314ee2cc40578a9714d607444ee85750842022a084c047140e1ab450589f710261f3c1e040fb94d6217407d40af9c2e0f6c4f58e2b015d03ee632872b14d603d62ba80d481c334ec6a780910c6e2be206ec23f04ad022e7158a0f1a8e385c45d808b036636341a5885d0c6e214a068c893082902be6c680d0808f011c50540678e921ab427c404d98ca2e940bd8c6d190627fc5c7806714d61de40028259022617fa023c0471422281c02683bd07d6282415c8a0f01ba1f4c17a80ae81bb281c3a48ca51406011c508804d077a0fac50482b91b0a18dc4ff8d990776371428f805d174a38ac5078d471c2e2e3c14d8c6508020b04314889f0d5a1b14699820506ea281463d8727158a0a042a58b030e3a29dc28c8b31018639540458d8d152e29ac6418c6d02f60c2c60a8bb9176e126c10080e1022a099c0da8b6b0631030e140862914220fac50482b90a3e122c25983d10312098c0d287af151e052449c893f1286153423f86c105b2096c2d484d312a6108c22a81f3108902be33f85eb075e12740b2409798ca0372032c7c7158211ea026c0471422283c503804d0fa60bd433f887d075e282415c871b089219e424e85ea809b280c0238a11140e019428f89ff00ba1d2435686c516e20dd45028281009a275c04f817701ea042c08489c902e614e42548692809b18dc6a38b8f053631942008ca5140e280c0238a110c5234cc562871d05821b143938b0314ee2ce4502854b18f637145d289ff1c56283c70b8097000e1fa43198e551b321c844f580af182a126c061849b028a147c15c804d03ba0ffa061cd8306f61102057cd47053610046998ac50e3a2ce40bd80af18da192440240af9c2e1c8c4f5817b18da320c5358a971c56283c04587c71b1e28345878a9b152a1cf405785fe812f18dc6a38b8f053631942008d33158a1c741608727160629dc59c8a050a9631ec0238a110a3e2e944ff8e2b141e280c70b8a091b0a2cc406183d1012e243a061ce551b32022c6c68a9714d6320c6368c2b0341025e02883e880cb18dc6a38b8f053631942008ca5140e280c0238a110c5234cc562871d1b8a147c4ff805d1c56283c70b82c10e921ab4362837516e22814393828103f22c0c53b8b39034a39540328c15028a126c204804d1412360c3f4863316620dec6cc81b280cb18dc6a38b8f053631942008d33158a1c741608727160629dc59c8a050a9631ec0238a0313fe01745d28e2b141e385c0bd8c6d190629ac69d8a971a9e01940d386330e4627ac10680970bd204341d080fb1b32169406140979582366404b404d8936051428f82b9153a08041ff804d04ce097c0da845313c9083670b872313d6351c0bd8c6d190629ac69d8d4f1c56283c00181130742366406141a79b0a366404841a594220f4400381db07aa28240c687a682cb1c6c08fc679089103760d282b6812f34cc6a38b2505d22a5c69d83f880cf05ec6368b8f190629ac3bc81d103ad013614181a7114901261028562808f281c08f8b8f0536319416086c50e4e10046528b03074608dc04b8e55140627fc50282790a9631ec02e8ba51c56351c29780670fa60bdc179813f12aa16c46158d85034214646368c8314d606ec02381450812013450540479416025c50789ff140e019c3e9813f118628bc19988c104fe0bdc1798a7505722004444831301ba00640108047059e0b5402440dd94061b142978097140e27fc03387d312aa0bdc50282f30b62283c461827f057223046cc89cb1b0a32942a58c7b18ca2e945c7829b185606846368c8314d62a5c6c68d33182a351c16087271606) (ReplayFast.packedGroup 6 0x20c450140ad832204d2014c04300521b145028a0f140606e405640b5831a0fc2014c029016a002c50386df0ac502d601486c5140a283c3d18a070b7209cc1aa8402815b283c1d98a03090e02d203ec88f0f8a2192014ca0f00521b1450283e0805332945038029008638b45078b8f0536280c6158a0b030a1ab40568a070d5a00a45018a0b0f92088c337807d06e902b66a3863700ba36646e286290d8a088c2a083751a66281410587cd0b12081436e806f0a76058c149862716061c7458f8a23182a395453b83cd03de074c2f88b39043e16f46c282bf1c2e04e425b80ac80fb01bc0f7404d8572126c56d8afe805f220c323402994162e3c14d8c6508020b040058043009a38b45078a03185606146368417017230544ae85f11b8a03946a38637097201746cc86c5140a31ec410853b04f2080c3d181630c4e320c5038ca5074608dc2e686530b72075472a86290e9203ec699810b164a2a5c59c807d140a080c13c853b0b9a194c1f48887037212e43b3802f00520f14089895303ea0ee41dd81710af901f610f81e50d02198403e8d8510fa0952072c043141e124c07286c514090396291820300ee0f3205cca0f05262814362404d8d8a281c5058043141e281429d8a090e921fa443e8a030972017420d8a3f1586212c1f687d30225010e5c7829b01f2319420082c10016281c5058a111c5a37141248801140a31ec393854b022a27fc5d1884d12ce0f1c44980e71a6636144a08c6d0e2e320c41087fb0a32039440c881b009a04844db8a971b1a01940218a0f1406284440084b9049228141a180b902c60f1c50489f70fa6259c162878b06521dac18b844500b616c446480f508be0412021ce55008601a45878ca515290486508880111b104562b18a0b142220044db80f9001622dc5038249140a283c37886f311b2288c1de888b14061e8c0b1827900ba09d420d82c9058e0d2408782f50766028402781208227056c3e5410d8f8a092a002cb8f182a17c463d8c650009042e2d28398821310b40a6838281f328441f340f5941e28140b18a1101720d0c21988c881db1bcc3f540e78616280a072cc2b140627fc426808c80fb206c0268d8d00f902e650880b90cd9038650888b70cd9010e02182a481a309e407340c19422272c45889a90fda144205ccacf0cd1010e50683cf162a010a059c89b018201a204bca090c12025a057c28101f1025e4dc867c8123144c29a850880fb1f1c6d18a0d079e226c58a873d05ba0e5414886fb1c9a0a92035c6b50f86252a034c6bb0b1d01963c683dc809b36641ed404b91320a82023c85d01e9002e005807d009a1b145028a0b0f5a26c44db4005952a011c002804a809b002c02682db141501360488dc5141e01f4508851f001628246c282b90f9225cc50386ad0b4232940268a1104a2282c4478262809b395413f8995145e2cec69989bf13e62a3c60a8a0b035a06545c7829b18ca0b04393840116060e8c3fd85191b32282c63d8e2b141e01f470b804d10360f6c03489eb1b1a28142a58c7b18ca0df46368c8314d634ec4ff8ba500d617f454a85ff0bd2044c032409180ce281a046cb8f17460c04418407d801608f4505404798ca281463d854b008d012e60a8b8f0356075a023c0e51529002e023800b078e282a005c00b009628441e68a03008e27fc28f8577140e1ab43a48a0b10fa1fa456186c516e20fb43e98a050caa027c35f404f8032006c35f404b808e281c3a4889f0ae61bcc49340478016013c5c7829b18ca0b0450482ff182a0df420b8c6d008e06fc2708d851a8e385c6e2807d194a1c3458186c50e3a281463d8519141636642a583e1190618a423f8a6b152e39540dd8d8d07b6368c4f583dd141a02cc70f804b0d6e2c3c2e98c2b0be101f60058a03008e015450386ad0e4a0dd450282810719013e03e85b9140e0d54201804f13ee282a027cd471b0a2e3c14d8c650582002c50482ff182a0df420b8ca5160631b4501804700fa1b1463d8c83140a152c53581bb037e1c3438e85190b720d5450384031b8a138400d8019000612dc70b89ff174a044c09f876d14160e846cc86bf11da174c1ed84811a662a5c58789eb1b1a1aec35b83dd0d120fdc615804e80fb280c005804700aa12e450386c50e921ab4502869f02c60a041714047808e2844005807d140e023442b83e0811b019c502407d80fa37140058a090a5e011c50883cd0aee2e3c14d8c6505820bfc60a837d082e31b415c8637109a361450184b9096e351c70b84010b26023405c88950506395424e813d058e0bc40578091086e282c6cc8369075e0c14188806100ba28144498b1b0d7e34cc0e78ba314fe1f842ad88030e2e30ac06a8187012e1c7428c80ad1c5a24142f1404780fa281c0058a090a5e280c02380930b5e1ab45028ab1048601241fa8a0b010a271407640478a5e12e42c985af0d5a281455881630092011c1f183cd1416224c40088d9045a19b429f877f1191011e2c984b90aee0a0c50582c705e21dcc409843706d2011c11640c38d720a0a057ca09057212e4048896b0e362dda03eca090016280c03e8a070e920ae450889ff0a5e235c057801f0042227c3628205140a058c12940af93fe284450588010e92227c362820511b20ef413a82c702fa0714141408d89160f2a03eca030016023450380af1412)))) (q (q (ReplayFast.packedGroup 6 0x221c48189050146027c0ea87330ce2030c0fb89770cf61b52032c027001606b2002c027140a152c6328c7b171e002c0148c2b030a1ea4535829b05821c9c59e88af02aa351c592840107461c646e2802f182a17c45058a031a66204446881a7012e28343988189000a361457080691b460192002cd47140a152c6328c7b171e06143d48a6b1a6620446e28633078e226c5d28da3000a0682032c89b11ea0e0427085d2805f009c0058029141601e45c7829b004e31941608727080228142a58c7b001600a461581850f522cf41d1895d1416280c0218279005e22bc101852303b201946a38237052638ac503827f0bd61ab424f8d330fa610bc3358a7702ae0fa44788dc51b320fac6c2806b004e06b4005406b80d620446528a6a80f30114503406b8c6e2cc40ad809715c228346d1873103120ae424d889b15b60e02032c8af02a901361588da2808b257445785eb0d3a07ac3e780d6808727fc0218a110052281c505822d1126200446c4043994a27fc5058a07004e31945c78c7b1746213402280b9140a152c14d82c10e4e039c3d48b3d08020e8c014800b115e01ac69987fb10321fe407589df1a8e20440268c15005e18dc46883c71b0a2b8403281a71b8a28341e78c2b093e080c2bf8a9503662c3c715806912060e9c0c38117072a0a4403c8042809b00a4013800b12ba17ac3e989df140a152c0268ca515290136013802f0a46281410181d90c6e2344014800b115e01ac0d98e2b009903ae01489ff1416281c0048027001622bc33b880112ba17ac35688410f9e171425186ef0eba1a0c26d40978f8e019431980fa811b04d40328da3079101e66cc89ff112621345d18029171e01e40758d85033e284a03cc0eb0d6e138452884350da101c62298844805f00bc3208a0a805f2824013800b005200bc2c58a0a805f282450380710c6e360c0138a050a962e3c14d8c6505821c9c63d802f0f522cf46998d4714ee2cc46cc8a0b0c661f1c20087170ff6056c43e807907da280c014800b1b8a25d433f8a0d0fa61f441e785c3011a38ac0c4889b1b462b844088ca514d5023650282030a76044a03fca0d02e501e650489ff078e282a038c32f141501166158300805f2e3c6158184804f1b145058a070d5a01c436d86dd1446280c013897700fe258a013cc2b140e282c0148141005e01c436f86db0dba01e44ff8a0300ba1ab41738ba51446074c6c282d71b8a2e3c60a837d04fe385c3a289b710ca0ef401388bd05d63664652808d187e035435e85e10cba18b2013c029140e282c35680710db61b7451182d71406077c0a0804503a619fc36c849d05720dd4037896314da000433c871b089209bc013858480f3224c4c48a0300fe1d02038ca070d5a1502022c029140e1ab451182d712ae085450587451412179443e87e9081e1d54448888d012e08a40da402f940e1ab40a0849b140a282c01481df140e00bc2a086db0dba288c33f887d0db2282415c851d06ee280c0d1803907e20654306807100fe011403c898883470ae424d8aab0ea5050601488af140e050436d86dd14462ae20a0ca070a821ab206cc14101b2102a0cac3d7089206a20b9c3cf031104e61eb844907e227d203cc3bd112601e2059c9eb141a0582046c6371a662e3c14d882d1606351c53b87cd0ff62cc40b989eb18f628142f8813910222b840328da3141a023444d80b3048e17ca074c8d102e603a44f58d850e6e18cc0ca4189834a06220d0cb0f0269062e40f81a28313385c0464165941a023209fc13f14ae05920b0ca9b07ee0582046c40d0856061c046839482fb0d2c0d0416182fa06440c540fd929e25343e88552811b0a440c88161096e38ac406404385560642014c08d008603d407e802913fe281c5058749141e280c2568a0708fe0b142b48a7105c903f607e8a0f0086023407a8a05005227fc5038a0b11261d2444f82030dee0e2a07ec02913fe28241e38a0a81d3234457081a700ca03a207dcd8515c1023650580fd011a00a44ff8893140e1d1407d820514e2176c11186b5131103ee07a8a05005227fc50780fb031216cc5044189940e088c44989b113661b8c15140fd9416023401489ff098e224c1188223131102360468a0a8097371450681a51136368c57081351b0a012c587408d805227fc0dc80f5140a010c501802913fe2e3c5d1884d18f630ac18080fd0536039c35086eb0a962cf4632808d1032329454a8189140e06bc1df83a30e32080c0058a0f0a460714249807707c617420e2c637001600a44ff8e2d1a8e2b9446881b283730f1c504406b92b601aa0daca070d5a0dd20d9cdc50c520f1c6998b0f1b0a068c03481a700ca28341e781a4835f002c0d6ca070cbe158c58e827281fb039c07e41a79b320592074c9eb141a03a2035c06b0f7e22643f7404b92b62c1c3df806b0095069658a873d030e0e541488191054906563e38187141a06941ca40e995360fdc0ca819101d1069654d81a183220a420c2c29b030a280a0b0ce4f02c106567268296832339340b041899a7a1ff20c3ce5505b905f672a83b482e72ce41ed41658e3e0f6a0adc51907b5054e59c8720827f1c7c391413595f2363a097c7590d15019e0338a06819303340644121835e20ca08ac57b146d03ee1348a0681f306bc4a240f580ce281a046c08d140503961768a068173) (q (ReplayFast.packedGroup 6 0xef44f0405f940e017c3e887cf09461d2444f405f80be000400288c302aa281c35685c503a6015c4ff807304e628bc4608b6d1406130419982e112e2235c16689310146023c49889ff0a3e1eec04f80a10ade0a0c19b82b5023d023e50281a1011e21cc438824f0aad017e41a80011186055450386ad000a015c4ff8073007a04041a3807b00be280c46b8ac313fe000400287d30f4a1e5432183bd066e0bac0e381c90d1e02f405d861107ae0abc51288f8811f281c35687d90c8a13e2031c019003a11ca02bc3c7141500060008a050d8900ce09883888003281c0d48a0f00ae282c0008a0901da20e2000ca0b01a600040318033140e280c04789ff1416121c32f86ad06aa288c33f86d903b602d4467400194160004069c893140e200446c8562800300040d48a0f140612cc505880113960bd44ff805d014a02de4008a07036a158c46c80af91e22a9413d40a580ba028c04f83e911e2034a000c033140e06a45078a030966282c400820300ae090406f8157014a13ac24786ad0a8e0d5432f874906ea262c14084390002288c4fb400193fe017405080bf0476043c2ce800113a90296147858313a208d414080a313fe0aec44982a6811f25543e880a480c7282c50380631126200435688d90e921a2a043ca03090e1c244424063810e282450189ff090e020c1d6870900c5021e5018a07000d018e0e7826e80b3080c05b81d680af281c505805713fe1d2450388011126236444f40579416002c400808712ce193c1de888f00b2063c50184b300ba09e4498809f0142015a02cc08714162004503851f0406002c0318059011e1d240eb868b09da234c2b54059890e0f4403180331416200450380870c9e0ef4447818912ce147c00581d30f76080c50184b300ba09e400389311412028404a8659121e2dfc02c828302360d341a7880901520ec45a140639416021c4b381d31002193c1de888f0a3e002c3dd80af025a280c24384b300ba09e429480630cb22d4a057ca0b1002021c327888f077a259c0058a03090e017413c8b63121d021e28f800b03a61eec503820314160bd424587f10d5a0fec09783bd1126021c05783e90506184448482af018a032c47d88f8810f281c356800b02fa122c17a82990a3e074c3dd820301f204843f289cd013a09840eb84ed0a7206bc043412f940e1ab40058a0b0a3e074c3dd88010406190c07c87e5139a236409740af813e1f944e68759019602bc34f41af855e184202cc9ff11f201642dd8327035d075e503874913ad06a60eb8a090a1e046c4058365140e1ab42a381e5140e06a446c41e593fe077e501848704f215c20ebca07000e280a0e9c03500dd06be0d780f683a328241d682f507a2122c15c8a8f03d21a8c1c141cf82361a920e5c4a3142102760ff809c836706cc50841ad935206840d641c594120fc43c34131826202a20dcc801142106ce40084a6835f2dfc1fd41ad8dd220ba013c81b1662009c40c41a99126282a023c8f3008d050e0718143080d065650881a104d90396502854b18f6319438882c10e4e065206fca030dd2039400280950a5e069c0d280df0f49069e01a806e81cb12cc07289ff00ba1ba431588d7017d0696356812e81cb1ba407241a1939e282a0cfcd330c6e0a7c38e419994ee02ca0cac17b0f01011e6328b3d008e0ada0c2ca070e92227a00ac51f0029038e0718554801701bc005410d812a09ac296821c814b01bc0058a0b005206642e1406f80de281a03eca0b13fe224c142406f800a06840028195033e282c3568223030a19fc36c81d3036a0a0407a8a050ac61b74102862908ca11fc17a8029140601bc03e81ef131204342a98277077a27fc15e88e5090e017418a809f117a093405241a19412001c501407d80fa282a0cfc005033e28240038a02833f067c5018195000a158c0da82230f7a1b740378a2303de119c00083d113020d943db419f81ea2812086ca0b12ee288c449886480fb01f43ff810c832b282c0ef8028831309f41ad41858fa21f3c221417d917e00c20b9c87f060503ae1d6848b01d5059653b8a0f096e38b44088637012d02ce5b38b310165058624a8b6e809b226c574804c812302445084035806a280a03cca0f0a760f344c6884f00f102ce4f587c7141a283c71684b702c1025e46881a7012e02ca0aec94313ed05063f486868227010424d87f1056a0f6207dc7e9033d03ae28e88f703960f5a06bcda31c2e056c1ee89eb02c901ee080807a8173368c6c18a091b8a056c1ee89eb141a01fc54d889b0e7a36bc6d889c1030e21840be839480f700f41a38b2280f3263403d406b965a2cca032cb2111420f72025cc1505a21f1c04b8daf1b622704408885f01aa0572002c0050d89010e43e87e910d500be47988ab10561de2013c1cd037e0962002c029004e002c5058005008a281a002c027001600a46158b8f005e30542f8829b18ca0b043938401140a152c63d81850f522cf41d1895d1416280c0218279115e080c31b805d140e09fc4ef86ad0e9234cc6a38237085e29dc6cc8005003613640ab824115d207544438819021638ac408843511a2069c04b8ca5035a174c587808d079e012a002c0271406010c014800b140e277c4ae85eb0fa622bc356842f1b321f4424f827f00ba18dc5028203005e282c13c8065194a0014715865502c6) (ReplayFast.packedGroup 6 0x1ce00f83ad012a148c0198a0b1366224c0394087827a101a039c049140501ae4a68acd16762c1202fc45d08e2041202bc9611299013e00f87c9111e28fc55b89b314121b6429180950065012650589ff008a008400f8057090e12cc0038a090a46025404186590092013c3e489df111e2adc07589b31259015e3568a0b13fe011400f81d30406015c022801f00be011450587e913fe017413c801f056a01ac3e988970bd624c424e895d0142047a035c045003e074c4ff8a0b0fd22c1c51f8341056a147c356805d04061fc40b0849d093201ac25f85ef07c622bc02389e080d71fc424c82b502c20d0402e88f1066e21ac1dd83b90db2290c18d87b30e91017e507821f0799015e5048523012a020c024827f075a0acc0ac8033064a0e0c07f8037029a04a41cb804d0fa60c2446588af1571013e2438a0901061964291838706c6021a026c3ad0682025408284df02d212fc5a184988093283c10f83cc808f147c010802313fe0ef40a78b11025604a4203813d11f203dc08185350159011650189ff0d5a007c0e985870406147c0228a93013a1d641358261050614a44eb80ab0196031c47c801f0a72112400b8795023a2c1a01ac2030a3e063c0b98a930069011610180f2806b135c141401f9406013401a8c65182a37140238d47003e0014022806100ba28ec02d805513fe2e8c0bd8a0b03720b4c449812d0d0e34cc0cf811b02aa150c31b81a5045a31ec07280570f5229dc02486330ea2366470b80b31b06208c41281a906a50126502822d141e058c0dc800514120254297804901c20d0c069818900d616c443c835d024603d2024c54b1c2e36640b28ca514d501165058045140a11b42b140458092015c0dc801f000a00d40238045077a225c3278865023621ac0d2822d0db2283c25c8163009e065c04b82210132050c03a8238809f12e404589f90a7e160c58f8072808b013401a81b9003e001460a82d118ca0b041df8047008a385c2b1805f018211b408d8a230e4e224c4ff8ba51262039431183a3046e032404f8d990372007c00280350d5a011c02789ed00b210744a48a090982025434c8a5308920292027c637000a37146a38a0f009e28246c181210c6634cc0cc409784860904039c3e91092030a02bc1b90d5a043c2cf89ff1126046a027c0950d32294c22486be808b06e435680b50326257402287d30fa21f3c2178a0f16fe072c027818901c1007e02686ad000e28240398007006a007c50581b9030a0814236811b00ad01ce0148a0b00160bd434e807303662574511867f0db20aa202bca05141212cc17a88f107d21a6200fc007141200d450581b9003e05f40ae8893025a1f3c250811b140a0694298861f0eed007e50582f5003e12cc4ff805d00ae27fc02e81b9000e28241d682f5003e12cc356846d032a250c15c886510b20de404280ae80af281404f87e5016e2842026ca03034e0134084820500be03042368a23140a219c36c8057021208140768a09039d015e0148a0b000a015c0c8809713da139c0be8131096612441ce8a09020a14cc4ff81d901a1073e0d3857881db03b4084c6ad0a8d034e5048a0f05660b1c084406b94120eb427a82830b6208cc1568382809b06e4505404794161f24069402798ca0b441608727141618cc6cc8dc5140a152c63d806b009a1d3c0238ae900fe1ea453b80270f8d050643f8140838b2b7c03f415982b228220a8c3a502a20c72089c633141503a61a0811280f301e401440178022005c0e2409791062da2000c097000203a2025c04b14150726326800481d703ac00541a184ba28220c4c1a10311018e00d80628117068404541ad8a0e27b2039c07303d5064617a800481f703ec505404798ca011a02bc0570051061e39b8187032206b41ca41c79856069c3f3406f9856069c632832c806b00d403741af806a01ba0d6c39f00020a4202cc0591421022e0458a108343068450841a985be28420aec15d1421035e00080d68173000405c419383ce2842048c001012101fe000807e830f00040c340ed81da28420c7c00107c106264648a1082fb27dc508417380021eb20aac6431421050e0c98a10826309c45084077800201da097c001154d04b64098a10824320d4508411b91b22842087c8d7142103e6000851481eb185450840df800211f2069c2ef142103063798a10816b22dc50840a380021412047c00108c101ce4668a1080bf1bc4508405980021fd450580ed0b81015e50580c100150136168874f0f5237145058d990c6601ac0264001940e017c02c8001000a015c1b0880b11d9017e02c81d30002001402b8a090a3e0d841d6811b09fa14042768365141627dc4ff86ad04e6050c02f826f0e92112443189d707d1017e000805714120ae402c82730cf223044c9818480b31ab43e787d10946151a02bc07300ae1f4c561405780be283c445805f00b201cc0008005016a05cc047805701a61f2450389ff000a06843748a0311ae01743568799113e24c4475875b0ec21d2c05187850b8d034e502883500f1016602f8a0f00ae27fc0e98001000a006402c40b580be283c069808f00ae27fc0e98001000a02d402f8a0f0972280a05ac063016a016607a8021140e147c502853b0d5a0162069c05f141e0f34503807303a6147c00080050f7608440d68a04816b018c14a408f80e6))) (q (ReplayFast.packedGroup 6 0x7c50340038006281c3568724800732940e381a700de1c9c5818a651412009c5038a05009a08dc6a3854b18f6319461586ad12ba00146c28dc50042280c5048a07140a1ab44ae8005000609fc2f587d3075a01ac42d82b88007280c5048a07140a12e40b1853b194a148c00280950d5a004c7168a051406058c29d8dc5038e069c0378727160629945048027140e00b402682371a8e152c1018c7b0a4631946158c1505a200146c283e3008e06c4407821f1362282c6cc80e309ae0d5c15f82830e9e000c3d48a6b0376056c02b89b30c9e0eb43e98d33007a2044025836f15c20712009cab9075a034c0098a09140a1efc00283ad0fa6006403c4021941e38ac13f85eb1a66282c6cc863714ee2cc4025815b00fe0d8402e802080d700140048013834e080c0028587008a2cac00987590ad101763df8637141200141d68d330fa637140d38c651856009c60a8d850006138401e802f06de2b8a02bc3bd11262422026c2270ba2283c1f187c90a46080c3258076805b281c0028a090d5a25740168a0f04fe17ac3e983ad0572216c0108725140900ce03787250e4d00b602b800514120eb450481a70a46001404a8a07004e25740168363141626c4019821902921ab40da874905021b0402686210d0e27fa02bc203140a081c10280050bba27fc00b88f8809f1ab4397889302321b94376404d940623e402e80b102bd00ce0668004805b280c25c8a071412148c00280950d5a00cc02687590e9a15a4502828100ee14ec0b1808107be00b2026c1a7000a02a450480950a4608641fe404787c622bc02340498f22061a023c077141d00c61e98216804f009c00f8a06804f00140138047040606dc5038a05006227fc38a86b3141627fc00288930bbe18643824047835e28240028578804f280c5038181000a06bc504801f0a4606dc17e819a8047008400480451416224c1f540218012007c0e9858704062824291857b0d5a280c010802309d228241d683f30151008600f81d31412148c004820315260a0c013801f03a6080c004858714122cac022852314162a4c1d68283013a224c130810d004226cc1b0402781be135c047402383a6080c2c38a090a46025459587590ad20a043a6857b135a160c14183ad010a0e0c1f9402194121f4c3df80a70a72218c1f8401385021d7c44340098002013c50540018002282450587e9009a1efc0048c1501d100260098049003e0004504804d0f7e015c501804700120f3401140099c5630ac0898d831a8e067c6cc8b67004203ec06a8a0b00121ab41de87e90f7e34cc3e787d1039a007c0e9886b004e21cc43d89c313b21d7c2fc873b0cea1cfc42888150c121ed403a88c70c7d01260248a02808f283c10f83cc80470b1c25c843d086d004e00f80010026013402b802303a6351c5048d830f7e14ec5078e2b1406011c1a08413059a3054089819f1b322d9c50587e91a6607340108c2b0092224c21f835901aa009a017c2d10e9e32943e787d114d600bc3d48b3318f61e5c5d2404780022824505804d0f7e0d040098413024a28d40a080488047015c02687bf0682004c0008d831412351c010802300d600045048a0b0fd2015c02687bf0682004c00f82030982020c5398125066204ac1618a0f0c2212740b486ad085e03f41f188af035a0a2428f849901be01cc0bc836704de0db443183e50db20504261804710d5020e1a080130826280a035c33d0b562dfc16681251c56280c1a080610226067c6cc8b6714161fa469981cd004223c402e854313fe05041ac8a3501aa305400f81d31856009a02fcca514d5015e0008a09000e280a026c001141201343f48a0a809b21f44334013800228243e98ac30fd2282a000c01f0a4602541d6801300ae0004095814d0276052c1c789b1141601343e9889702ce0cd444989ff00ba280a026c01f13622c1c1b286170b22137c480803702ce27fc40b83f10516288c4fd822b140500060098001000e280a000c01f03a6008c1d6801300ae017c1a082b314161ab40358c151a8e067c6998e410042000400f85230fa60bdc1798167112627fc041826f00e62ae44a5849d1195000630b8105006e021c000801f075a148c04a8a0b0fd20acc1a082c70252283c1c783f10516288c501804911e2022c34340018ce6164426f833913fe2e8c030854318f603940268a77012e007c0e98c6502f61ea45058d99039a00842a580fb01aa30ac5998ae9103220440004097941e10c40b18a02809b0acc0e9804d02c100066e283cd07de38ac70b80008117205c4fd4087893a1b3c16b8a0f058e0eda035c2b3068202542918137008228d418987d305ee125c36783f1009a0e3a02fc11d160d015e009801f075a025429182030982015c009801f075a074c04a85230fa61efc30b8105006e0c3c0b486ad0d1e0f8c026838f07e2025410180db0c61015e02b801f0a46053409d838f13622b0a02bc05713622b0a02bc05f0d5a015c234846f0145017e260805f056601ac356407387c6049c4578086809b0254291820307220e5c1b880a3011e05dc0b88b428027007c1d681d3012a148c101803313620d8c1b28a0b05660e0c0a3814d06d20e44094839700e60ef444b88650c9e0c6c01b826f0516004c51184270bea27fc0268a0280e7007c1d680950a460acc1c18129028e01cc3e984131405) (q (ReplayFast.packedGroup 6 0x1d2450285470502096c3608b7103f615c405f8149008a25dc10d893f00462192003c0070072005400380010006123450183d11412004c4d883f102660ae401f8a670506052c00b83730032000417a80028033067451a40178002000c1e8848d03a6282428f801306c62bd41f882b914ce00545018133000e00fc1418451029a112c1b28145154203c41c18267074a0c1c50d84a50a9e05d2009c015000e0004001848d07a2282450182b9007e299c009800100060f442468a090572299c003803f140e005450181830a3e0814104820715ea10443bd812b05061d24346828101b1004e00b800100060f4424681d314120ae4533851f01f2153c2a680070b52005401f8a0b028a0be43bd812b050618e4077825f022a18a40098af2802f005c183871b119e09bc0a687d6802f000400183d1091a074c50482b914ce147c047816d01f2153c2a68361000e00fc5038a0b002a18a40a88749002e18e4226825f1435005e1418213029a195c0e44015800e000400181d3028a280c504851f0126282c15c8039002a1d64133825f002e074c00080031406060c26b81da802f06841c284250c1a080c1d28307061a0e6c50284a511e221ac33f8803135d00560008a0903a6024c28f85cb07e200c2003c0070db2000450488830345001e0038a05140e282c4ba867f0fa2270c2b14007800e000450480031416123417a862912a5001e0008a0903a6080c0a2821b1406000c1e8848d0572299c0c1814b0eca070c13381d3028a080c28f80dd0002000c1e8848d14120ae45338a03091e153c0094001940e280c0038000802701c4109400b870604f42bd86a308150026000833f05a500160048005140d00260008a06800b00145048007140500165038001000a001c5014005940e1d24004800b03a6025400282210006147c0e84009840a227a002c00b000a002400b40058016281c00083d1091609940048a0906c20eb445382b906ca052409e800504dd00265038001000e280a002c2fb006e113c18a4001803e002400d8019000a074c0008015141e09940a2851f006a280c02086f9093605fc0f0803b05060ad435483ff02961d1a004c009141e000400f40098012000c51f8a0a801332943568033160600246a38c2b004e34cc0e98c65182a0b4400c8ac109c21d3c00e88110d8a004a00ec01d093a000c6a380271a661ab40198b0314ee0064016835711a200bc3e9887d0cfe282a004c021185600b40e98c65182a0b440338a0500260024270874e8043009c6998d47102229dc00c829f005a0a7400d8047000238ac70b8dc51b320082017c0270036001400c8ac1007a0d2c01683e91a660a7c14e8047000238ac1ab8e17000618443ca8953057a21fc6c18ae10172366c3f4853c803b351c0138d330d5a00cc5818a77003200b41f48005053e0a7400d8047000238ac615835703a6319460a8e170bd61f4c00e834b158215d4270803d005e1e5440883ad11a2360c5708d990171007600e854b0d8a281200ec01d0d8a31ea00ecd47004e34cc3568033160629dc00c829f005a0a7400d8047000238ac0e98c65182a385c001801d01aa366407d8ba502f61ea402f88111b8a008200ecd47004e34cc3568033160629dc00c802d000a0a7c14e801b008e00047158c2b06ae074c6328c15000600bc408804911a2010c5878a9515d22ccc5d18067140a002400e8a0a80870d5c70b8003026a01941c981871536282c6cc808c805b00140e9802d008e147c3dd86c5140900b65078001003d009e01a801f0002283a00dc6c50035008e1f488f11415006e501801b140a002402a8023115e00641f480030d5a25742e885eb085e1f4c19b83bd0086282a011ca0f0036281400180050012282c51f802300060f1c505402393fe00b43f4802713c1006e00d8a0500460012013c3bd1126018c4ff40098032001400482828033001400c86c5140a009c00183c71415011e02c8002806b000c01a851b141500d601a80468093234409f404786a21efc16b89608043000c1ab811302a623440104045915e238c269403580061fdc5834001940e01143e480050006282c01a801d0002281403340358006282c1e389fe8003074c0028001006901160018a0b0fd22b0a016c01d05ea000a00ec01d0fa600b200ec6ad003e28fc6a387e9160e067c699805300f60d1c01e8101003a006c00c87950db2050443583ed174a0cec2398337059a011c02284f11405011603d816b098238ac50786d9075a0114457842f11d2239c46e8545106e1a5a022c1bf075a360c6a38ca503a6319438882c1020e033c0738417160629dc59880bd01760f5c28f807b0032385c024814500a220446cc80448093031406581d3042e101c088816f03ba0ea2023c0891405011657080b8805b1fa4561402780120112009ca0518f622ca001ca07002600145058361136228241d682b90006224c4d9804f0fa6281442d80228007009c65280470006004c0168dc503a600146cc8a0b1a660a7c1b08637182a0b4463282c11b0a2e940bd841716061fec3628a0518f6152c3d48a6b1036012454a84931a8e20445708da301ae226c2108c2b035501260018013005a37140028d9914160d846998d850316035c03480ff161d011e01680051412074c29787bb0d8a2812016c01f140d00864f58048802718a450540038006) (ReplayFast.packedGroup 4 0xa07003e281c00780011412000c0338a0500160f440048a0307aa04bc41d8007091612cc17a86ad06ea0a042a382030a3e0fc4047853f0122153c2a687490572282c01480050cf622d40fe85a71236054400686d90cfe257423f893f037a078c10785590f1e018403e400f801e002c000800314120f440048a0300ce28141ea812f09160bd435683750502151c101851f07e2023c29f854f0a9a1d2415c8289038209bc09c845b03920b2c04d8151068a0d1c193853906461b5c349828303e20daa007c067140a1ab41ba8281141620f400686d9144619fa006c51f000228240048a0300060f541f883d1025e0bd415c848b02a212cc10180910a9e153438d84ab048a04e40ab81ed064e0752005c0011412074c04a800900060f4428f848b057206dc17a83ad070a07a400583f08013002450280668013281c505800911061efc33f40099406004c0008003031a003400786591412282c2598009141e016c2ac8007000a257443488b909161b643568953115e1d240da867f02160a0412d893f05c6134c491806c8013000450480031416080c009800d001e196400881df0a76045c50389ff11260024333886a802700dc2d4802903a6000450580250056000c501818d0022003c143800d000e282400284b312ba281c36286ad036a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080000000000600024000000000000200440a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080000000000600024000000000000200440a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080000000000600024000000000000200440a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 86, 90, 101, 154, 157, 173, 174, 219, 235, 250] 0x4000800080000000000600024000000000000200440a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
