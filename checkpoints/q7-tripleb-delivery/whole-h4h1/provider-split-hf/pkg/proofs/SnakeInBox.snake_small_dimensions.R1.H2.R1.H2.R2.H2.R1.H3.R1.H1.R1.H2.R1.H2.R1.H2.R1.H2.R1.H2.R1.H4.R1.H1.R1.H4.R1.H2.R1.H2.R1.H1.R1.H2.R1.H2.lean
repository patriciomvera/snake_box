import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x188f0a2ac)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xee17c2c857) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d432835) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433863) (leaf 0x12689c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742681d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x20220438841) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21e42c857) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d239c53867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 61 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622b454831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19623c45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c234467851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1541a815)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d452835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43a86d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xea19431825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a625c49883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2b45282d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b7)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xbe15c23817) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8a1)) (.fork (leaf 0x103175) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15224444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xf61742d81b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee39c63867)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3346588d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x10e1bd)) (.fork (leaf 0xe619c31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c678af)) (.fork (leaf 0x16224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45288d) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021e43b869) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021842e859) (leaf 0x121892))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3946686d)) (.fork (leaf 0x13e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2dc53897)) (.fork (leaf 0xfa1742d855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3785f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de344678cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x6d05a)) (.fork (leaf 0x1ca2b452825) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa25449815) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd219c32863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18c7112ae)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1642b847) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be35c6785f)) (.fork (leaf 0xea1942a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21642a849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 62 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee19c2b837) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a232463889)) (.fork (leaf 0xf21a432849) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2844f89b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233464851)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21742d855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3346284d)) (.fork (leaf 0xe21b43284d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439865) (leaf 0x133836))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bf)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x202384688a1)) (.fork (leaf 0xf21dc2b837) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f22e45b839)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1922a444809) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1722d44a835)) (.fork (leaf 0xf616c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x15629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1a432863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61ec39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc214426849) (leaf 0xea1942a845)) (.fork (leaf 0x17a2c45682d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21842c857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e434839) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19e334658c3)) (.fork (leaf 0xf61b435863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10e1ed)) (.fork (leaf 0x15e27c4788b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c428831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1ba1742d84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63b4758cb)) (.fork (leaf 0x2022043e841) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1578fe)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xee1642b847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d432835) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19a31461845)) (.fork (leaf 0xee1bc34867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x14622c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762dc59833)) (.fork (leaf 0xc21642a849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d633c658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e27c4780f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61d439833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e22c456891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc33837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1722d44c839)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e234467851)) (.fork (leaf 0x10416f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d877) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5602c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1a432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a626c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1da2f45682d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bb)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc39857) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d857) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15226444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2e45a835)) (.fork (leaf 0xbe16c2581b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10317b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3346584d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac31843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4768e9)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc31833) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe214427811) (leaf 0xba15426845)) (.fork (leaf 0x1622b45282d) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43a859) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d236464889)) (.fork (leaf 0x102169) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1742d84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x79072)) (.fork (leaf 0x10e1a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646a859)) (.fork (leaf 0xea1cc32855) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x15e29c4782f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b3)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1ae1642b817) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ea1d432835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x18628c41803) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e62ec59893)) (.fork (leaf 0xf617c2e85b) (leaf 0x11a804))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1de39c53867)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10d1cb)) (.fork (leaf 0x1d61ec35863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c31843) (leaf 0x123816))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x11018f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc39833) (leaf 0x106605262))) (.fork (.fork (leaf 0xc214427849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b45582d) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d232463889)) (.fork (leaf 0x1d21e434865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21742d81d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a473869)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b42682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xda13425845) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432825) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1dc39837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822e45a899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13623445883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2d452895)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d875) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda19431825) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x16625449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde19c27847)) (.fork (leaf 0x1da2f4568a5) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c638a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61dc3a873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2022043c841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d439835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15787e)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d42a835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x12622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc35863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35469855)) (.fork (leaf 0xf61d439863) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822c456891)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17626c4581b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19626c45883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e234467891)) (.fork (leaf 0x10116f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d44a835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xca18c22825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63dc79873)) (.fork (leaf 0x16626c49883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2f45688d) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b9)) (leaf 0x1622bc56831)) (.fork (leaf 0xee17c2b817) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422644a889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822e45b839)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19224444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf617c2d84b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ee39c53867)) (.fork (leaf 0x102a03) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224447889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x20230440841)) (.fork (leaf 0x1da2c4568a5) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43a869) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d234464889)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3945686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xba16c2a81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x72064)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19631461883)) (.fork (leaf 0x1ca19422825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18ff1862e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x18624c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1de39c63867)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4c821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678af)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61dc39863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1101b1)) (.fork (leaf 0xc21642b855) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b232463889)) (.fork (leaf 0xf21a432829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1021842f859) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1a233448851)) (.fork (leaf 0x10c16f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2e45b837)) (.fork (leaf 0xc21742d84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3746688d)) (.fork (leaf 0xe21b43282d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213425845) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ca1d436865) (leaf 0x12581a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2644a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x63e)) (leaf 0x1822c457891)) (.fork (leaf 0x1ae15c23817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39857) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11e23445883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e2344678c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10c17b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0x12b826))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219431845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a22c448889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2c45688d) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(finish h)⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762d459833)) (.fork (leaf 0xf21642b849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e42c839) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d633c668cb)) (.fork (leaf 0xda1ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e27c4788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3ac658ab)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a632c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4c897) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18bf102ae)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215c23817) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1a433847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f899) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x105603262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434865) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c48851)) (.fork (leaf 0x10716f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3346288d)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5702e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xea1a432845) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1a62cc49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bd)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc39837) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19226444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c66851)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xf617c2d81b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b43584d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc70881)) (.fork (leaf 0x14e29451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4688b1)) (.fork (leaf 0x16228448889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec39863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda19426845)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b819) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e434859) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xce595242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2dc4b837)) (.fork (leaf 0xba16c2681d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2022043f841) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b5)) (leaf 0x1622bc56891)) (.fork (leaf 0xee17c2b847) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1bc33847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644b889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x10d1a7) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea2d459835)) (.fork (leaf 0xf61742d84b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19a32c6284d)) (.fork (leaf 0xd618c2582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844f891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xd619c31823) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x106a0b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a432849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842f821) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x10f18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x16e2cc4b837)) (.fork (leaf 0xba16c2a84d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be344678cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023045e8a1)) (.fork (leaf 0xea19422825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x20238440861)) (.fork (leaf 0x1622bc4782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1622bc48831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239452865)) (.fork (leaf 0xee1cc33857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19623445883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1c234467891)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43d86d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac3282d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1b432863) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16625c49883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214426811) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2b45282d) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762dc598a3)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431823) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xee1d439863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x20220438861) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21d432855) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8fc7f64405880a2dba20cca6314c22e0220bca0f094e2db220acb23163a2e02209c5e517961772207cb3f164623945a8440d88ba2dc2205c5fb0813088c2f144078bf6178a202c3f717b20fe21ffcf8f0a423e421f6cfd90c163f6a1ebc2230bcd08fe7f4823f1fd50f46426884b04150ef64dc89b7041507de0fb8b66876f26444c98b808767117c5b843ad96da260c61b898087530ef45b643a590862dd21c2c23f0c79055e0ab877116e50e0e2f08b7486ff0d3c1a4820886fb059414b4377886210b410841f183e22d9a1bac985186626221b9c995131e085a1b8cb6d12922b0c4c0436f8c4217721afc9df06bd0d965b8847708b90d7e4f182168233045c08c821086b7188c2ee4345921a29945124343935a26c41054341930e2db219fc485067b01fc077433b87860f241084339a016406a12ec25d1cc50cde12e8e60866b097472f433384ba3972197c25d1cb504160828d74863704146b94319820a35c217fc1051add0bf60828d6c848f091c6b342fb848e359217cc2471ac50bde1238d6085e7091c6af424d849a3522178c24d1a8d0bbe1268d4485db09346a142eb849a3502174c27f19cd0b9e13f8ce485cb09fc67142e384fe3382170c1a3198909de13b8cb485af09dc659427b84f6329a141c27b1949096664b828304b2322216ac28319090b3623c8b70858f0c644898b7285632c9c155c92314a90aa65b180a1094a0422152c46f08b90a1619883b485031d343a78b8084fb2dcc4858a65144d04360868b6284eb39d473b8273924a0ccc5b6425d9cae000472c41ed83da2d9a012cb6302120094087425580fe01da127c389005a0e42126cd3d046234fa123cd5b1aba05ce3c48b6702e506966a58bb91a9904166b482351ad503f668880fd1a25002e0058d231a22344c0d2800b04da09fc691810519ae339c67c800b1a4a340468541a599d62ec467641059a2634446668ba7199d002e142810504fe33a41368cdb04fa332c13b8cbb034a0934127825504ba091c0059019202e312a005c00b18b1091e1238c6684bb09cc638425584ba31fa127c255191d09361268c9e834b09d4656410584fe09b40d1827704f633f467f8ceb19da339c66b8cd9199a333c6638cb5194e041412c824f190e32246418c77034a31d2082cc971922324c0828280850b34046874283850631cc10e8c748507093c63b42818e5e2d8a13fccdd0466337a136c1a304fa33220d1c27f050209b412c824f1932326c6498c871912320c63b81a318e90a0613d8ca884ff09dc65b427d84fa09ec13a8caa84fb09dc65c427b9942000c6514277995e08bc6584275849a09b464e424d84aa0934646425584ba095463e425d84e60974637427384e609d480b9015189109d60058c5684e7091c632426d849a0964645424d84aa093463d425584ba0954636425d84ba09b480a9013188d09b60058c5484bb091c6314259849a093c63c424d84aa0934635425584aa09648099011188909660058c5284ab091c630424f849a31a41278255201e403462042558016313a127c24718b90936126824f2022403c621424f80163142126cc5f048f2d7c62d400b96b63132004c0091802002a121c00917fe002a11fc00917fa002a11ec00917f6002a11bc00917de002a003c00917a6002a002c0051722001a11ac005171e001a119c005171a001a001c0051716001a000c0011712000a118c001170e000a117c001170a000a10ec0011706000a10bcb6116ba2df2108cb5f16b62dea105cb5d16c22de2104cb5b16be2dda102c00b16b20022101c00b16ae00220f5c00b16aa00220f4c00b16a600220f2cad50015078650c800a83bf285400541dd9426002a0edc935000d0766479800283af1e7400341d58f32001a0e9c797000d073e38d8006838b1c5400341b58e1a001a0d8c6e1000506be36c800683531b4c00341a78d9e001a0d2c69d0005068e34d80028343001c34c8004833f001c34b8004833b001c34a80048337001c34980048333001c3488004830b001c34780048307000c34680008303000c345800082ff000c344800082fb000c343800082f7000c342800082f3000c341800082ef19c400441758cda00220b4c66b00110586334800882bf199c004415d8cbe00220adc63b0011056631b8008828718cc00441418b6a002209dc5b3001104e62d78008826f16b40044135896a0022099c4b3001104c62578008820f12b40044103868a001207fc343000903de1a0800481cf0cfc00240e5867a0012071c33b0009034619c800481730cdc00240b7866a001205ac2ff000102ce17e800081630bec00040af85f20002056c2f1001102ae0c280048153060c00240a783020012051c17f0009023e0be8004810f05ec002407b82ee001203ac175000901ce09b800080e304d4000406f81720012035c0b7000901a605a800480cf02cc002406581620012031c0af00090186056800480bf02ac002405d8152001202dc0a70009013e0358004809301a4002402f80ce0012016c065000900ae03180048053017c002402780ba0012012c05b0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16ca166cf41059a3cfa20bc41709522d8a0cacb750c3e177204dc22f0136145209ec231032a05ac09e4687845e1bb43744685845e1bc43744077845e01f403b44bf846212fc0a3813c8d0708bc05e809b00ed14be14e814d0a5e149a340c22f013e01da298c22f0a2913662988b74881f059426c405796e22824503805708c50026004840e837b108c5ef842483772d940dd8bb5037919fe2f08b74817708cc05d467d8bba2dd22f2c5e516e90fce1f98b6e8cf7000447e423d847a2b6233cca2516e5198e4c08b6c8487090c331446588ca2dc233bc46316e119d62308b708ce722e45b54671939e2dba337c17316c21e32180c001060119b64e88b6e86eb0dd45b6466b93162db2334c98316d913de27b8b72896f08c409e43f587ea2dba1fbc3f716dd0fee1fd8b6e846f08dc25b43f987f22dba333c2350f49199611780768063087401841f383e62d9a1a3c005068d13fe27f8b7289eb13d45b944fb89f62dca27cc4f916e513f627e8b72830f08d40c345bb847a16ea0f7c1ef16cd07060e08b648cc306ec5b2406d800601b20dbc1b716c90bd60de8b64837f06fc5b24007800e0bd232fca2716e519765148b728cb728ac5b9465984862d321dfc3bf16d90ed61da8b6c8caf2bdc5ba465580122d42328caef16e9193e57c8b748c7f2bc45ba410b82162d8a084c10916c5177e2ef8b748c7b1cfc5b1463b845e1ba231cc74316c518de39c8b628c6b1d045b145e38e762d8a292c73d16c5148e004867485df148c2928b7e84f72dcc557854109b5030e17780c31a6234cc6948d271a02047c6888d171a0a09ec172cceb19da03260648b7081870b9468885e31a02341413d8ceb018633b2319cb6b183a22e20dcc1b916c918c65ba8b29108615a2317cb6702ca07e40fb462b9b5a204c6d7461186ee0ff2307c4c50411043e0878b628bfb030408e80f08bf327b44f98b808b6716cc64a42e585ca346a1f6c3ed1fbd17a61f68fdc8bc70b9468e45a78b4e33022cfc59f19a1174e01f804f0715174605082d90519173e1328bbb04d117367dc8ac71f750f2e76483cb1d9517166ff88911c0116fe78c89e51e35038e1c480e3071516e671e82471c7516de7068e0f1bfe38046f98bd11bd516d676489971d95116e5b8845b175a1192209c0ef175603b21ddc391172a0e321b7c0550d8a2d8a173cb6f06ee2dbc23783fa83eb07d45b342e188c22f8c22d42df93c227745c0427f86de2dd2136c29b052909362c7818d0aa9091e5b5824705be238c5b3424791ce2d8a0d2c7070e71068e2098b7482af2d9408282c30371055601a81b882270eec5b6410d8f8e1f24105410582aa055c5b240fd96c604345d2811281f710bc2158b7e801706942da8105048e09dc6ac824d05ce0b8400581a304da09fc69c8d271a7633ac68080fb19d6349c0678cbc81f7331466c80fd19da33ac6948d27199a333c07d872516c503f66738cd519ca33ec68580fd1a3d0b861708cf51a023422173cd0105ce342c690800b1a7516d62d28d82834b365c6ca85b51b0a06946c345b584ee355417d831b05e316946c0427785e216d41728d2104ee0b9c68645b59a6e0b9468d8d111a2634d46948bb31a4d0b9613b8d011a1109ee12c8cf084ef09641708cf684b30b942da85b704ee09ec2d982588b6f169c66145b58b3e334a2d9c5b50b662d8c64886c5192516d65b685b50b662d8c64986c3192116d65b38c9300b232422d9cc9100aa324a2d8ce49000e392a2d7ce83000a3a122d6ce911d260d645b845ab8b562d8c7a684a91e9516ae7a584171e9915662d5855916e63ebc5598fb08b572d947d785791f6115667d785751f610fb61f68fdb0a823f621f6cb7307da3f6c2ac8fd887db0fb45ba45a99ff6090c7fe42e9a006002480242e785c233ec174859f04da335a170c2e70b52169c17045a98b3e33522d3ccbd011a32fa2d2cd7716d61f2a15dcdff057638022cfcccd014a333a2cecec31dae3b647648ecb1d7a2fb4759459396de0c241fd4591842e08cc108458b93f627e45c0458780020d442c3457f933215fa2c3c30b060115fe4cf82168af72dcc5138c31145115be1f383dd042101ee03d856b813208422b4cb7515de30f457b4561983e2a422acc5f90aaf15045b945538bc62dd22a7cb75164e2bba2a5c41f01a2108a2a2c47716e1150658585fd16e914ee10f8221041114c65838af88a5f2e84133452b96ca0634294cb65029a07e40df4527853a053413445218c060a841324515844201da284c945128e082a02bc0c116c5015602b805516cd13ce28e851f042113b626b84d5041113a62ac856316fd139e5b789d11862274a0dacb630e7a06d439c44e586760e2a26fc9cd16dd13762fa84c10bcd136e5118b7289b30a7414a407b851a0a4c03d84b9853e084225ac08b01dd12ce7c78a691f2112c64f889f7042d12be1318b9d04cd015e02b86c716d90f5e31183d680eb01d410844ad9fc218b47f143ed9fb23f6c1f68b0f16dd12ae5b588db108622e2253cbbd03e50ee61dc8b6c894336cc6e4449d9bfe0a8c700448f980a1d0a088c11116c511f64ea8b6e88f317ac5bf446996ce07dc5df81f088bf295c6198a5a88ab3f0c11e8fc488a33c642198f1a889b044c5b1444995e630ac57c44299dd63c0220ecf57046e3d6220dcfe5083508fe11f8fee8837) (ReplayFast.packedGroup 6 0x105c24b83750d6a2d8a3cfc6af0d9e1ac479b86b3066e1e7a3dbc6ef04151ed66948d270f6304940958210841b08342dd47af9e223c9203cc0790cc91eb67928f368f5339941638e668f4f014438747a582722dfa3d1cb6d06e6085c48b866a8f4311cc206479f8d723da43cd8f770f3b3e1c7cc479b8d8e16ac11f85b905e2106c18d45198a322dfa3cccb710cea2f9c20647979bba37ca3cac6ef0c75075e26d81d70cb518e631c8c0b0a491e4e5b98a9d0e551e462af824c8c1b1c0c31d45578c1a155a0b9c5d10f2205cc52a47918c5205c42e8478d934a26845c0472b96e61c94395478b8cfa188a3c4c95f12b2196a18bc0c5018e0822163c2c7062e2dba3c3c06900ca03d23c1cabd152a2a423c0c56500820e223bec291177a0a4a3bdc0c5018e1bb23bccabd152e2a423bbcb650cc22edc0e0477596de0c4c21683fa8ee72d9407186e30cc11dc65ba862303451d9e097812d16fd1d965ba862308151d8e60c86728ec32d942b281530ec2064c0dc476196ca15940a9830b0eb606e23afc29d02ca0a5a3aec7bd0f72082a3adc19104111d6605280a10c6d1d5e24b80c108cd1d3e46b88e508311d360da8525035e1c923a1c7b10f5a082a3a0c03509691cfe104853b0e7905b60a2816d096d1c2606287088a630314298473d828a1cee0c484b68e730e2c5eb838e8e6f0a7c39ac09905211cce11a83768e632dcc58d890f0cf11cbe10b8373123219aa395cb730cb61974485876d042d1ca6481867a8e4f188c31686508e4b299453382168e471bd4343471d848e19ca38dcb6503fa1c6601f81ba8e2f2e841fc4297852a2ea414b44a796ce129c0f8460b8bf6182c31f460f8986183a25ac2c309691c5616982db16fd1c4e5b786fb0dc60214202471186120c02387c035018e062c018470d865a0c02038c07300e219f2205c40b16e91c2e116822b04111c26161807d01dd1bfe46b88c10ce51bee0fc81fd06ed0b4616886728df30c2c1048147099208ac378c16b096d1bb626984d104111ba65b2857302a61b9e0db8bc103711b960e086e383f207f410846e181160fca36fc3150ae60e22298c09f00fa14c2305c5410c162dca36ecb65007e07f417a46db96ca0b0c0a281b88db32dd4583863e8daf2d94071838b0372012409f82108dab1c7c31d46d386ce0da410446d1923a19ea367cf251e4e11447868eef1df11b365b587a88d973dc47c243359eca3d0c19a46c99e3a3cc2346cef51e1d1a2e77a8f088d133b3c771427584ea3ae2329cea31d7116c67518ebe8b5b16c42d645dd9c0a386a2d9ce051c4116a62ac8dee8b4f37646f745a59bb237d229ac5351b910bae1758da4865f362c6d242f985d6367a171cd8b1b3d09d613a82e305f20cbc736427584ea3a92171c5a505c61a3471945a58b4a1a2c70e45a58b221a2470345918ab217746f845598ab216cc6ed45598a6a16a46e5453585fa16946da42fd85d60bf46d04255845e0952175c2f305d636321f3c3e7133a269c1ee859088ab2d1c55c42d58ca614d212cc2591a2e0b542d38d2e85e7096417985591a310fb622a83ec8b5f16bc1f6468f88aa1a3a363c5af0d1d1b167c68f9e8d7f3e2c7cf46bd9f1a3e7235ccf8b1f391ade7b58f7c8d673dac7bd46b19e7612a2357cf171e551ab678a8f2a8d573c5c79446a99e2a3ca2353ceeb1e051a967628eda8d473b1c76d46a19d8e3b7234fc3331d5d0976713825c8d3b38a412e469b9bfa384234ccdfd1c251a5e6e88de48d2b374c6f3400b80163702349c00b1b7d0966349825919e51a4e6778d0685d33fcc174431b9fe20ba217dcff31fed0bc67f88ff68187030c6d442d78186369a005c0c3001636aa13bc2d71b1d030e34982f106360bec06182771aad1a4e16b8d928d230b5c6c842e99fea0ba211fcfe7047d0fb67eb83ec8d1f3f541f645e99fa617a22dccfd10bd111567d684548b5f3eac22a459f9f52167a2d5cfa70b3d14567d1851489533d2425443379e8e0cda20ecf45083a16ac7a8441d883a3d72199ce7306650c66738831885ff39bc17f45ad9cd60be213ac32f0b5a16bc73482751cf116be2d78e868b5b16b474a425d9c72097217bce3705ed0bb671a82ec8b6338c4171432f8d1a0cbc2d88e2f0b7238fa2d8c5b11c991a3670c868b9c061a266f685dd9bae16ce6e385a99b6216966ce82fd85d63622179cd2d05a90bae2d385a505fa0bcc6a78d2b05d516962d28d7a8b4f34542acccef1a050a0e64182828673320414142e986720ba42d4900085d30ba48044339867215642d48ffe8ab30ba4803445588aa3f042ac8fb688ab11547e5459f8b3e3efc2ac8fb48b3f11547e445158a2a3ef42ac8fb28a2b11547e344a9895216ac7aa44a9883a3d8219bc3370b563d4a19bc41d1ebd0cd619a85ab1e9d0cd620e8f5a86670ccc19a82751d010cd62d78e8e866716b474e431986320ccc13a8e7e866716bc74643198b5a3a6a17fc2ff063209d473e43198b5e3a2a17fc5ad1d310be617c82ff04ea39ea17fc5af1d110be62d68e9684bb097417c85b91c8d0be62d88e5485ef0cdc17b85b91c890bde2d88e5285db0cd417685b91c850bb62d88e5085c70ccc17185b91c810b8e2d88e4e85af0b5c18c80c31aa60be216bc5a51afd0b5616a82ff05ee0bb46a842d58b4a35f2141c2e30b3e169c16b828305aa))) (q (ReplayFast.packedGroup 6 0x4465b1810f17320442358c6b10c4902fe05f818b100923ee47688f116fd1b0e17e853509421f846cc405980b21b0c5b348f980b6017c13245859e4210762c28f33083923de033806f04c9018e031806904c923d6420883f04152146010801f0f691b165b98f6d1ee63e2436286b7047e205c20d85b910a216aa479c8db16c51eb63d6833691e33b241f28eca91df241c33d48ed9d960f8476446c99d922fb476543358d920cd2325c64b16e11ffe49d87ff152123ae5b281c1172e06fa155cac3055523a63b78a9f09b5239e1a187948a331464091812909e5238e07b821091c30984032826691bf37cc70442f39a020bca3f8cf870fe116762ce882e91bb00ec0fe81c291b30c4437144b9853a12e246bc041058603b23a0c473018e1d0246acb750c42088c33f434986120d243fe48d196e62c2442944dd8c461372089cb6d02262f6c1dc48cf86120e4a466c145038508661c68bd5071500b6016804901d9085610a821916fd174e07185d30421232e79288c99f32231679b8f87066e230e24f8f76917f2d940c888b48cb3231c5568658917b2f541fb431396de0c4c45c410b82122eac08540ad815a2dfa45dc42317b610820a4c147029219e245ccb6f07f62e7c1fa48b191622dca45bc0a1084522d65b28565115122ce41c8b0d15f5226644c8b66916319e4607865a915f210c5948afa915b27dc39288ab800610f410848a9808206e2272c34d09c922960a582609147248433d489f96122bea44ec14511370b0c1304141826605045bf480996e620241054899808e0b640f64897964e2bea44ac6330ce6091c0fb4893820a0bd204bc8c511921982012c097004a152c1084891964e0ef457d488f9d662db47698ed50b6a3a7c329488d8f7e2d9a444c0410ada0e223cccb7108e61e6204bcb63022e025c087421b81de018c07842139b5a36bc109821b0421221e25287178142107a2c9c3090e2e164a043c1b9010e1982442cb630a4a302431a488384c2023c1324881823604745bf436f865a1c42081c1030421016602c836f16d921fe034806304bd0bce12c82f31016344243ecb6f011618241f948198bf60fca3f8cf990b5616e23cfc235042d1e6e5b8882b17d611822e6c79b0b9a1fc23cdcb730b9a3e2436288510f350b362e682cd1ec63b647748ed30f3d09de40c8d9b16ce2d946c387e104ee368c6db46c78b9a1e6a2d7c5cd0b5d1ac616686b0866b3d8c16683348a2b173428a441d859a1072348c8190d2116b63d485ac85ff1ea417f43198f520c6234fc7a90d3d0b5e40c82d685d7206413b40438086206417540c39032030a13ac04310321ea413a45a99032010c2d445919032010c2c842f98086206417c45359032010c29a42fd9032010c17e42f39032010c17942599032010c12c45599032010c2ac8df48d2f002c34b469580161a5235bc5cd0d8d0fb62e683ec8d1f1734347459f8b9a167a2d5c5cd0b551ace7b186b68c4b3d8c3594337859a0cda254c2cd1e7a12a22c2cf631ecd127e7b18f6885bb18942c2849f05ba191c291487b82de12da43ccb6b0f7d00ae0dc802b037d21de0b8829490eb12747064873952a2a6c5c040f5842e1c9448c8a5881e703d45c980f290e3247c3de466d8ce230b4336486f936626d4105486d886e039410846e996ca010416186e8880b2dbc1bb840490d73b241f38eca90d311dc01b80ee90cb00dc39c48639bfe0ae47004437886e10fc5bf485f879200f41c7485d86a20d5c104485b96ea210c595865088c32dc4239846088132dd4311840890b32dbc239840485c30b845b847e996de3bc422887e890af18a40b8828e90ab04143b7826890a71c9432e485189663e62427c04310320bf425085350c56366a424c3c5078e2dfa192c33b064a0efa423c0f1173a03d2422c083053e09a2418c153106120f6020848509691fb630487ec906301042b981c2905f2db41e58ed690572dc4239846290530f2c7694827847e16e420d8816904b2dc4232879906ba0c5a411c64b16ea2d0c5b5482196e20d5423b845c903f124c20f481d953a2a4240acb73160e1a4e48384da80172064349881d1b32206c40a800a903b0b5c005481b8fc2361240ccd4b020a353240bcff905d1205613b80c290271c0431d481196ca00d42af880f82a606e23bac7e30eea0842406cb2915f5202e694811f1a4d202648184da900f0cc42498426900b00d401847a18f422dc20d3c63d034e18da022c033008a00c2401c49316da105c1b987b90e5d20062c485548faf2a743eb47ff956215d45b947fd86560c023fdc039006101e604980788e8f1d243a38b808ff32dc41b087f78926116a3fac0a904211e7e7738eff1e221e7a3f9c6210bcd024604880788fe33e24362879b1f323e6c1ff8f7f1f051fb604587d0841f36b41078dae8fd718ac6cd82e28fd33be419ccf0d1e41096668082588507021437140438672010c14147e79da61f967538ebc8fc72dbc042843108091f866d682011b5d1f7e78c84431e351f765b282110dc600ec3bb47db9ee63e0a3ecc08309e51f5e5b98aa50aea11f45b247d585e20c6a3e9cdd51bb91f460a982608f9f17dc2f347cd8a960462258cf1909623c6a3e5c127042111f60a984fc838b11f40e284de8f872dcc4878a9d03ad1ef6480867a8f770d8c1ae82088a33146c28c47b996da) (q (ReplayFast.packedGroup 6 0x156234bca2b0d2d002e515800b1ba2379a11fc4ad047d106e256841a951f3b7c7734a8d9456373a545ca2b1b992a2676f8ee8950f2dc449e8b7f09161192541c7bf021a2d9c2c7887116d929de2ab85f70c7d093e1c8824f01fe12e215ec2bd03f606fa477c50911dd29d65b689190e5e30141a0448f891e18f23d1cb6d140e1ad43d14a558f0a2952539cb6d140e1aec33148fd9662248c52e45e596ea17945e685de8f4b10345d78464809b24f447e40398072013227dc1530bee13da0a1c4fb0f4a13dc0a184fa94e311dc3c04827895a1a3c4134a6f895a3db43468f271226230c4a486c494db041433c4a6b8aea1982454c575153e22a45b24a5f960e022c5b74a578b660bb2527cb6500822912526cb751612246a525cbe1070d2926108833b06060e3a522cb65028e290e2b981b8948301ac02488e28947128c2914a3f8152028c0e0416382c604fc25b4a3d8ae60e1a4d4c153135128e675986c91d691a565158dcf0d2916de6fc85b69467091c33942b996ea2d0c32b42b585720ad410847c58f8a063c5b346f1828e1bc2515cdc3044a371243acdeb1bee21d24eccb750c462762514c03f0715289e29888e893b32dd44ec867c89ff13fc5dd84fa805f00bc1084a2596e211dc4fc4a238c461f3a272c03f09c9287e4618f8694372dcc532865a8eb7121450d419383261d6a50cc52f143128762ee85ac943700f41c94a19897208440448268942f10945d48426942b0ddc1fe47358c461cd2509cdd5093a377446f4a118bee099a507c15314130b0c4224a0596e219dc5f5867490fb121443e49ff829a070a4fec14f05e90ece5b8849b01820eca4fccb71093627d6060867693e7188c2e8414b829604f24f7c2f313db33ac0648cec9347377c6f989a293d723fc760447d96e6157c23e49e9818219d24f3c64916e1279649f89410415278e31185fb07062fe420549e18412027e04f841e8f9f130432487ce93bf2dcc54e865a93b32fd42a94835906a20dc10542af86760abc42449d58e0e276a4e9c08d011619c24abc10502a6136a43ecb6f062a21f249ec46b12791e7e21e89f10f3d1c5e31487168c672dac41c86328d673b242b78eca8d370bb47048e1e8cdb3b243368eca814f029c10844bf8b621a6a17bc0550742198a0b7c16f097d0bb635982ec84bb1acc34c8df904ba383434f8e230d4a0bdc21488ff0d523b043588ed70d723ba44ab86c68b5b1acc2d649d18d660bda34ec6b30d39273e359825c84eb1acc13a49cd96de2c3426f49cb883e108424a80fa8f3f1e7c10849c7863e0c024e2c48516dd0fee5618a90819b108c210841704e619aa026c0cd009a00c2141c3fb07ee0c3c14149c38bd617c44b149c18be2090a4dfc1710a2d26f62138061083d1676761859c813b08a404e8076902f3be478986af0d621ae435b823f102e106c2dc85ab1f323e1c461891313773c9436789ab8b7e3c123e9ce0d0b6e17143e949a98c1209824d2cec9134e3b2a4d1c49d1c11267e2f9824293372c1c44b4999810603e24c9c2a105362dfa419cb6d0b2e014c1da480d9066203206dc0db01ae0e3a4c8c59716d915e62ab85f50cad15d62ba857916e62a7c5b2498f8142125c20f46b39c5a0b2c71540c38d66030c4c68da28187030c6dd498d9b5a36bc6cd8bc71b31166e2cd8ac316d9262e5b9876f121e136a4c4c557160e0fda4c3c74b0ea2085a2e0c5570b82195a4c2c08b058609844c1cbc904bd1f065b587c0867b082418b833c86430c841804981810a03b403583f892eb1574185838892e309cc195866292db1214020841292d72dcc33c8c2f0cb9259e38f87210415258e0ff81fb16fd25861e88afa92bf084425c808912bb018c47b88f9017525665488c1a92af3bf47cc8f111f0e3c9448988c292a32dc42498938929b361c1978b651b6e36e43f08d9905c524e65b8834b1271252e59786549293107402ccf211e4616fc782868a80ab016402a8b629287022c130493d88ea2dfa49cc46f08c924de43788ee8b3f3e542cf49118aae0b923d4cb6f07f22e841fd469b9da60f2c44746998d361a646ff8e011bee37ac5e8474f96e62c2426d47338aae2c1c46a45418652124c20f42e596ea18fc614864e835f34441728258835306bc0d4863484fb1cac5b987250a82304458d865f04fa244410b873307f518965b1874f0e9912a65b9841917022c4c33c449f8952127a17fc4a90c490bb617682fe85af0b5c6dd46b3818636f224fc49f0d650cce24f8f7886330c643d483331d6124d618c8eac91ff0c6475543379e720cda2cdcac50b362d9a397c72f16d9239e0cc88fe8ffb00543fe417f82fe239a499c1830a120b1c33d485390a62dca370cb6f0c121b82418c2c3106121c649c887092632dc4249834b0ced1ef649f87bc8f73124c3dc483b8ae62d943d9478b90722dd441d878a8dff1bfc5b5492f936e1b42496c8370dde1b520b6c18902d924ae5ba8b0715e10d161a28b72817f013405f434989a20d22336c99d0ade269c3cf45878cda2dba25ec4bd065a161a3b1c76316d524a641b86f50dd61b52197c691065d249e46d8b6a924b2c9c327491b907218fa48bc301041124565838b7492273cdc19b48ff91fe2dca484c57704851ff637687fc920b26bc5ba48ff8e4a1db433c48fd90920e42474c4c709920822402c8e916e5) (ReplayFast.packedGroup 6 0xd1c1ac83a3074e2ddc054859b16ca0b0c5b58b6d00f20d1c1ac8b7716e6054c2fb83a7074612042ba8b7881532dc41b180a90aea2de2054cb7116e617dc5b28153058613ec01581bf09ea1324474813b01520564412822900fa040c236847b04d605d405645d586b21fda2e5c22704520822240c02b163e06fa1a3cb6d0fee2dac1a38078884b017c03788ba869f1c3c5b8434782be2db45b282c30b3601043df8b670f8e1ba45cd858316e62ddc4f28b71045e1c3c2498641170a2cbc113814511d607240fd86e30e7a10dc04185c30b962c4c211407980f22db41a387f716d90d1e1a58b7080f32d943e2815f16ca01045b68b6b0586166c5c1858300f20d641d18395074e2de42ba85290db606ec38d838706fe07ec244848116fe1094579815908760d1a03cc34f16da17545b58b83069e2dc45b68b9b02be2d9402082c308ee124c3208391165e0e5c1e28af3038205340a2833b00f22e122eac2270ba901e6062807895e71b8c5798962869f2db41a78b6b17062e6c5b2870f16e11fc67778fcf1dfa1adc788823f1e4a0bec48982e911861fc420d4b85965e2db45b2820916020ca42e583a9137a1b8c19d814d03812e0e5b387be8fef1fdc5b8435986b22dc25bec5fb1ddd2c7e27b84f50b962c7a21cc4810721085678c8f1b1566110421c821496f7387c1768ea696f330845484b77903a3082541c93b15052da65e4828e96c305ac2e845b396ea2d0c5b98b590b65222e3bf8a670eda222c3334b5f9e0a21ac4558b219dae1aa454486b11dfa1ae47888b2084c7098c5da826496bb15d42bd4b5b8942377a55bcb750f9224ac40e893f07a11e3e04c877c88ab2adc22a878e96b32dd4495884d15a116ce6c382eb01861a54546894d1516378c34c863110ea1a746f5891b142638944e8831916da0f2c75a86a51d3e23fc7608ed715121a9c24e8dd51f9a2d943f08fa1161e2a3c3df87e71b360bb41718b550b6524f640e8a910aea13da099c77d08460a6c1508993127a04cc1c84ad18f8e2b440864b579f422dcc58785431f9d2d5625085a696a70ddc2b54b5188363e5428a85e88f3f3c6478d87df0f3d2c3e7bf8b731eda12cc5874b4f8a2a2d362f4841a9697194c336868896933aa475e479f93ee1e7a5a3c41d1d4e3c845a2cebd1e1a2cf67698a8f1df109c61378271083d2ce64148a8e966b243c4ef4b338aee2dfa597cb6d06460f0c1d44b25829a0cea590c8cb0d8d2c7e0548102961f3c1477f8b0e96333c342c2456b884e108c191856a962b387c1764b1380be09aa1a3c21106760d1a081c427137a040a588c329083d2c3e78886af0d9e1ac448986b911863e1c7cc8b0b8b56209a582c2270bab08a42ea820916030ca41804425886e024c21241598c2a0564213404d8696013257fc9bd0675296e60a8b2f14b5267e162899e95fb1f9c5474af990920e461c88b97071d296e54d887308322c8452d4af596e617dc0a9857311d213da579c61513792bbe5b9857309f51e7635c88c30f3a1b1a563c57509f52a0e5618c2110391f66423803b0fb203ca22ec45d16e107164878b07038928b67c78a691f2128ae5b880c11041200e77d8f0d00b228ac7904549858219822a1cb4315e514de577858f16da2bd45b885470a9214dc22d854316d51f2e09087ca8f87243c54e8a2c8a87188c24b8b631276150c2a3859b04460f5c0d18a230aae1f0c5b9880315062b1c38f872295ef08ac3784af596e215245b58a7116ca1eca406cb0d10192bce58388ae95e302840854aef96d62d9c3df4aeb8bda0992572c20b15bf1c0c4964add921e2a7458d84da95b709d41e5868889f713ec5b94ad988f6090a56bcb43164e22ca516c76d14592b56329868892032404451499d933a0d02569c477071114de2a1853716ea2b4c5b28b6b16862b545b88b7515a62dac4268b650a9229c45414ad596ea18fc495881716e52b4e5b587b292372dd4586891a8a5b14b452e4a738a1229ca568c50915512b3e5b18a070e0e18f2565c75f00f51d5e23b8756849f0a8414d893d049d13fe27f8b729593305455841d596e6085c39281d50af52b1e3e48a988fcf3ad45b68e9f07961f9a562c5090da12afe41f88410a122af447a46d1920e1b4255ec9070da12ab635c88c315592ae64c98294956b2834501841895671f7c108843d9e3210f478d4a0b844e12da4cdc9af133520a675a8b6d1d523af4414465594161952558c19b033e117a556cf871ee6167e7cc8f830b3e209a455cf191e361f7c45584b095572dcc0cc819d0eda214a50dcb73121a286a554c907123e19ea551c62d0c46136254cc84b109a14241e8891f126d24be483892e934f269c3dc42b59bfe0ad4700445f8e4a297422f89190efe085a25bc145096d0aae59882aa902f054c40b4a7594ea085a3dec9af12421ef254bcf1908723c6a52aca5504150d065b68341180a19aa549c99d042d28ae2288eee93db16e420d48178aae2c1c27b42f393da0bca256c4ad102d1b0e51589ed0d85097676f84ad04b91b1625686c48b9b12b42e642cd9dbe12b4166484f945627b442746c7895a1b1a344cedf0d111a9e76f86a688533b7c214404393da010a13ac9ed145609d22d4c9ed145616a22c8c9ed1456164217cc9ed05f114d64f68a2b0a690bf64f682fc84b327b412c44a1945612822acca2b13da)))) (q (q (ReplayFast.packedGroup 6 0x89c227807903722dac3df8b670b2e2a0c5b6444f89f2141c28e851b0f7e2d9c36c844f05861c340e0803504111b663718963091626f2343cb750c2217dc03c81b916d6178430f8b7108b219fc3868227062d184603c81b916d62dcc3df8b670b2e2a0c5b645e18b3612ec5b98a9d16f224ec5b6859716ce1efa28ccb650082290a282cb750c3e068a229c0fb084d113e0af844f08a61f6428281270a31176e11a82108b6700ec0e0451f922224f2282c5070a0a147c08145a3903a2dca2d0c81d158e2a422a1c64b0a6712ec40e8b72837301e40dc8b6b16862dd430f864b0a16068a136c2d304d914065b884770ef611721d9c04108ee0ecc18f44819c46274210acb65042a1c64559446d9f1e29a47c8443f96e6054c5ba863f14ee205c28084f4837306e45b287c516e2010423b831f0db60ece384885c874f190423a899e8747054c508431f80822b4a0dccb6b00f22d942cd85750ae62dcc18f8b6503721f1218fcb750db2213442587bf152214240e8c99116cd06e603c8b65172e15dc09b857516d6166c18f8b7108ee02fc1d18b790b2a2efc11185310c3e0d640dc8595177e088c298861f0ef61bb40e88030837306e4386873f062e074438743a396ce1efa0e8c67703ce122c55c40bf8aea166c5bc8b650f7e2d9c1618b97128a251c1ac810d11ea08bc1d3870d017e089c18b8209006221a40e88239038102fe161810d11ea0e9c1178477172e05b418b820901de02fc1d143a7845e1dec37680bf10d20e8e5b1808d0e3e204a1cac4970ced0c7e03c8b6b16da165c5b387be85cb26f402788e285ab36dc54540ad815a0e2212ec50105ca155c27a41b9828a21ea07ec5fb0bc1037e3fe820880f32d942cd82c300f22dd412e8b6b168618c448d8b5916e6054c18f88710f7e1ffc3e287c9021a2d9c0df81b907a207340e481d10e4e29dc16a8bc904be0a3c04680d701be029436a80fc863f2d940f180410ae60aea16ac5d1051a09845b180a5011a1b5215dc35908d90a067698a8e84bb01e45ba859b16d62d0c12e8ab70f7e2dcc3748b6684bb01e45b58b6d16ca01041408b65008201e45ba8b6b168618c45b6815f16e20d2c23b8ad311120e442b9815d078a2dcc79789930f7e24ac5518b67044a16cc12e877c85032dc4797834b08ee2b4c1d98573035e16cc446425d814206ba0aac235130d02b61ca838680f32dac03c80ad15062dcc3df86e916cd05065b2893b0f8a24f43ff815511d104ce37b8686815b01e45b581e316ca1f145b58c211d3e01e45b8813306b2151422e8e151b0e0bac0618695151a1d5c0d7894d1516378c34c89cf0d3e2d9402083890ae62dcc259845b082e3db45b18b6b019215d43fb8eb307223cbc4a3894505863dfc2cd8fa10f7e04345b38d9b0fc2056471189d111fe3b0435080ad038204140a6857b14ce21ac1f38ed715121a9c111862304ba15ec5b98a99160e1c8c57d8853146e050212ecfcf0aa62df45af41e38b362de42ba8b6500821efc5b387c5087d05de140872482831ad433440ad82660d6403c8b710eae06bc4a68a8b16ca2d9c3f08d871b360b8c2508ddf0a8a22243fb859b08b605dc2d085a305aa0bac0618a8d1bc601041c4857316e612cc2458e151eda15dc75983911e5e3a7c5b58f7f1e0a1a547d081fd039a07240fc81fb12c62acc30a82bb0bda02b41eb80a91dde09747e785db0a862ae2099cb650f8a2d94020807916d6166c240815f0c962d940208e9f00f22dac1618f7f1e0a361c17580c3151a1a547d0894706b215145b88f2f071222241c886410aea15cc1cf8e1516e63db475987bf15a212cc5b38d9b04ee08bc3f08a8b1bc61a644e7869f02662dc45b2870f017e031c02a81e703c62d8c33b871f082e122c111862313260a6414b89270eb104ce0ac8e2313a223fc76086a102663a7c03c8b711c2a361c17580c30d2a2a345b5859b16ca0d64020854507121efc13b8a8b1bc61a644e7869f0ae6366c5b387e102b2388c4e888ff07220e7c7598ec10d4222240af85a10b460b543208f2f03fa07340e481f903f60c7c2de85ed12c6050424583d908461b8c04c431f95662dcc2598f6d0c82192c7bf8f051f4202a47778623085202b43548ed70d622a2435c8efd1e223c9448988c31f0e3e642d588271f9e17642a1807b068e0a52099c1c1020a05340a2857b0412299c43588ab1dae2a2435386a90d621ae411181330bf6171c3f8413396ca01041c4857311120b0c3118e9f16e238546c382eb01861a545468de30d32273c34f8b650fc2056471189d111fe3b043508ed715121a9c5b986411e5e192c7d0813305d6030c34a8a8d1bc61a644e7869f02b2388c4e888ff1d821a8476b8a890d4e2dcc2a18b5705e60e0c54782e301663b4c2508ebd1bbe3a9c1768e1f093a263c7048b630b4a1c044968dd4826704cc6f58e150c96175c0598fcf131e2c3c0d78a8f05c63b4c2508ebd13462dea099c67f06022a6418f8133091610441d3413387222dc433b81330192029404c8685074512063df8b7916ce15d421f446d95a62dc221fc6e90db62dcc568822f16e2217456943a793261df21d1c02d04210d1e1ec899282b30bac0618a8d1bc616dc6ef82f302770b8c25040ad96e63b2c43588fb0ade0f7453382b7087e14cc1c240a98116184203ccb650f8a01e45b68b6b0b36) (q (ReplayFast.packedGroup 6 0x2dc423b80c915fe1ba45b98ad10e3e2d8c0f18359072900e61ab80388137020404d418b845608b442e413780662dac0568b7116ca0eac759892316062bfc2cd818b15fe2d945b58b710082166c09b835916f215d412583b2826f166c01980ad12462dac5b28b71063e15d45bc8947128a20d4122847707222bfc3748b7315a21f1456f879516c6029416c813683170ad474f8d8705d6030c34a8a8d04ee2a2c6f186991baa37742db869d0d3e0aac6f58a131c4a274447f8ec10d422d945b88e151c3e0bb4753859d15121a9c111849d0dd22dcc2598f6d058611dc7bf85bf1f420d644a3894507223cbc54c818b10460bcc09d85a70bba16b40e88a8f1dfe1aac35886b916163e1c46189131e4a3c4c77c8eef011617ec29781ae856b088c5b282c308ee01045bc857515a60e1c125835110ba0c5c03e807701f21a0c293805d11f62d8a0d7c02d1429062e7978e9f1b0e0bac0618695151a09dc5458de30d3237742db869d0d3e3b043508ea70b3a2a24353849d08ee062c2d685dd0b4e04ec57b81ae831716fc0e88a8f1dfe062a155c6e916e62d941618b7108ee010459882ab15621dfc3c282b5128e2afc284870502661a1410b841316c6281c0d342b596e22d940208b790aea092c1d941a791b6069a125cb6503121b6a122cb3114aa1c143ca41e58cde079422a418b8d56088c2df8fa103163be477786230815062e7e7879c82eb062c0c48208826f2d945cb8577026e088c0ec8245049607040fe81c9068e05d414641d98c460a4a056cb6516da2dc423b834b07220e6c05680c908c502b65b2804116da2dc423b80ad0ae62dcc259859b16d615d45bc834b07220f0c42f83cb15fe3ad46c382eb01861a545468b0304ee2a2c6f186991d3e3dfc0198fa103b22d940208b6d16e211dc056857316e612cc7b6834b0722217c24483cb15fe160c2cc8eb51b0e0bac0618695151a2c0c13b8a8b1bc61a6474f8b6b1efe00cc2df8fa115ae3f3c79782bd035e04ec6ef85b70d3a1a7c35282b516da2dc41a582df0c961fda16fcb6d16e200cc5b58b65008211dc056857316e60af45b1882d1662166c56f88db0e0e1954086892114ba298437f8673118e0b7c4ed8418856b37ac4d18e151c4a387c4e882ed11fe3a9c3f3859d151e2a2477f86a70d561ac435c86b7047e1f5420d85b90b563e647c388c312263c947898ef91dde022c2fd82c304460d1c29680a883b3375416182b51bba16dc34e869f0d4a0af40d7813b0b4a382471289d111fe3b0476b8a890d4e07641a5864b0fed076651287c50f923f3c4cd8b0715e6205411281d9020a1bdc50486e2944b3cbc16185731eda2db41a5847707220f0c42f822312be38547778e1f1dfa0bb43f38a8f095914b60a6826a857b0d2c5124039831600e2026cb6502a615cc3e2810d057a2484296804c93b728044ed4b0b89662bcc7cc8fcf16152c0e5b587be87570eac1cf854507212a665a18a9913351f563ea8ff910460ba257fcb6b16ce1efa57bc5a116e11eb678987ac8e4f1c9c4d1479d9e261e721a3c34709711e767928913093e27643ce4af387a2266a578c10504c12b1e5b98a9d121e136a55cc5f711d2177a539cb6d124629ca4afc52f0bf6257a55bc62315952a4e2fb87d094871aa478886b11e4a2846489879d9efe2dcc7b684b30f3927d64f28901041527a647485e489f723a427d49a5894216924d0c5a9093a17724cecb371606193a4c8c8c31ee63e1c7c185e99f323e542d585e886730ce419b42f5837e2e4c17a493d84ee2a2a495c94d1515249e76a8a8e92332a743e389e516f124461a587f691f715bc1a048ef91de0432393c7271c1122be23b839285cb0b94213488f96e211bc33b485386760e4a412c209102f21743fd481386622bfa3ffc33b072105566948d2702aa1ed22f4c3ed0a2a08fc2f482fb08360ba2244c041091215dc05645ef820a19722b8c7bb0fed11ee2b885ef08f60b3c12147fd899223a43dd870e8db30d8c36c87ba8de3031c37847f18ce630823eccb751686246a3abcb43115d1c9e2e28dea897f12fc2d647198eee1bdc58d8b72800b00144c346f78eee070408284da8de30c5c36cc8e915ed1b265788b628d0f24644ce45a383122bda0cdc49713e9042616c81088217028416c810a81eb06840cd819f01e9168624b89e88a93247c086451b83f61522283c3331f0d13fe76489a11d9512fe5aa85dc887f3a7c5b68eb507962b5212ecec91d96269454941d19d3e12fa0dcc615070504ee6c38b6516ce366c3f0813a82872a3c364888e80f33af4140403396ca01e40dc8b6b0a36147c2d1825d0f7e2d9c2cb8b6d127616545df87c90f8a2dcc0a98b4303a22dc4314859b0b421ffc27f843f057a050c283851d044a0f4424586f10e6e000427986e313c200cc0dd45a38a1601e228dc07903722dac5ba859b18421efc5b3859716da24ec29988d50bee168a097cd29025e349a227c93b06b21fdc5b641d180f206e45b5844f1686147c5b28b7302a607442cd87bf16ce165c5b6893b0a3509765b981530ae2181427b41d196e6166c25d825d0ffe1efc0e84611893a38222f0c5d90b8e098228fcb430b3620743df893b03a1146e2d0851e889f2dac0dc807916ea17842828b650f8a2dd40af807903722dac2f0861f16ca18440a985f70d0e2dc4320867f0452) (ReplayFast.packedGroup 6 0x1d9c693459d8b2e2d9c3df4547928a24ba2a1c61f0cf902fe2a380be8a5b1a344a443859baa37742d2861084eb2d94161825b116909062f6838482b33c4c7924111892e02840884133897617dc46a41099baa164450e849c817f01345b2852d16ca00cc0268b6b017e2dc4320859b02be147c0208477021224643df822f15be2d9c5b1858100721bb412041099b0e00cc0268b6b017e2d945b88d0113de0cbc23b80410a3e385432085bf0b363e840af864b05d6030c0058dd50586378434c89190f7e2d9c6cd813b177e165c3f085810dd22db475982d502b23db449d85b51bba12042a185a5063218443528b15126a3b0476b8489021211dc5b68b6500821c243e28a0b10ba015c49d87bf16ce1f241618abf0e0a08e406480c1062e074c099868516c60c8418088a701da25c456781250256176c3d141099bd6188424e82230872169c13683471dde28745bf84631d5217f409786ab1d7a344413a82810d123cbc084454f819219da084c6b1021110e62fd88d484830304161884701de22041208346817f2dac019804d02be2d9429682c30f8a1efc5b38bbf0b2e16045b68593045e2dc4320843900662dac02687bf16ce165c5b68b650a5a164c0c08b710c8216045df87c50f92057c55f87050a9e08e422c80bf063d10e6310857704460f7c14a81cd03ce23ac38781450dda1c34104423988ee08bc5b282c30082086c0778847011a1b545b1888100721bb4505834710ba082411c83210dc90f7e157843913250d1e30985ed0cfd0abe4c983df068d0ab615782ad1091164e3e38ac5021915de1ac835706a21b44086822f0ae31bb439f446b88d619dc08383908a9f2c1c595841282133f3c77d8f1302120e0a296cb7309762bba141cb6f090a0a0a27ac98116dd13660be8183126d0c6634e8318891b273c18c42fb939e1a7a11fc23f05f50bc611f82f089132a24353447b95123bfa231ca891df90b5e16b8a8c8187030c54644559c4a274220dcdb9151502a623980a888272d0c4b043b38ae22dc2066c8bb01990e561ca8b70854b0a945b843ab92222dc21d3c5a116e10e6e3438b6c857724ec15d40fd81fa2dd20e2c1c516dd0d3e4d68abc863b278c5ba43058446288a179c19d11cd0bb60c0893285bf164c5b742bd857a2dc215ac4c90b450ac6320847a855715dc1d342a98fe22daa13bc7a516e102f60648a32813b02f404e4245860a271a0b7c8030fd10506082887a827305bc2f7887a82132df4537404d80662dac0268b71027204245418b7302822d0c411822313b1079675481d1934216b20a0cb6b009a04245418b730b3600cc09c8b6503a208bc16181530bee0502084c03316d601340e88b6b02121c7c5b68b6301921efc5b382d917360aa20f1c41d0d1a3c82084cb6b009a04245418b7316ca054c16187c50a3106be2fd898482ff01f4341410996d604245a1804d16e2208c019813902fe088c4ec417f96e22db4411859b16e617545bb4137808211dc42940059a52349c00287b48213361c17580c30d2a2a342cd803316d6013409c82f3129a2a2c6f186991a023ad45b68b711efe16fc5b28fa10f7e2d9c6cd813b0f8a1f240e887e1173616642c1822f0302056434e8109044a213442088371c2a37ac6ea8e2303ca127450985a713a20d3c70f85dd06320bb42d689351d5220a4760859d151e1a845448eff0d4e1aac0bf8f2f16ca0b0c5b685bf0c8206bc3208b6505861f845b685bf1b0e030468881e3058612746ea8eb516da16fc04587ed05563db456d86b11df61eb409b41e39dde3be47898f251226127c09b8a0f0ffa1bc41d18301053a0c743ee41af83c63bbc77c8f131e4a244c24f8137141e1ff41d185a3053a082405687dc82ff06bc13b41098b3600cc5b5804d0562361c17580c30d2a2a342cd803316d6013409c82f3129a2a2c6f186990f9207443df8d9b16ca2d9c3f081590d3a08bc09d8ddf16da160c2cc8b9b0f8a340475a8b711efe16fc7d086411c2a388c4e88319048a04246ea82c30b4a3cbc3088e1f05da24d476086a1105e2a2435381e50446078c7778efd0d560af40bf42b183a21efc5b28b67045e1f1409c8b6d16e207943fb427796e617545bb417f844612741618dd5030216fc5b18d110c1a0234158410982fe2b7c0528b63021109166c382eb01861a545468de30d321efc6cd818116ca2d9c3f081590d3a2dc470a8e2313a20c643208ddf1d6a2db42df8fa101822d8c6888f2f0c1a2b7c0468dd5058616943088e1f05da24d476086a1105e2a2435382b5011a17ec4e4824504ed0ad67778efd0d56127411182b1855616442ee85ad10522a3c77c8f131e4a244c24f813714ee1f42155c2231a52349c097876713262baa13bc2c30fda0984127c105158d091622c80c7160904e65ba8b430f7a04e42a741e586b21b645bb8b7283c711cc2fd808b0cee099424689928213126c08441d3818223cc3f841d18f8e1f244fa41af96ea088c55c4139909a043209bcb731eda12cc46186b91f0e2c2a056c31d060101365b5803316ca166c0568b75164e2d0c4ce84d90ad2216c5b9884d109615cc09b8b65015a00cc5ba8b2716d62d0c26c8b730ae61f640a9864f0aae13d409c8aff0ad22134112859b0b322dc41a5824f009a0b14133413796da248c158850914ba074c5bc87bf03c902b609b8b6b015a))) (q (q (ReplayFast.packedGroup 6 0x167e7b9859e8feb20e45848656805700ac3fa49f996de0c54370459f9efe12cc2cf49f586120fca4f1c04b03e1090e321824293b72dbc239807f07e527465b68ac314e5273e2b282189393088c4c9826680c301bc0308298804f07d401381ec8c0b2d9416181530c0a2f040db41ef978207ba4e0c43107ed21a623989f88e8b2a7c0208b64823f18dc08f874490ab0c5c434820884f72154304827a8f5b1eb449549a38de22daa156c33b055a022413149a19e261abc35886b90d6e08fc4f685ab133b3e647c388c31226266e2288f249323155c2fd86569317188c20f45e58aae2c242f24561953a1582248c2731246108208ecb63023a124408749818c922dc2190c303064125c61c28b1492db1ae43ce49619e46107244fc30f07251ff641c889e80eb0a743fe404f809e01d2157c29d053e0abc1ed83e3042124be044892f04c513962b28019003613921e6c3cd132516762ce821092870b0c4a1495d80520842032c065125d25365b7843100b60fda4a4c6fb05051e3e212878e926f07e40b281f49267091c16848d396d6230446986728f832d9c0c6858f10b517463e08b66804b2d8c05082d90ba2009245ec2c309721fec0a684ae910f0c3c50a447f8c46221a033c08508fe048c076405b80ce016c211406b80d6017421143f596de22f41fa492f96de01bc45e892e8f5b1a445b38d9b1b461eb23e9cddd10ea37e43e9492f80de01941fa491996ca157c0a986e3031a0bd2488c33113791c9e59a8b72899f2d94020821b0ee5024e0498208870b27bc3488da305aa377c2ac87270709133626784cd062d146e28d8b648e2f0cb438b459196e2030423b859091f73e64109c5ab0425193632686490ad123ce51d8f7e91cf2d940fe803b0ded1ede3b487b690531c8c10b460f8a62183a17ac2f516c9209e03e889a8c1f183c41442138d1e209c4f686f105e1083e3d9818f16c9081e6d68daf04262d943158b67041e081a2e8c1650ba100be3bb8087005d237e5b8831708e6103246ac37711711dae3b58b70916f108c20b86628c0b18145b2481196ca0b0c408485b83fa012c253485396ca0ddc37d89fc8f0b2db44918a070cc516465b884971409128604582c312d904266808b631a26202c084438593de1a446d182d505c612841c28dd50b22127452b475f90a62dca2adcb75160e18fa174c75f10b61e12164c55b0c860b24174489b82a6226a457c43f0d15229e23b8317126122061e8863e83cf0b0c0f3485b8786216a251cb73153e128a43bc4290d510ab61e183c905590f4e25c83d313251dae18b840c89472dcc3b58a670af50ace16d84a2855b0acc156485b86460efa3a9cd290ea6349a429cb1b16e62abc4c5483796ea20e4586863e8a4b14940da81768ff712e43fd82108c6b18a441b414b843e052a2f1c635181a178a41bc331137d20be04180ba9053082429d814a825312e40948992840f081c10843b980960ee240acb73153e136a407c12302520842401c3170ced0afe5bf8993057e09921e0c2110676012c1e04467862e11dc23342b786862b92159c2b7056608423fec165053105b6113816c8f5b1eb4364c81b05a908a65b1805305b21b2203bc22900ed1fee041895c8ecf2dc432480b109ae1d9a3f8c0e509711fae1118623070505de5308a6302ed128e30d84a28fcf18840b8828c8fab18844df47d18c4221da3decddd11be2c52126c56504991eb619782d50fd6106a0d2c8db03491e9631183828eff0a743bf46c996c6129436447a390da15aa3cecf0502de1b3c20e833713211e1603d804b0792044a3bfc151095d1d9e18b83648e0b26543dc46f18c962d0c5ba46e5946e0d0236ccb6301822d8c16c80a1092e009222ace0908a913ee27d8b728dab15d45bc41b98bda06e2368ca5d182a296211cc8ff04711a9e54e893b16f11a7e020847701e11a764da89b302191a565ba884316520ae2344c01b003200743ee46879dae1222342c57509b51a0e2da8e9e8cdf07e4475461396ca0b0c45a435d86ba2c02308c1850961183623b893080f32db475a83cb00f11816161880e8bfb125c0608a048bdf3a9c5a242e98c0a2b6211fc23f05d1177638086368bb7159402088ae8bab09cc491898e8b73125c2b845ad954e298432d45a7926a3b022cec03b0375164e16789c0813b027410443d78bf60f5a2bbc6b1142115c631188b68a6f082c3b484da817f14dc05f45478c4608ac5b04533810e084228fc90711450c6e1aa8a7085e30bc418d40f5959203d204fc623013d144630f81a28a1f34a44c38d2687bf1444285867c868f2fdc2ef430186a20d5c2b8426d84b20b8a11ccec1026b3b5c23140bf809a142c05f804d026a2dac5a18504826b2dac2cd813504722db449d804d0a66147c05f8504847301342cb8b6b16ce1efa0f3c04108ee03ba09ac04d00662dac09a859d16da164c2a38b0702f22c9c209413596e22dac5b28033009a02fc2d3813500662dac2d38b6d0b2605e45b8804d017e2afc3828238826b188409a877b034504d611182ab0c4201045b68593045e11dc42387c50f7e2d9c2c08595177e15dc136839107be04d414a8b7f03ce0d1c3fd86ec847308bc5b287c50f7e2d9c2c08595177e08e43bd8a0b062e2174180850f034508e65b282ab0471169e5b5804d0b2e2d9c3df45a38bf6022c13245a19a52) (ReplayFast.packedGroup 6 0x181c1628471048516b65b98b070b592e261aa86490aa912de26b84b6970f0b0c293452181161482398cb730ed21cc25c2c4771261043e5b18497021d07be0f781ec97073ad45b683cb0d4923ee46188fa8b3f17dc36a41159efe1ae42cf4047808e04525bec14d15792dee2428a56879f0f3c1e6428596da124c1424833846e264a24dcb6d093620ca4ccc11713312da6020856508ee0d540714887803a221a5b0cb671b3218ac5a244f18fa61202275c4eb09e22b4a456c70b04fd0fd61bb83f5042100fe5b98f191e361f7c55988ad000600fa149c09900be0a4a47bc8f716cd292e5258b6496bf25e41fd4b5783ae085a0cacb7509a206520b6c4d302d91a8e239876a8d431a843518a391d81279e4f38b5696b317ac2f88b7e96232c441044b57882e109a252c4a501420ca44c542e393de0b8a596cb2d16e12c86320864516fd2bce5b282ab15e5299647f86a51d8210a4590490b96e6242c53288e4884f2dc4369845a816f02dc0728426968b368c16a4b3796e2217459ac4770ed523964728b7286b719241ad4b2d8f7621a2332c07f0cc92cae2ba8a0496172db4010802316150e761ce838a92eb2dac3df42b38c8a0aca349c69316e517f62fe8b7081e311dc4ba402f81e2086c0174b1f96ea1924385835a962b2dac46d82a8962737dc70647d1953a1f42037c3791d3d017e02f806f08452c3e27683d69617124c51244a38946085a01fcb650fbe10f43cf86e3007e23ac330810516b90ed602a83590662124c2cb897b07692c1642186568a1b155c52f83f28a17142c2864b038e4a1b42292c52516c519f65ba861f0cf92c065b98725042e242c4ef471186521c4257fc62d0c46195a47bc16503f22afa14bc297053d1f9e1ad8b7483871ad40e147d18e8a15d447b402782e2009c3e887e700be029a525c03f03fa1982458ca6d1162196c2ba86e690672db4195883292132d0c5ba48f794962b0239ec60712110ee60b5873c84d3155c09c40bb96da0cec2cb83b90649022613282690aae093a032cb6f11ee022403280ba958b0f0c5624ac18aea1d141c44a5796de022c2fd89f48ac327942b049958b3607b2472c65b1822197a2d4c5a9093a295a146c28d052a017c37146398c722d8a32acb2d11ca2b0432a437d932a2dd214ec29d06f92bce4b188ea95e3124c5a94a2596da0d2c51245c18c5a1702577cb6502a614624adc20b123e19ec4ad834095d73dfc4d04ae5890a010436f49e396ce07f44f14307861a0d72056c30701592b7e249846495b70c1c4e348a58bee229256cc2c7062a196a089c59b1586044a4e0cb6f010a270256bc9490cc127ce0b589f28cf31c9433c4ad1813222ea566cb6b0f6504ee4f7813a95932d942b281f9037523ee7c386bd11f52b16187838e8b3f3e1c2cf44f389e629a44ef487d90fa2dba495cb63140e06923d6c8e904120c2c58046db8db62d9206ac0d5019e0fca3d5c7ad0f5624aa55fcb6703ea2e6c0fb4abd844612ba147c05d00d20a3a55cc225107209fa210cb71092e223a0b3c327085a1082053c0a702ce0842309cb65031a184a202cb6f08e610122adcb751366156a4cacb090f4d070e4ca8374829f07e40a781c2956f155c2e38656933b1f142cd8c1f10b5179632485e4864b0c94108499b8f6609345b245779eda3c4c357899b0aed1b1e77c8f130d5e1ac435c899d0d8d211e060884695632da41464aaf82fa05e4086450d8a1a07b2553c4511e410d3e4a2834e868f2dd41a3855295331b9c5b34a0d84462ada4e8c62913c1002656680088a47191c2914009941a0022139c2731246285a291c4950a451fb616187ec909f213c3d987bf16ce2d943e2855f12322dbc5b8860908e61dd248dc6230ad5213e4278b6e92332d940a781f905e9213e3d987bf16ce2dc423987e3003a2462405cb7510de246a375c6eb0dea18ea361c84f0d862d9229bc19f033a202c2878b6287d728dc51783ac85af0b5c6d680c305d6361c6c28bc51b5d0ba61748b6c87d30fac1f4430182e20c0229ac53716e50e1629a838492e314d44b848a7914e2dc23d2c7a516e914462888b7488d711ac5b841d38192074a3e1cb1b0f8524de0bc89d090d321a45b8485b90b62d9a3f5c93716cd18d62cb86348dab1fac5ba41b983722dd20d2c1a516c509361a6824c8b27159436a4487890e164a203c40716e916b62d68b728bb70d542ed45438a862dd2547c7bf16d510e621c8b74920326b44804a8d935e2b5a545c4d3045621ea3d3cb750cae30fc31f444988922dd20a5c4c50295178e2f18b6286c70d8c3d34a89936621c20bfc22102fd04ce0998b7494e726c456f43f581120fd2492c92516e929c6011801f040d29be5b286db80821b6a52cc24711b60a32384cb6504961c241044a3196de0c3c21687a889b32dcc40e8b070f921c9c5178a3109b2104a52ac5571612297c44e46198c4e18644b141bf86ee285a015c4fd005606fa014c3bf00520ed2373c6e716c927d64fa8b6e946718b457d4a1394262dba059c0b31445289619d8a22910322045ba40a783ea009c0534a2396da0ea45cd83be87d30b1c1f48af109b5285618189c6942717ec1118b6f01160fcc1fb888301ca1fea3c8c4c10f21167e5b98f6d0b3d284616383f294170a740fc81869353054c304898313512816163895693fb2dc4323849908c9)) (q (ReplayFast.packedGroup 6 0x1ef2465c8cb042520666f9868d893a1a6a19bc6b1122623ea02cc68d00b23c9c19b82ff11f516562df8f051e19145e045881887b7009431f404786ee046402340ff804600743538b790aea1d1418784850a360e1c1ec83db01fe02e428b859516b22352538c1fd009601b246ec2c302a6157c0c688dc8dc31b845b743859d3e37ac5b28d870fc20744538838517573aa42d84ba796e20d5423b8ba68bab17545b68b7113020f5c1828b6f16e62e644a28aa89753105c33445d589ae17545b88001062d2a9e5cc8aa880b301645534ba796e219243b54ba596e20c5c4104ba38e822cfa5d0cb65031a159438d4b898aca2e22488c61f1221097612e83cb16d92e7e1aa8ae497371a1c51c8488972f2dc43bd895a971f171c22d488f84220cec4474b61865e2d846c3488f88ee223a27cc4f916e118ae6cc862a88c704d42318a3994723af25aac60516e50eee1e183ba871b0f0c188838c967f14c410444b588e612d224dcb6d002e00543dd849a931b14244ac441b968618c2197c32f05aa106c4c682e2962f2dac3df4ac18596025c2ba871883df07bc5b34a8f8a62217252ecb650ae606ea0f6cb6703da129c16d84450dc52876298885c930b0a1c14581f68f4b155c58485528cf714c442e44ef858e2b0c4ac87bf021a1f145b3891f0dc619ec17a8b9909de138c3d249258c5a188452e48998f7e1ecc3748b668c3b185c30e8848911f00f439c4803943a081c5aa46e188e61b82304c3bd124915c616a881b04b113f6249801d064606fa27cc4930696223a21ac80316e11056304898487ab07f40fc8af087a71b8c21a843b12c50f367598b6d040e19b40e88ad480c31c2c03041678c3e059a102c20507aa12e2102c3cd07a5029e361887480c30b6444c861f16ce05c405085710532152c03080a6840713f45eb84f883d737ac24e8df308a907a659f820303d607a410284150ff9096612c82d508362634136462b9626368c20d8b611b0e09b20a1c5cf16b6361c31581431b0913c634b84f08d231a44361869910ea2e6a021cb130085118e76c846288f73b6423d44899db2122249aced708f51a8649a86a093df24d476148ff91fe1a8216bc2d71bc1275616b8de280170b5c00540c381863782361c0c31bc51a46061800a8b4b1b0c2d245cf8d86377a197c9ef065d16a64f7869084b3096419743f587ea2dba044c5cf0111009e0138b66870b0e142d44325864a2db2053c0a716cd22b600a8b968f5b135c5c746a3915a2dd225bc6a316e10dfe1bf87ac81cf188c0734367832212da078c36701e10d6e1ad8b748567166415947f5953a2b0232cc7f516e91436583850c891b2c5c32c40cb891a2dd204dc0cb013524de3d98b6a891f123c5b14901802227521dcc21f077119565a0865491b324fc480417b82f624da28fc9ad0a3d0e9e23b83a68f572a3c09d8b6b0f6512365a18a4c8277366c16b893d11b23854246848102761eaa085c49702152e765b6834b050913c634c84f09737120424644f189e21232589c2590d211eae6f18ddf0b6d0bee70a82fb162623644f787aa9627030c4f78690894b37ac24e8b12813b129404e43bb86220eea46cc00b1bc61a620a7c573029d20c646c883081cf18b415c402b81ce00aa5cac35717292e665b589b5136604325cbc6ed0e1929c6140865310d629c40e8481d958620723aacd290eaa349a5cac47306a2010419e456f8ade28f25c8c94511452e3e4c084d5166d2e1652b820895cf022c2fd889c95c7297c52a89c504112276113889c92b7175c206436596e20d541b24827802a00342e58826804b032430680248eaf022c44e461b8c36258a306c60d16e11a764c087f8804b1f1c3ab802516c61a7438f80c916862db43d98b650f8a14241fd8575021a2dc44ad8b4316da1ecc5b287c50a120fec2ba810d15062a245b98b6f0bea246423989c106260b0c3ee495b88ee256c5b2804108ee15d400083570e11256e16184ce8eaf03244c088208d3b2d9c3df45d593022082012c025057a2db2055c0ab095d0c4e1898b6e804b1efc5b38b7112b62dbc012869d0baa2b0c0648ae28d3b2dcc58387570d3917a67b986cb0d7a3e242f44ae388ee2b8c1ac839495c72d0c4ac86e892b717545a18ac301921ca44ac84a116c91ca61ac8420862710b418945d59302032441044f789ee00aa02cc68d00b105ce23983a6804b1efc5b382bd16da2b0c311802516e217541118172804b1ca40648b271652088c3168b71004a2d9c3df44f781ce13da394c71f021a2e145b68ac30e3e1c845738183123e25145718a8912b61ca45bc884f16e52b8e0648ae313022082571cb7108ee2e145b6894515ce247c56182ed00022b8c1fd87bf12b215d45b38b65063e01041ab8708970b2dc40648b84804b2d8c24b8024834f2d8c4b381a6971b0b1c487831a8f372dc4249879a91ab23545b74b1f9e0a1fa2299cb65061e15942994aa79de22dbc3468aa682871f845b3407980f2050c1404927802e003c0098b7509da2c7a329c281124e28e4329479d96721e725c5c8e514f51e7621f879c96f72dec5b749f996de12144fc49f596de2dec2e549c5938a27d2530c07d03cd27565b9801506162bd2335c3670da60c5c03f86808b9b2cc44ea423d94c208f2238ca4714a219aa223cf6d1ee61b1437885cc888b111c22289628487) (ReplayFast.packedGroup 6 0x2b0c35a87e109663cbc41c8b99151a00945a18009116624dc78286ff163a361c17183ab10323acc75385a717363af40d68013056a3db403f865308f63c4435786b102921eb47d0896d15aa3b2c27f897303a505260338b43173201c441c8b1b146607cc2f3814906b22a9c128810c835b2dc40338025173220e40f986b508ee2c6c02a8a1d17761c3c00a8001029223a405887f514362aac08686eb042d05260748067151a2dc41d58eb31d3e1f840f9823d1a2216a43608d9b1b4615c40388e15126e361c17188191d4e3af43d580a7090223fc2d38b9b16862e644598b1d1e0a20e458d8a330012009409c8f7f1bd62b0c35a8041096611dc79785e709d63db403f80ff0ca625cc23d8ecb1e222b5435786b112da3e842b2818d171206ec0e681f9039104e660286b500aa0a645b88ac3008211dc58d8839173200945a180090f6622cc37f8a3b163a2edc1d587f3035a062443d8139029215d454d82c705760e1c3c68470835b2dc41d5804108ee28745dd870f09d603fc45682c7171501c60f98067047a2dc44068071101a0a62038c6230fce082c0078017031201c43d987c71586010423b82a9180a2b0c46d82a5105a1ad438f8701162a18f416588c70dce07042c9820112e625dc0d68b030da2298c3a342a98a12164c384420b980a2b0c46d82a50d6a1aec3e38b7108ee28745dd845d0002135405880c901d6082c3fa88c1118e1c045bc863d12ee2c0c368874908310a965a0894a85332dc45db854284a324b405282510ef908f65b8847715ed07ce5b8847715ee2d8a0e9c87316f106b655d8a95047901fe70a8d0103a234a429b87530eaa1cb443982a910c22342033cb6f00ce121403f86b515ee2d8a03fcb6f12a22db2033c06716ca1eca033c04116de12145b8895116da2b0c033835906a20d5c3d985930e11019e02a80e916de0d1c3118b710f4a01fc7d0810b12a22db436080671efe34042d487e11b36368c16a86c31586121457b8d111d6611447828e151e5e01042598ef10f563a7c36f8f6d159a361c1718b5b0b6e120447f84290d521ac435c80ff12e6233c7658f111e4a244c4618f871f3216ac1f682f1169a14547ca8f831ee6107458f82811d7a3a9c4b88819146203d40aa40ff8b26063c1c4838b01c60b1c14c407f96e20104242818d0aca0c6c1aa8b9f139e121c163876708ca041c4028b890bce125428d857d08f1019e5b7895116da2b0c3118b71008212140e781d30fe605c403f8ab90be217ac0128b43159a07cc1ac8a8f0b26063c07f8a8b00ce0b2c0d6889483e712145b881d30fe617ac2f881710c461194152836f0916125406281751386142c0f985810e290d1e1a38b43164e1ff44db89b902190d1e5b78764852f04fc17a425582aa0be440c41958b260e7203fcb6f16e212141a383df032a19f42f885eb09a6140c280877b166e0d645ca867504aa01fc2c982c1091612542018b7f13860fe41b585ba8393072414b85d285330bcc1cd821704661b8c0dd4091862e0242034c041090a0c545728be11479019e33081ff0dc60214033809901da1c54034829883d32dbc242816d0116295c18b81e683a72dc426884d31775073e2c484cb171107164bd897f152103a60748a8316da2dc41a587f681d720b40e940e980aa03a43fc8b6d0d6a042c5b840e991be01545b887f916da042c35d8c0510ce2dc40858b6d177e03a45b880eb09aa135c33584b681d713740858b6d16360d6c3c58b99004a2994391879281d303a426089d915861e2c49d8b99004a03ac3918a6481d71c943e1872e81d32dc458d875f038a135426b84ed062e1a0456385510a7a041422e80eb01d21b9a0e2c90f16360d6c3c58b99004a17542d681e906e61bcc39181c50b0e082c4fd81cf0bf21da4395486796ca0c143af472b9182219a1b9c2f316da0dcc3958ac314fa29d25e0c2e316b5237e46f8b7091fb2b0c47e48df96de237c1eb8b6e91bf135426b866b11bd26ee4168b430f8e1be21a7c34f13752e260c68b88977f0da43874bbb951e1daa5dcc1ff0e292ede2698a8f0a012ed649d83b516d9142e28584691386179a085c10b16c5202e5ba8b430f8e2abc40542a78f8e202a003c2a7000d2ece3298ef89723368c2b84a6595061754086437d96860df23f7c0550fde080425348199bd620623c8c0a70d2212045324735884a1cd22e2c1eb0b8a11520f7c16b03dd07ae5ad81ea86ff0d843248790851b03141bf41f7841205d40b5828d03ed2846140847a93d323942ab8a108beb2dd42fa89e8919f25cc4674b398b4e2352231cea708c52636561898c93771aec15b49ad935a2e4240ccb5b103122465ad89a48df32c24448467b869e0ada19bceb51d522ce45cd8ebd08f63c4435789bb066d13be15a867b063e131e1858311056a0c5c38786f90e1608bc048850909dd0b9e5b7862f15e217041734307898e0c1a5d8c7bb0fed106e20d8b74901b2d0c5cc880c88c727bc2314baf9c2a1a325d6cb7510de20da465c6b911952d664da88368d8f2dbc77886c6919f25ec7658eb3047120460638044863b088c18e444d96de0c542fa83f2812b2d8c04a81170899103e2cd8959006501ee316840f00f5167e2cf8b7488df159423788ce83272d94104819310211b363668d87065d23ee5cc8afa897f37ac24e84be91ab0f2c09a47bd893a))))) (q (q (q (ReplayFast.packedGroup 6 0x9436c86ff05520ac63bc8aa1076e2e04501837485530ad42778a1d08ee010439c80e312b906ce23981b300e60cf20dfc417037d0a960fa809701790a8e788896c8523053416188ea848b0f644b1423d94d61bda0f6c7c711dd01e67548ebd00f1019e03387b281c32e4c16782c109262dbc42d85990b0603ec42c8a1701c20e5c53841e589fa08420afcb6f011610120aec0a51621053e04c8425162208b43be406796ca0b0c033413786962dbc23b8b650ae61f8c48c8315026d042e15a8a1c819b124c5b28041029e1f7401783291379019e5b88b65008211dc02a88391686063c3df80cd16de042c5b98b0901962bfc0ae805516e22d940c780cd02162dcc06584b31eda2dbc2288ef100ce3dfc2d48d87065e1b0c3f087bf1b360b8c5ad85b70f562d0c7828a831d3e057c5b78b6508ee175c52b83b91745057e0ea8deb03d63cbc6f988ff08521aa435886b904623c947888baf08c505765b6849306960f5425388eb0cc2166c0af8583020a15d40ae859309b60b1c4a7838f10be0e5c17382d308a5074e5b78b6500822b5a085cb6f16ca010423b8a450d12053c28c82a3172a1dd438784e1048a0cf2066c0670f921efc5b2818f0f8e2dc4020805510722d0c4068b0d175a21bc57f8025019a2dcc06585d903a61f1c5a187c9175a2dc40668b7301961904322810b16ca20e40128b0d15fe21bc0c7804108ee1ad454180d9028e2b0c5b28359143a164c53741d396da124c0e4834b165e1e3c026cb6510722d0c10886e302ca129c44a8ac1058e01320a3cb650cc207fc28d8773099e026421b8457084503665618b0d107215d42c98aab143620a428440cd96e21f1c5a187c9175a2d940c780410ae62914344814f0eee0ac428d8a1d03fe03642b98b710f8e2d0c3e48bad1072042c01286ff161a23ec58e8b2315fe21bc0c7804108ee015456184ef098e21c449d87790b160e4c08683fb132e0a0c3778969014a275c26f8433019903665b68493056602fe48d843707a5019e5b2818f16e201545a180bf00ce2dcc06c8a3b03d2196206cc05516e22d940c780bf00ce2dcc0658b0916de010423b88b1058e13d40a38b65008222c41638b7308ee116422b87f50cba041447581fd03f203643714147817e2dbc41e8b6481b30c9c0df406796de2d9402084bd148a146406c831709c2019a05fcb71021607b402a81470d6a18a40b887c916ca063c3e3804110722d0c5868bad10de23ec5298a3b017e18a45b2857303a612ec0f283270622147420789be817f2dcc45880cb058e243448385d9017e04343f782831252029410b82910eda228433341ed8c5205c43df8b65031e11dc02a883916862ca44068b6f054a2dcc06581d5156e19044e081ed0a2616044a4823c854b2dbc2bc80d885472d943898776850721bc496425188ee0c2419e4115822a067c0aa423d88d2261416989ca83db2dbc25381ed050508c67d08fcd04263cbc464414796da165c5ce406796ca0104527833f00cd03665b2857312322dbc18a84bd08e60fcc189877513b6074c36e80d9028e20920f2cb6506b22ed418f831103a712f4017cb6508ee01042b98a4f062e00ba0e4cb6503fa216c52580330aea0b1c38c410b80aa2dc408541a19c020a8c6ff419f804600843594185830a066412e4115833e068412e40e98032006c35940cb80fe1ecc5b2818e80ff01fc5b2893680ff0eac00b8b7500fe12cc0658f2f1a0216a402a8b7102162db43608d9b1b46072435a8eb30fc22c247e68695168607cc6f580a71e0a03a45b78ef108e605cc2288d1103a6385449b813b0902361c17188190d42169c10584290d563c447928913093e213c7b688c3022a107458f82310b6a1e4c140853703ca3af20e9c01716ea3f345b8805502161f845b686c11b3616a46d181c9019601fc584869503e603a45b78ef1014e37ac7978fa10f662a0c6c38e9f05c61eac5ad81eb1be623fc214887d03a62ebc231423186aa0522074c9b3136a043203fcb7104022dc400b8b7500aa042c5b680cb161220e415c823116de05cc688845108e63bc458e81f31e0a16a43608d9b1b46072434a80a71bd600247978c050d6a3acc3f08fcd1f421ecc5418d871d3e0b8c3d5804103d6385447f881908523a9c23186a91d7a3c447928913093e01fc0208b6f16da15cc18a87e301d20aec238407f9eda230c223841d163e194c03f80c9096908c64d989b50219032e00b80ca841704d43418462840315941aa8821099a20020f9cb7510720df20eacb75165219620e9cf6d1e0a114452141cd888a0a0a0e4c6c9065d005e00b8222810b2dbc4b189c30dc6021422583f6835b0754445414980822db456180ff150904e616384a881d3010448c83150add01c616880ec80cf2e54387836f0411005e0338b71002e2db41a587f680cf2d943d940178f6603a474f85a900ce07cc11e8d110d82366c6d1857100e2029c5b88e1509020eac75989eb029227647b687e71f9e04e47bf87ab11fe2b0c35d80410fc212cc23b8f2f1b0e0b8c40c8ea717363af40d68231001e005c493867b1f423c141668ecb12e6164c38441ad9eda2dc47bf8ac3096611dc7978a1d177613540588fa10fea2de44b98ecb059a3c141a787c6829303a403381f300e204e47bf87ab1d3e16a411e8d110d82366c6d18571014e385424088ff1bd6) (q (ReplayFast.packedGroup 6 0xb443e387c902ba2eb44378871006604320aecb65008215cc1c680cc81b320e45868aff005e0364052815c81732dcc05c8a890f8e2abc4058033021905763e387c910de0a0c2a481ec81b311dc2498541083e0ec41d787bf03de10d205cc04108ee0d8c24985730e720c7c1dd839f07320c2c4de83c113c2062448c4033856a08bc0ae8282805f00141a58b708037032441540058f662d940c78b6516da00bc5b98a8300821eac74f8b43161220e457f84b31eda361c1758d01065e1b0c3f08ac31d66019c7d08f0502be114424280b906b2251479780ff0aea2aac08687bf1b360b8c5ad85b7037e2d8c68880050e3e007c1198851013210c443585590922108c35285c5082e27ac334868707ce1aa41c786b115b21c943a681a911b606c46f58e150ffa0e140e888f3126a0762002cb6d02be02e46c382eb065e1b0c5b287e1005e2dcc5418b4300ce03fc3df8d9b05c62d6c2db857516123cbc22880410f563a7c7b68eb31f423c140028d8705d6340419786c316ca1f845b6802f16e62a0c5a1806702be02e407f87bf1b360b8c5ad85b70f8e25144a38575021a2c245558f2f06b2121441c84510f563a7c2598f6d1d663e84782880d11f62eb44378a1b1bd607ac01281df0f2a23fc4f58e1516c6344405286f501b2143c1c281d10cda000c49a8ad50d0e3c4435486b112da3dfc47981670cba2b64371803304210016778816f1de2361c175832f0d862d943f08d9b05c62d6c2db8b7316122aac7978b7106b2121422887ab09663db478281df1c2a2d8c688848111fe10a435486b1000a006c0118741058612e4045814d0bf627d413540059b0e0bac680832f0d862d943f082e316b616dc24089eb1de23c143598005026a25c47888ea71e4a3af4489828111861fa435e841d1ee63e247cc85ab07da08fc5a685151f2a3e0c0f48f7e82df1a546f581eb1be623fc4f584290d521ac40b781f9045a0b0c5b2422d829a07020cdc19b16e1076656a82a2837f2dc4060872882df3f347788b6d16e62a0c2288e9f1eda3acc7d08f050d6604d47888f251226230c362841d0fd20a0475e8baf1d4d03fe1ac8b4310722dcc5848b6500822bfc5b68ac30576086416382f301fe007c04c843107ce076207fcb6500820aec163848506b2038c37188930e9e29ea05ccb43107200bc5b98b0902be2bfc5b68ac300ce03fc5b2802f16e6057c5b880b916ca2db4561802f16e6164c5a18aaf0f8e20e4584815f00822bfc033880b10de0094553810d0f2a06ec05286fb02dd02e67788d8705d60cbc36187e116861efc6cd82e316b616dc5b68ac31506164c1fd845100821eac74f8b091eda3acc0338f0501721a546f581eb1e5e37cc47f89eb08521aa435881bf03f206ea0dfcfcd1de22db45b98a8308a23a7c7b68eb31f423c1435981351e223c9448988c30d8a10743f482811d7a2ebc75340ff813210c40b740b990722dcc5848b4315fe08b45b28b6d1586164c2428041004a02e40b281f905ea025c047813f0e3a12ac50e829501fe08643fa85d9134e0c2423340b996ca164c242804104ba07f4371830f070e0f7405c81bf06e909765b28593008206ea116cb6516da2b0c2c980410db207e40dd416f892222da0afcb6d005e2dcc54187ab1d3e12cc5848f6d1b0e0bac680832f0d862d943f08eb300ce2d0c7d08f0516de3bbc4068deb10ea057c1ac89450a8a3cbc0ee85751556043450d87bf136a366c1718e1503d6206447f89eb041610a478886ad0d62077c5b18d111252143c0e883850d9e08b412e8ad512261f7c0b7868b11860cd420e85e8845b2db40178b7315062d0c5b2806702be07743df8d9b161215d45558b6f14360d642a28945021a2d640ef8b630a1e2dc470a8d01101a34441c289b512523db47978f051dde1eac74f87e11b0e0bac19786c310ea0b8c0f588ff08523acc4f5881904163c4435686b1004a20e4377863b014a37ac47d84b31f4208b401181f9079a25b447988e50cba0b1c019422d805e3db47828b6d16e62a0c3d58e9f168620345b287e11b0e0bac680832f0d8621d43df8d9b05c607ac47f84291d6627ac70a881904163c4435686b11d4e3af401287c7161215d450d8aab1bd620e457f84b31f4222ac43586d91e4a0a0428780d912263be400188c31e1a084435e8f210a96107424b8f731a223e240e88f9915aa16ac34583ed066a08fc3658b508067041401988eb12661faa0efcb7101820e520eecb6d0a8a0d645a1883916e62c245b2804115fe0aec1c582c705e606ec0fc85d307ce02643e38b6d128e2dbc561850910de1bbc338844303b312445d4842282bf2d0c41c802f16e62c245b788fb163a2c8c5b28b6d00822bfc561806707f61f1c557880b0f06164c54d886f004a2a9c08686ef037607e45b886d90dfe2e04501837503be0774273402f96ca063c0178b7116ca15cc48c815f00761812017cb65031e2dc45a18b6d055202640ec893b128e1f1c0178bac83b30aa404c8b6d16862d942b9891916e220e458688fb163a2c8c57f806707f6202c01286d90dfe0ac4017cb65056a00940108b43101a15cc41c8a1d08ee010418f830b005e0c5c16587870e3a076411685d9166d0aa65b68b650ae624645b882a906b224ec18f831100821b8c52e42a9968620e458688fb163a2c8c57f8b6d0ae6019c1fd87c71016) (ReplayFast.packedGroup 6 0x192c5b883a701962cec5a08b15118203841658b65008200145ba86230446154c12d886116ba1b9a019c0330eca3bba073c76516dd00ce175832f014e12047b68eb316da3c14019881905fa34a469388510a6e1d44095866d0f3e1e42070cab50a4900ce7598ea71d7a3c1447f89eb003610a47888032814b00145ba80470c96088c14c40339eda3c1435686b100660b3203ac00516ea011c5b8864b074e2d8a023c04716ca00145b8818f00c32dbc5b2804108ee2dd431182230bf61d0451882c314ae03f405289c10dc606cc0e0404796e211dc0028b7516ca188c0af87bf1b360184777818f00ea344416c80a1092e16e4060854b07de011c07981010c5d01d65b68b650dd22dcc5b8815f0f7e366c0308eef031e11446c38d0105c600145ba8f2f15063a7c7598e150fc2033424089eb0f5623fc58d804108ee12cc561832f1eda188c7e78fa11e0a01d47bf840b094220f4155808b05861914064845708b2235c0a3806b0aea164c50d80e112e2206469485370a1e1d440d640e19d4e3af45cd86a90d621ae41098f991f0e230c4898f251e2211ec14080d51d9619b46f5896f12e61d2c442407596e21efc6cd80611dde2d94002814e80c32d945b8800516ea010423b862300c2344405c818b05b2028424b884700ea1f32030cd871a020b8c5b686e916e62a0c3d58e9f1c2a2d943f08b7102be033424088ff0852001479784b315860cbc7e78fa102ce2d940028fcf1c2a361c3f086e91a022db45b98a831d3e2dc40af80cd09022dd479782c30a620aac11187ab11fe10a402084771eda188c782817100c205b414c83010c8a03840b1877301ce15b435486b102de25c46948d27025e04542d0812d13260bbc21d824082df3acc5b68f0500363c445b98a831d3e3a9c75e8b650586010423b8ac31eda1f846c38fa11e0a1dcc2c989450f8e259c0738f251226230c223841d1e423c3477c828101aa3b2c3368deb12de25cc46d81b482cf3dfc0b38971103234a469385370eaa1d4c07a8751130e1c9422f876d14b615ea0b3cf6d1d663c14753801b1d7a3c4425686ad05021ac4019416396ca063a073cb651e323c6c54b80e7007d01860b88623092e263c01c80b90e2e144c50e8975031201820afcb6516da2b0c0028b750c462d8c36c81f901720d6450e859303120a5a0aec4d302c5053e5ba84390e8214c4376411596ca0b0c6948d27025621443da84b90dc6053451f818681cf11040a68af281c314c423b80990106086c42a8457065a262a019cf6d16e603a40c28a2d006503566808079050204540e840cd85d60cbc36185b712ea366c5e040599efe016205cc477033502965b282c303a500ce3cf88ca80373acc5b685a7041500160028b650f6500260e0823d027e0b1c1ae8208800b16a43df87b3127a1b0c3f08d9b1b0e0b8c5ad85b7031e00cc22880091d6a001441c8b431f423c141e584850f56010435280a51de210a43548b7109260d2c06c813716e63db4259801b1f9a07546f581eb1e5e24c46f986b1175e169c46a8f111e4a244c46186bd0d8a08c420e8f7f0fd2165c198817115fa0a941bc83be80372d0c0c787b3026e2dcc584883915fe124c1a5801b01b2010424287bf127224c45c785d70bb2253438888a702d61cec55f813f048e2bc419d82d114e208f416380d4814b01040c787c90f7e1ecc3e38033000a20e45a18b0d10de039c5d683db16e2124c1ea834b1272175c2ec8711114e05ac39d8abf027e091c57882d10391019e1638390806700cc0c7404d808215cc1858ad280672dc40028b4316de002441c8b0d101a039c3e387bf0f922eb401988f706c6124c306804d018a0a4c51283230652084402581f680670b6468888390f8e2d0c5b787c9175a009412382d11e5e3c1477787bf0f662dc409d80090fc220342d4893d0d8621d46cd8d8705c607ac5c184291d6a385440c85a7000a235478886ad056621bc24982291bd62c34073834b075611dc02080330392175c3208b731eda12cc35880670b2e244431a8a3f0649019e7bf86b900ce1364563890f127e254c3db89cc80cf2dcc2598f6d1b0e34045868fa1028e1e742ba81d114362aac287404d89261c2c1158329029e2892019c0cd005f0c8c585400981c21ecc5a18839000a00cc5b8802f01b211cc03387bf031e013416c8247006602e45b88473005e0014249800900ce20e45a1818f014a2dc41a58004814b006c38e82d1014a231c41c8b4305a22c245418069008223ac04b81050aea19745af8524814b2dcc2b987e312321a240f2404d91ee013457f85c1161227045b980a503c903865668b64814b0384344404d91ee2dc42498b4315e2012c42d803b009a16642c1839f075e02940508a71142e04ac09380fb0bc60b3c5358b5e81b311cc1ea81fd03f217044e081e481730014114404d903e0f541d781f080672dbc017c7b316ca00141148b7106c600bc5a1849310722c3457f80b9000a08a45b88b4300660094405403381b200cc0028b71005e124c23b854f168600141148acd16ca01045b88363177a091c0338839162e063c16887c70f922eb443781c9009a02943ac828312fa07b2026c00516862c5c5668b71092620e45868aff101a150420f854b0e160ec41988735009900ce5b98b43000a08a45668b6516e20d8c0178247092620e45868aff031e))) (q (q (ReplayFast.packedGroup 6 0x46c217885709d2023c17a405f80c22d0c5b2800500a22e3401980611612007441c88fb1476239453f4033800a01845a18033109d01463d9806116862dcc0198005109d00ce0028b65003a01845b881cf0fb22d644d9810c803b24dc0308b4316e200740288b65000a2da45b28041031a09d45d08070803b00145b88355006601445b7848500be3cbc0288b6f08a23c1477887ab00662db42da8eb30d4a10a4354800516e2034c7b686b11c2a01d402d8d8705d61b0c06f806710ea12044c08deb1f9a12142fe8d1109662d943f08f7f162e2a746cd801d04da206400d8f111e4a244c556841d0fd201e468081d080bf1194427841716da01445b7806101be2c245b28041000a15940c6844f153a1c145558b01046606ec371830f0bb6032c4cb83748067037c0308b0910722bfc0288b6f16ca01040028565031a02945b880d9012e1c74319803280a301845a180a7000a2dc423b835500be00144c0805080bf11940028b650aca2db45b88355031a027403080df16122e341798041013e11dc1c5807500fe052402f87b901fe0772053c0a701921832053c005069a037c0308b0910722bfc04f8b65031a1594020851b16e21a7423b831b09262d64526838b09ca1fdc4fe89b3078e190c3ae80a705961c7447b87a2814f2d940c680870a361e043b9886d15a1027e04e806101be2c2400280751072243c5b8809f01921c7c390802510421bc4326855b175a183429a873112ca255451786e4813f01845a1800500c201d45b2809d01be243c2d68b09031a20e437f88fb163a2c8c2c5848d1702027c002869d00a1027e5b683b71406029c028409d800a01845b88b650082039c0308b4300c22dc405b8b6d013a027a073c0f11686014415a8ba681bf1ba45b940d396ca2dbc18a85db08ee06342b280410a36191c32180d3117217fc52e82450e25034e42983e301f502de0028b65031a018409b837f16862d6441b89b30219029e4878005130201fc1f5837514fa2392052c0c90f35027e5ac8a89021902760028b71060901d6002859116c501c656483f480cf1bc44c081d480c301845ba800516e2208406380c509da1dc2030cb75000a19245b8405f96ca01041f381f90375016e366893c80a31f24153403389261f0447b8b5280130824276813f027900163d98b65031e00240028b7100c100766948d270a6e1d44095827c801300145ba8b710066124c052862316ca0d2c004809900b601ac2a083630fee18340208477114e1c2c32580c902d6017c52c882d00e100260028b75006602745b2805316e612cc6808009013a00145ba8b7100661834052834b162e2d940298b7300ea340458d84b31eda11dc02083cb1d3e38546c38fcf1f4206240538d291a4e14dc06986d70ea215d43928a1b013e15ea004c18f16ca00cc0028b7516e20acc249834b0206183418b8329142e0f4c00080531eda3cbc70a8d8705d60af468882590d861f8406480a50fee192c58b8d9b04da2d6c2db848100ea206474f87ab11fe3a9c4f78b9b00ce1ac46f58b7300823f3c7d080b7003a08d447b82470f9220d433982d115820024486850f070900765b8860d062e014c7b6847700820d2c74f8051003a292205bcb71092603cc512401d803a1ed204fc76d0a1d01d65b8800516ea00cc30680c501920d2c3fb864b08ee2d9402083630926040c15980a50c4620b446d820f01d60b4403a800516ea00cc5b884930696040c159862316ca05ac0a7828711760f4c56088eb058e04fc3ff4075862e2c44194828701cd014e5b88363056a051a028cd9b16e2124c1a5810307960acc79786230fc203840298d1103a216c414080751226230c35e82131f323e1c7bf85970662129c04f83c100a202dc06f405380a611fc1d784a680eb3c1403a410396e211d43208464814f3cbc175832f014e12043f08d9b05c6206434888ff1d4e27bc5cd80670d6237ac5b884930c463c1411589f31a2207442d88281008e3c44367891311861af41098f991f0e3dfc2cb833109a6057431a885b020502765b2818f025a2dcc3df813b15063854097893d1706243c54e8b1b03ae0294485850f0e4e29a456e81051b3612cc7b68b7116ca00cc1b1800516ea02742498331151618d426889d0813b3dfc6c382eb014e120475a8b7116ca00cc1b18deb000a2dd479787e11f9e3e847828d0105c620642d3833703a234442a3809c825b2dc45b2803306c60014096414f91ee038455f414796e20a34306412f806604bc064860c825f04bc5b980a5105a2b744308b14825f2d945b8803306c60014096cb75144e167a070c1fd01c103ce5b281f90521017e04c805f0ef9039e50b841f137a0a2c1e98abe81c30f4c2b540a5845200ca03ac6cf008e3c42033cf050d5a1aa478884511dde118a023c935147211ea004c0c508ee00cc1a58b6506c600145ba849300820f2c7b68b731f9e3e8478289351e221b3c48988c30d8a1af420e82130fd23e6458d8f871efe187c40389110ef60f4c0048ac11026019a019c7b3000a2dd4023864b01ce02947bf800516ea011c3258b7116da1ba45b98a83074e34446c38d010f5601d474f84b31e5e2d943f08e151f9e3e840198b6d0dd22dcc0238b7108ee00145ba864b019601d43e380e10192259c170845d123e105c1b840e196da1ba45b9807511b620b40028b75008e) (ReplayFast.packedGroup 6 0x10456280331bd61ecc02f8ad50b521f846d182d50d8621d42408ef11b0e0b8c40c84630f5623fc2148ea71d7a0a0477c8f130d5e01a47b684b31f420164028800503e607a45b8405f80821f8403a818900bd009e020834902ea009a019c01716e22dbc239807300ae01443d580691d3e01c40608d11019234042d487e10012016c3df8d9b1b460b54361800500c219540f98ef11c2a12cc3e489bb01d61ecc7e788c71b0e0b8c5ad85b7090223fc214807f1b36361c70a897110c200ca03fcea700fe3ad44bd892a80ff3cbc70a85a90fc2366c6d182d50d860b8c5ad85b709022dbc0348f6d07963a7c7788fa113d604d475e82811df226840f48f7e80e700140f9805116e21ecc00b8363008203c2038cb7100ae2dbc00b835908e6124c33b406196e22dbc00b80a716c5016e5b8801700ae0d6441187f6806734a46938537019e05dc030401780ae00145b88b6d128a01cc0608b63002e29cc086401796da1ecc6c38d0116e201cc0608b63000a07cc0288b171b360b8c02b894500b6281c6888ac31c2a1f8408687c70e06005c4b8881903d214dc59881a708bd005e002801700ae2db44a387c7014a3f3c5b8805100e62dbc0c781f30f66031c06285450066190432282c30a2e088c2fd808b00be1b6c0a2826b061e235c2b6812880673acc0048b6d15063a7c7538ebd1de200140f9805116e238543f0807301822d8c3d98d87019a120400d87ab11fe10a458b8d9b00ae0d640268f6d1a223cbc2598fa100e237ac06a86c703d23dfa00bc00516da2dc403980c116c6281c00481f300a22a0c02b8359009a03244a389231586208c59d8a79002e19a4019808500fe19ea042cb6d000a07cc5b8807301822d8c5618a071246208c00b866901922cec01989251686102c5b7407f8ed215ea039cb6d00ae2514002807300fe29cc086407f80ae0d642a281df16c501ce028883d16dd015e5b8800500e6147c02b80c116c629cc08640578c1a015a026c2b5009a0c5a02bc00916da2b0c5bc8a9f00a22a0c0208b7108ee164c002892300e61f1c0c787c90cf62d8c0dd80c105b207e402b80410496287202bc0570716174c17b809480eb361c68081d10f6a059408a407380a22dc40428363016e001400481f316de11cc778809d1c2a16a43f087ab00820d2c1e580cb01be1efc3d98d9b1b0e24f417186c316b616dc24080fb1d3e01a447f8f6d0852036475a89eb026a03cc320864508ae01cc1e58ef11d3e001400481f300a22dc470a8d010b5224f436187e11b36361c1718b5b0b6e120475a89eb026a1eac47f842916de01a47b684730192029c6888f2f0caa12cc7d0882d0f9226ec07588d31f9e231c03a8d9b1b0e2dbc70a89710a2e21843aa813880eb2bf477c89a100fe3dfa039c81915fa3be43e280e70aea1f441c5851b061218741e288490e1610d403a85eb02d6025c17a8abf00e602f441c838281e702141e58ef101f63a7c002800903e601445b88e150b52037c3df87b3127a1b0c3f08d9b1b0e0b8c5ad85b70902036475a89eb026a1eac47f8429019603245b780a71e5e0d8c7d080171272105c0d2881915fa3be407988391612225c4dc89b70219039e79784b303e63e8454887c70f9202947e780e715d5036607d87bf16e202141a58051008200140f98b6f08e62b0c0c780d90b261194081838b0c8a0e841cf83c500ea129a07dc00503e601445b887b3010a01041b180f081e73f3c06285f501a615da078cb6f08e6145c52b83810e11039e1a5847306921dec3108a350e1610d4134838281bf2dc40428b6f1046254206ccac30329034e1a4877b0d45032e04284f916dd01d603a8b6e810b001400481f3016e2db45618785002e192c0bd87c7014a2a0c028859300822de454f8b7116de063c28d86450c82248c1a084730196031c22c84570fea038c1c5830907c20f943858435010a2c8417a86170bd601cc33f40cb80a220f45b740b796de2d8c2508050814f0d2c43440a590721be204fc3590a8a077a04eca9515762de2024c049151e0e2a047c4290d5501fe5b7847302da145c184831680eb02144e181cc80e32dc400280c10192032c495405196ca1eca004cb710012001432481f2801300240f98004801300245b884d509ae0c5c410403396c6281c53380510c49002600280090d3a07ca004c00914562d8c0028b6d12462b0c019801703e500ce5b68a07075900265158b63000a0024539899b16da281c065803280132dc41aa847714562d8c0028b6f00e2063418d80410aca09345cf82c70612273c2aa80cb16da07cc2cd8923140e179417987a10cd21dac06280c707ce08ac0044071800a07cc5b78b7108ee17945b28a9f0ede01c426d82c70a2d01c65b7847701161132033c3c3113d009e2428349158a1c2c013406193d2197202fcb6f090a2e12028cb6303c215fc37e85e280672db45408a850cc62474086401d85b6148a002c93716e201845a1800516ca063400e820100be2dbc0028b6500c20144584801d1302196451d8071003a01440028061130219645238a5114762c8c58e853f00ce017c5b7803316ca0634584883913be25ac48181050ed2259c17a86ff01b22db449d83410f1212341db407186362b6453f406780be2dbc0028b65031a014400e862916c61b6416c80a105ba030424b817303f2047408781bd00ce)) (q (ReplayFast.packedGroup 6 0x2b0c4bd8b7882cf2244346405f9e0a11440b183cb02cd003e5ba8b43164e003c56187c716f22abc08683bd00be2884451416582ca0a74558822515fd03ee77780fa826723b4478819f01d21c5450640cb9e5e27ac09a87af1226127c5a380b9819602e47bf8085026608fc7b6817282373ad47828e9f093a37ac34d85ef1e0a16144b0811b115d06767b6808f0339058e7598b6d02c6059c34187e4829f3acc5b68b49029d03367bf80cc833b1ac40ce417796e63db4259817681cf2dcc7b684b3016e029c07340cb834e032c5b941a597562eca065cf6f019505ce05381a482bb05744d58172833b1ebc48980cc81f706d40ce80fa8197029c0658085036608fa03cceb300f1039e04a818b01cd06d67778b6f0b0a184407dceb301f62db20d9c0750316037c1ff8f7f0fb506c60d88b70819b2dcc7b684b3019906c61a58ade82ef1f6c7ca86bf01be05da0a7ca110d06053a0d6c45102b905ee25c82af145105de0bd8177047d06a6448810e819b1ae4066407f8d62244c03f41a78a0e1afc042823f00ea12cc0c540d59e1a0294489846d00ff287c05b807f031603520d2c18b00e903ce24182c50e7903662d480d901e506563158b131721037e7cd80de80ff3e6403f418b9f32037a0c3cea913dd05ee7d08b4e810b3e8404240959f4202520bbcfa10b5d027e343809e82e7122404f416f8852027a0b3c6870d51058e24486a882bf1a1c355415d89121aaa0a7c65308f5050e3298efa81c307e4070408181022dba090cb7108ee2eea088c11116c5003e0908b74801b003c00640098086366c17c814300122d9a05ec48109e202f2004c9a510360022097c25704a623aa040c081044204ba021c04301e505265d08210828f3c1422887ae826f059409b414196ea2c9c58389af089104fe1438289083d04f67828451067104ee49d881c827311440ac4137829a282a097c26307ee1fc41f9412d8032008439b8bbd159500762c6801c82570c841044121909a26e4328411d9e1a03a459e410b8216150208dcdd50fbe10f40d08802822b3acc5b6848113d6082c34d81a0821f115424e407980f23be2085c62d0c4615a207fc495150d03ee2c289610fbe2d2c34540f38b522d82078c7bb092619da075c3c90eb5039e046823e817f07f40fc81ff03f602fa066ca1f1f42033206cc0d9065d037e7d085aa81b3206c5a240d580ea08fa069cf0d030a2cf2021c2591036010a066c0851f320bc42d5807481971afc05b83ff1efd029e7b980a6817b3acc5b686a50d0623fa05cc3330d7902de46186bc814f230c7c440a59e263c9a04fcf110d5902767888f268017002c34c40978d2e1a6204acfcd0d6d02367e689ec810b3f3c35b407f9f9e1a3a03acfcf13d901ce046863a80e3155c5838ae280cb2cd45b8400d801a205a030c35308dd017e3048b7480b723e40318064803b189c00e405981722dc202bc1c316d9014e28b8b6e80a30f3c102404d804613f2017c02f16d9011e18e8b748073080c5b9400980121692019c5630485009e1138366802f2ce400d4009865e173a002c017000a00245ba8a8d13f22dca00bcb7100122dcc00b80270066014c5b287b2800f07ec16082d30242001a019c00514e61ecc01988d9021900ce23b800916e62d94085857300820e24163800514e62db44d6810c804f2d8c5b8847701820024013804100720b0c4cc8a6112022dcc57a81751061009e5b28b63057a2db45b88ac3013e009c325864912b1009e5b88b6308ee2bda00bc00913f22dca004c05714f6005c0028b710012015c019805f07961eac74f81f300a2385468085a90fc21efc6cd8da305aa1b0c02c8875090223fc0308a7300e63ad44f58687151a3f3c2df8b1b06b212cc7d08f2f057a3444038804d1eda286c03a8033163600245b8800503e6014402b801700b6017c1ac806114e601cc75a8071009a286c7b682bd1a223cbc1e587ab1d3e385468085a90fc21efc6cd8da305aa1b0c02c8875090223fc4f586871bd6010423b8a8d1f9e12cc7d08ac502aa0be440c8ea715fa011c0138f7f13423bec56a81d11b0e1eca03aceef026a1aac358807516e200140f9805100ae005c019805f06b201340308a7316360d8c3bd818f021a0004349870b02820c5a03acf7f0d72084c7cc8f871186244c7928f131df200bc12a8afc804f031423b83630b2e1dec310834901a6009c38586410c8a0b4c33f85eb07e22be2039c945021901c6306801680c3005c15e8b6280b3015c53d87c7105a00145b88057002e00cc02d805f06b207cc02880710caa1f2430680590686032402680eb120e248437f88e5118e10644ee806080e3005c15e8b6280c328042e6405f91b2250402c87c680b72dc400b805706b2208c3fb404380860b5202cc2b7057a2d8a019c05714f6018402d8b7116de11cc7788051002e0d8c02b8359000a00240f98e150b5212cc3f08fa10f7e366c6d182d500e21b0c06080c5019234440398e9f00d21eac02083cb1eda2b140198deb10ea120447f84290f66361c17188191d4e118c02f80590b623ad4140897b12f225144a38ef91e5e04343e38703014a18dc7e7824713423dfc2cb802680b3001402d80591f9e20e45848897137226dc086405980e63a7c00b83cb000a00240f9805116e238541b187bf1b3601c406280c11a222dbc239805706b2) (ReplayFast.packedGroup 6 0x2d9a016c02d000a2d9c5b587be805b2dac01680490dd21eca024cb6b16ce1efa021cb6b0f7d00b65b8847716d62dcc0168557160e297c5b78a570f662d9444e8317107900b60168b6516d61eca016c043004a2dc45b58b4302362dcc0f18afb00ca0104016807d011601241118477112e038c5b38d9b0772014c1d588a701e2171c50a80cf048229c4116405396e238545948dd5004a2dac5a1811b16e6019423b819b1a222c4c06184a509021f845a284f1093a37ac3cb869b0d420ee478282ab00823bbc7b68f2f16da3acc00d87b3027605bc6c38e9f0d6209b404e84bf122603ec05381771efe23cc45882c70fea2224386815102420c5c08285c70c8a11ac4e44043804a2dc45b58b4302362dcc0f18afb16520194016808b1dde01246f58f6d1baa11dc70a8f2f0bae2e5c4ad845b04ee3dfc0678d11112e038c6938d0116263c145b38d9b0086068400480c309261f8417c87d3017a043c5b684bf003604ec03c816f1d3e029435880fb00a501961ac834b151e2db40a28ac3023100b65b8806516ca00b4547807b0b922272016cb7100ca2d94155802d0092078c111811b08ee041c5b8806516ca0aac01680490446046c23b85d70b92116c1308265020a0a8414d8ac7111203fa083c1070b8e19142f08265055e04145638390820f2dc423b8b7316ca103422d80c7018a038c5b383b9024207ac5b882ab004a2dac5a18afb1652088c31684770652104424a8b6d0efa0abc09d839080cb2dac3d9402d96d6041c5b587b303c62dc45b58b4315f618b402480650b8e172403d80e316ce0ee409083030446046c29382c702f6046c02082c716e2171c2e4807b01c62d9c00c81fd005a15d4163811b07720484181821111ce1f12016c1b7049e00b20bdc2110972211404489570aea00b2083cb650f65038e3df8b6a80f72dac54783b90f7e2d9a016c0410bda17cc5b88b6b16862bec5948223023611dc5c780e30716041c01680190f7e1f145b3823d177201ea016c38b01c600b41084065858e088c5b9811b16e211dc1308265020a205426d8ac716ca15d43a282ab113a2a3c071817b0c8a179c05880648093078c5b88b6b16862dcc111811b08ee2dbc305808b07ee074c0c883e916ca15d454e804883c7046c5b8847717322dbc52b808b03222d940208ae7062e03ba0c8cb6b0f65046e08d82c316c9046e5b587b281230244104411995221f1445440a3858e1a1202bcb6d07963ad474f849d0d361f9459e8dd5097e046c21f85bf03c5014e46281768093022c2fd82c31106227401389c5125e01041088317009203e2027cb07168623ea013c05307ed00960128b6516d61eca012cb7106aa015c0c8822b16e200940e08b6908ee01042b2838b0586009c0a288cd1412013a02bcb6b00ae2dc4125802503820b0c111804108ee15941c58981042604645b4824716c608fc1218b8d048a2c1c5cc8b6b049a2e245b685d50b1a279c0bd83a31162299c534813707ce028c11f8b71008207041618243160e2e344c0824504460e8c4588b890b3609341238b63146e0d0454240a388261aec4a3837480af2d9c3df4025848e2d8c11f824316e22e345838b9916d600944c086230ff2175422d841704a62ba402b87bf16d5015e5b3818d0f66113c54e810d04461f3c02b872301462d5a129c9810ff2175411f8243160e2e645b584130f91092e5b885310da5091e5b8898108ee2bda122c4d509ae2e9a121cb7116de260429883d7161e135426b8369096d090611183c9078608b211fcb71060a2dca0a4c14916c906f65b282c3037904665b880c506c904465b180c102320442118c3d116e908b625c82c316fa1fea114c10502a619e210dc1530829084e2b1899e808b031c022420f85860634295859c84172dbc2398a1282930b0c0c68149029a22d20a4cb690291081600c801f00421fea0cbca9f032d080e42e805884032d0c5b5415b96de180c132815b07ed014e072805283ef11dc104885d006e038a078c0f116e107ce5b785fb07ed07c65ba864f0c7e08943168b29025906860028dd51a2206543cb81a083df155c39341ed90ba1dca0f5ca8f122d055e383871f108201cc077415191e615ea051ca1b0e8a286c1a2856702ad00e65b980a302a200e20f2c1e516e907a63e980bc83cb2ca458241e196ca159436d41a985ae06543e984811c2e1ecc5b28d870fc206a20efca230052238a06fc01b028e244c03c81b5093e141c35f809501be070a0eecb6f061a1b820d0c69b034106a613681a8832f2d9416185750e8a1b9a022c369032e01120ecc0c11331075619689bc815717dc41340a3814602aa0e9cb6f08e6014a002c00516d5074605288c4839f2d9416180410ec107365a483cb142107260a3809c82b3023c0ac86b112261ae450f8085031601d40e1c2f1134608fa04ec7e51e0a02720e0cb6b000a2d9c5b587be834f2d240ccc3cb1679047611a833b07220e2c163857503ad037e046818b034e037a04ec1c103323c147778b6f0f5e027408e879e80ff3bbc23181c102de01fa0e0ceef08c61f94069ceef16de1ebc04e80d3096106fe1368166837b2dcc2af815309ee11f20dacf0508a22c62052c1590b2a02920b1ceb30b4e058a0d9c1370421069e0d387da81f73bbc03c8f0d01f5069e2598f6e8017002c06c89d481eb2b0c07a84a282e7)))) (q (q (ReplayFast.packedGroup 6 0x1efa009c01116de2dcc57380ab03ba1d041044011802224245b5401196de022c1618b6b00222dcc4d4800516ce1efa008cb7116d61ecc0078a9d16de022c00884730f520b1c0678957058601041c08879153100465b7800f16d611cc16180410022060c0c089030ac21ecc3e28b670df608f40dd838102a100460088b6b0f6500465b78011001e2dac3e4804108e608c400987a702a221e45b383810116155c4e2870880272dac5b78431085a0434117820716de11447828b6b001e2a743e4823113f23cbc2398e150022022c778887916ce366c04680050dc6375402d8105028a004c104885d138a066c2ab8991049234444ab81e5002a25ac6ff8195129e37ac6c388f30f2e06a4100826d0d3607a40b184bf01bd016e161801511d61f1200acb6b0f65004e5b7814d06ee033c50287a880232dbc3a08b70801f2dc45b580151c2a1efc3f080110382375405a801313f22dcc3d98d8705d6030c5b78f2f0f8a01a40d0849d1d660b0c045848500823a7c7788d9b127a1f4c0f4848113d6016c1ac8357001e27e45b98b6f090a155c0a8807101020db438d400f83ca37ac3cb81150d361f940d6800f04da344c688809b01820b6410480f9028a05ac08089950231016e74f80131d6607046ea80b513f22dcc3d98d8705d6030c49e87d3090227ac0f48d9b0fc200445b78f2f05861214045806902b61f140d080411de20254688826d11221a3408a87e5035a003c2ab811b04c6016c18b8435096e0a6c3b980f902620584107401596ce1efa007cb7316da3bc45b781e5097e01e409c8913002a1e9c01e807b0a12003a00acef100f23db43588b6f036a039a008c1c11baa02d400989f916e61ecc6c382eb01862dbc797806903423db47598e9f05f63bc400a800100220d4402e8071012a37ac25287bf1a2212045b38d9b127a1f2408688ff13d61f841368797110201f434684bf022a017c03c81470d6206d409e80e680d31f141618b6f011612145b587b300d20c244e283f904761efc47586fb16cd01a65b78b71043e0884161808b10a9017605a81a113f22dcc03881e516d5004e5b7808b090a235c5b784f916de02d40b481f900ba2dac0798b71090a010456280130f8a07040348b730586022c063807101fa2dbc08281450146094410940fd928603f43038126842729041fc40fd8586286407e87be81e72dc40798799018e049c24c8938824f12140208ac50f96203c0e082c3024e08641c8820f04a2180c3ab41279092180c156405d86962dc2009c1f902d2005400981c105862dbc045848500822dc41a580c5158a19940ad843501f2017409884990676084410c8127041f15b459941f982d22dc40fc821f114d07e61a58b6f0116121418483f910be0dda0b4cb6b0f6607e444640fd96ce16640b489e2816b2dec5b78b7103822b9c18b883c812b2dc4060842080932dbc2fd804901fa0254200820f016a116a107cb6f01fa10045b8831708c1025604a8b70804f2dbc04585fb08e6009a089c3c900960e2c0898592840326745bc41f996ca0b0c0a681f911d61f120f9cb650586051445f41eb95de1ba42e841e3853e097a0edc7b305862d920d9ca690365075e23b8b7081eb0b0c0fe85b280ef031403b409596de11cc04581f2810b03d45b940238046221a03ac075010a0252032c35500c9015e0e0805682af26c40ab41cf841e2d920e6cbb116e1048600980150241000e00187648333066403c414f839a053a0d3c1a700f1070e5b281cf0635028e10c80a3071d06e62788b82836f340400441a38d7202140c5807580ea070a046cd9b16ce00146ea82d680eb02340018074805b000c016404f809e2dd20d0c20116e906765948b7482b3000c0ac40cd8006033203fc00300fd0216001808481ab000c06a40b9800602e2065c00301950646001819c82f72d0c5ba40478006011a0bbc0030b3d01c60388b7482df000c3f341518a1a2dd208dca5516e9043e26c8b74820f000c36a4103800606e207fca8916e903f6001840681f7000c28840f180061412071c00301f9036e00181a2819f26245ba40bd90de2dd2053c00308110276001827e80fb26e45ba407b909a2dd2029c9b316e9012600185de8087000c1c1403d90962dd2016c35b16ea19241aa847709aa135c18b845c804b2dd442689b50c7d000e0128b6b168600b4426884b00061efc5b3803d004a2dc45b58b43023600b400187b316ca0194425884d0a122bb423b810d004a2dac5a183fb123e0bb43fa403d96e62634374400396e22dac016884315c220e4576822508ee2db41a5804300a6022c5b7807d00f6000c01e885f07920b1c024838b13a615d432d81d703b60d7c10b89f70c460eac24988bb1262040c2e38645019e12bc11b87bf04de264c5b3858305d101ee5b5807b16ca1eca03dcb7108ee00b45b6834b0086014c0458b6f00fa2dac41c822500820aac1d584931262171c32280cf00f501f65b5884b109a2bb40128b4313ca136203dc241045a01241c580db01ca12bc2b6883280a72db45b88b6b005a20e408d847700a617840d8405396d6014c0208b650f65014e016804316da2dc41a58b6b1072089408d847700920f241e184b904ca171c0d84049820a0124570805316d61eca029c38b071e2cac5b2404996e62dac425884d15c22a743e4880880872dac3d986e90086) (q (ReplayFast.packedGroup 6 0x1a45b3404d93461fda01dc8db16e201041618477010600ec38380c9009a03b201fc01f00322b9c2fd80a90612024c01f404d822e0494247403f80ee0822015c02b0586020c0eb80410042007c46d80ef01922b3c3d888d680770d2c0eb84930ced00d60e082c30106054c43f88d6805701041618b7108ee0762014cbaf00f50046001806916ce003c20d87b312122d946c3893d0dd21f840208b73122a05040088359005200ac008800f00d22d9c3d986e916e6242401285090f8d00ae5b68b7108ee04740348b67000a37546f58797011a129424e84551d3e3ad44f58f2f07960bec47f8f6d1b36003c02c8e151a22005413687e5097e2844051807d087e1ac4489814301ce06d477780568053003c0348b670f661ba45b98915121200940f8805302190046007806916ce000c3d986e916e62454484802516ca0104008802916da2dc423b802f0696044c10881f100a60432014c00f121201a45b387b30dd22dcc012810d00a62aa2008c06916ce2d94161805b031d000e0348b67001e000c0c1817d127e00ec001893f000201a45b38005002200a45b287b280232db45618a8316f22dcc55280110bee2d9401a8b9302a602ac2e588e102ea23a4015403b8f66242405e86e9021d00a60348b67009a01a45b380290f661ba2014c0690052000c007803b0e4e155c46c893f16ee166c01f404d96e61ecc374403f96ce00141618145044e099c0c4816b16e22d9c42d84b90646124c15980a704e2190405f81f48077000c49f8b770b362a0c0348b67005206245348b710076003c00188d9127e2ddc5b8849314d2166c0348b67000a00a40a28189044e0b0c311816b108a216c09b82b312360844068854b027e09e40fa84af0be6038201dc07110b604dc01782108053000c00088a6802f0d8c59f40039842000c5b287b2800700fc0868b7101362dcc09d8b6d00d22d9c1b180050fc2003c0128e151d6a12cc7b6822f1baa02346cd87b31b0e24f43e98481002e04345b8800f01362dcc0128e1500d202345b380051baa1ecc49e87d3090204ec0dc8d870f8a00fc3f08eb509663db41178d9b0182344413681670b4e01bc25f814f000616fc7978eb516922db45b38363001e243c03880511dde06640ac8f7f0b2e0cc437687d510b61ccc279400396e604ec75a8b71001e009470a8069011a2d9c0028dd50f6624f43e984810b4e053c11182c316da243c54e84930566188c7978029034e3bbc2978003009a2d4c320803a80533db43588b71001e2dcc0128f0502762db40348b6706c603547bf859702da0d2c014401796c6344c136816700e63dfc5b18b670fc208bc002800f1e5e02d43588eef0346005c4624073893605b41044017802e2d9c0028d9b014a04240d340518c462db41598493000a088c1b182c315ce000c2d180e304121eec3208051016501be086870102f223d45b8800f01362dcc0128e1500d22d9c3f080051baa1ecc49e8d871b360304688826d02ce1c7c04687d309021f1401f82c302763ad42598f6d1e5e1ac4037822715ce05140b68eef01ea3dfc00b81a3143e016c48980db136201cc044802f097101be0868b7101362dcc09d8b6d00d22d9c1b182c3001e0094117820900de3bbc0348b67000a022c5b6822f16e21eec24983b30652288c322864101a501be04d8b7302762db4086822f16e21eec0348b6706c6082400780251eda00fc79786b11c2a1f840028dd50f6624f46c38d9b018234441368167011a1f4c24087c505863ad4259801709260ecc1948a230c8a1904037806916ce001404d8b7302762db4086822f16e21eec1b182090652124c511870102f223d438f82c3001e00944d88073019d01be0378913016e01d40c58a1f1efe187c409837b06f2021a06dcf0515661eba069c0cf001d01be78281c90f5e01bc02d8214819f088c02880888183026c5b9813b057a2db205acae7165900fe0348b67000a1f8470a8dd51b3600fc3d98d87127a0b8c0b3403f821a2dc4007809b16e6009409d890f153a01a45b3800504460b0c70a8eb516da2dcc6ea808d001e1ecc3e2893d0fa606e424085a705560f2c02d802f056600fc0af81351dde00ec4af4025922a0092057c463011d00ae5b28575153a1f5c01584fa814728440ae409b80d22d9c3d986e8812b054c16189831135020604181e280fb3c140a380d280532dcc5b6849300d22d9c002800f044614c431182090a820ca404c80291446285c0ef80f7026e22f453481ee80f71f9459e801702b101c61118623025901b60cf80e9117901a63df8b6a80bf0c5c077405d96ca0b0c0f5405b96ca0534337404996ca06340de402791ba2dca005c0051b32002a00acdeb0f79003e0078b6516d61eca007c00f16e1004e30a861a802315d454e8b54801f003c02e893b16da2dbc00880490c8a190402d81d3058e009c00a8013153a017c01dcb67009607f401d80050bf6022c0d78223020a098c32f805114d201b40948583041a06ac253405f80b62d9c00880050586082a02ec01100b62d9c00282c3001e004c5b587c515062ddc5b6820b0b36216a024c01116de016c5b3800503a617ec239808b07ee2b9c024805d015e02c406d840108b501763a085ca80b72dac3df4015802600445b7800f16d62a0c5b68307002a2d9c3df4015800a0d8c2e587ec8027004c0028b6716d6) (ReplayFast.packedGroup 6 0x3a7c0ca82fb0fa6120447f804d001200b45b5800d069601a45b380390056032415e84770026003c2df80470f6624ac5b2803502e50026782804b1d6a00bc0238f191e3627c400f8155042208d403f869b1a020022025c06916ce2d8c46d80130f662b0c5b28035038a2de43e3850912f21772023c02d16d600340018e9f05f638540148dd5057a344458980c300d2366c0ca87d3090223fc5b3803909663dfc0218f6d1dde0f2c79780131d6a00bc03d820702ce09b46c387b280370314063801a806b2a7401a40438bee00ac06380c511d2088c0218622807300ac0168b6b0006031c0628b7311d200a42fb800d069611dc009822300720cec4478739015a037406b88a5062d00ae306800c805300145b38b168017025c0058dd4803705b4015400d801a2dac3d98b64801b00a42988b6b001a1efc5b383b9040500360e08029020e05dc7b68b73044605bc32089a3020614c45b680231dde3754759802d1e5e003c70a8d111626030c02381e90fa61204025801b0b4e01446c3806916ce366c1dc87e104da2b0c0298b6b005a2db45b182c30026236c02b871f0e02063c247847710ba00840068a150dc61ec409788d6801b082418b847710ba003434f843500aa105c08f405796d62db4161801300ae00044a286a716f205d42ba874508ee07b202bcb6b0219014e09984bf003201e435880a500a614b456a813b1d3d014e0168f2f122612cc05c40518f662daa025cb6b038238546ea804b1b0e1efc5b38d9b0fc206fa025c7b316d5011e688819500d2366a014c0691b36036402385c30c8219140168b6b000611dc0e0802916c605fc025802916c6011c4d18b6b0f662d94161806500b1012e5b984c9107623a442e803710ca0e2415784e3157900a6759802d16d6000c74f8e1503823754034808d0fa612044f581e9008e170c4d184771b362d9c5b68ac30446008c7778f2f0026003c0148b6b0f6500a65b28d870dd21f84161804100da2dcc7b68065026a12cc00c86b100961f9459e80a5122602e405b852d00ea14c402c8ad50316344450f826d1efe12fc3bd84d10a0600a40ba813715661dcc06585931e0a25140ab810c809707046ea816704da0164688404796d61ecc0168b6b0006048474f8069011a366c5b38b6d00463bbc0e08dd51d663cbc0078e1516ca361c374893d0fc23db40f487d3090227ac023847715ed011e688826d02ce006c3f2815d0d62011c269885d0a01011e759802d16d6000c74f87e516da008c777801b16e601a45b387e1038237547978013001e38540668913014a072403c8b3d097e1acc47e8a69026d00b6111802c8047012c011804716d6000c0e0804b16ca022c155804105862b9c2fd847306b2017c18483fd111210ac2178223014e191415f4023808e2b0c5b5806916ce2d942c9808b008217ec009847300461b8c0dd818e80972dac3d9403f834a074201dc083012900ae42e802a806b01042ba8197164a0e2a015c6ed025500a626886ed02ea2042010c7b303b62d943e2805a803f0d2c1e4806916ce012c24983a90f660ca45b28017028a062407a4019811e26ac04f401380262d943d9401396e200440098b730bee11dc01a4013802207040418b7100820b0c23b81d916c600a40098b6d0042089401d801f08ae00ac00c80ed00d616f4031402b80e200aa00fc03b00d22d9c797801e80772dc404181e680572d9c3df40298192079a010cb710106079c01089a31e5e007c0348b668043000c0e08b71018e00fc7778041058611dc0ec8b6300263acc5b68e151baa344458980c31d3e1f7c3df8b671b361f84038819511b61f4c0f48763113212046c38f6d04da22445d78115015e00640e482ff0042187c3bd816d01e20c5c22b81d480433db47bf84b30346287c7978912803f000c0e08b71018e00fc777801f16e211dc2fb8034803f0104161847703b22d8c0098b6d1c2a34446ea8e9f0fc201c400f802100323c12010ceb31626030c0348d9b032a1f4c24089eb03d23dfc5b687df0466003c0c88115026a22440c2826d010a361a00fc77b01f5006602082c316e211dc0ec802b16c5004e5b88041058611dc0ec80830042007c0098931019200643df8b6700e2236c44c8f6d00520ed431c87b101d900a600c800303822dc423b8931018e00fc7778f2f079638546ea8041058607646888b130186218c74f88510fbe3dfc03484b316ce366c038819500761f4c75a81b9090201ec0db869a8033000c0e08b7108ee24c4063803f1dde0324249834b1e5e004c02683cb1c2a375402082c303b2344458980c301063a7c17d87df003e006478289111efe01a42598b671b361f84038819511b61f4c24088ff10ee00a41128841107e2a4c7b686b10346287c2848051122500a678287df05f6385458980c31b3606543e9848111fe21dc00f80190ec622646c38f6d04da1ac44488baf0346118c0148a1e80a33ad411c80da8053036c489401380a2000c0e08b7106c600fc03887e10696124c15584770586010400f802900762b0c3d985930f8a0e2c3308399078a004c17240299dde01c446d834b092611dc0ec8d1101061f7c010801f1d6a3cbc49880c9005224442cb828500aa18e43d880ec80533a7c17d83cb0d4a38540e08dd51626030c7bf80690966366c3d981951b0e01743e9826d1eda1204448802880a3))) (q (q (ReplayFast.packedGroup 5 0x2dac01c801d000e1ecc5c68015031a0d84161804914121fdc0a289570c86159400b8329142e10dc0ff87450cc1004e5b8801900260d8402084770aca0e2c1e2818d005a2dac0068b6f0f6606ec0f081490132005c01c87f70a82190c30c401996d6011c5b88013000a2dac0068b6f005a0d8c1618019053e020c04c80390092022200ccb710032004c5b5800d16de00b45c680150f820d8401c802f0ace196c5348137042214f4014402f80262dac3d9800903e62dc4298801306c200345b7802d16d600e4014854d039900a65b8832309260ee400b8a1701ca271a00ccb71002600145b5800d16de1ecc1b083630abe00640148008805b2dc40028b6b001a2dbc1b18b73006a00645b8836116d61ecc5b9855f06c600a40044019809a283c00c8099009100a630784c30159004e0018b6a801b2dc4002821b16e611cc1b182c316d60d2c0208013044a14ec184802d006606342b2802f01d600a4006862d07aa27fc578403380062daa009c00501162dac5c3804f0676004c5b8800505861484019847306c20cec1e283c7000e27f45bf404f96e201041b182c300a22dac0018b7100820d2c4e78b7108e60d84020856500ce0634002821b16e60d8c16180610bb60b1c02786e3119a0cf2028c051031a01842ed81f317420244299405180062daa024cb71044a042c29d403b96e600145b2803b009101160228b70809f022c14f827b040901360a982c3141e02041128a76808b0114307401186ee0b7a001c0030021009600180248097000c07f404780062422021c003009d00fe00181e4807b000c0ce40398006050201ac00316862dd2017c00302f500b600181508057000c2ad402980061e9a011c0030c61008600180bc803f000c118401b80060e9200cc003120900560018914801b000c32b400b807a000e0018b7080132d9437181ce8007000c0118029001a2dac016801300d22d9c30684930f6600845b28a2515ce0ca418b400380d211dc00681b11c2a00a45b5802d001a0af46888b131baa030c00484a50902002c18c8d9b032a00543508b6700863db401c802b1dde0f2c797800f08ae000c5b587b280072d946c387e104da12fc0c3813500321ac4001802d16d6004c006834b00560314063877b02e2165c00d873f065600841e040039efe000c25981a31d3e00fa004c039005603245b5802d001a0af41a58477044600243bd809d1346012c015800904461dec04e8457005a2dac006834b002601a45b380bb16d601a45b38020801300a424e80431eda00e401580c916d600b400682bd1a222c4c6ea80c316c60d2c23b8f2f0026003c70a8f7f00d2000c2598b671b36) (ReplayFast.packedGroup 4 0x15740fb4019801a2d9a005cb710012003c29881c300960062000c001001a2d9a000c00b0002006200fcb7100262d8c08882d90142059200cc00f00222dac02380250219005e5b5874280172dc40088013001e2dac307821d002a005c551800b15fd005e5b88011001e2dac3078045029614c40c986d3004a008c00b8b6b0012003c0e0801116e20874112801f025a012c108877f006e13aa00bc02b0e85002e0058020802b011c5b5401380220054007401196d6000c5b587b316e214c40098b7302961b4c00e82c916ca064c0a9818d004e157c2618adb05ea12e401d81ff0c020042009cb67001900460fd86e312c6026421b8123105d003e5b88b6f001e11cc045801116ca0b0c02080ee80232dac3d9400f96e22dbc239800f001a2d9c0088b6b0f6500465b281f30c262e8418b814d002100365b587be80132db4002c00516ce01a2002c00516ca2dac3d9400596d6000c5b8800d16de00b45c6801516d61ecc0c682c30012159c4738b71003200b40068b6f16d600e40028b8d002a0d842b3855f0a72196c01481b280132dc4016800d16de2dac00b80250072124c3d98005029206342c7836100260b0c29480090646285c0ef804b0eb900665b883610fed005e0238b6a800b00144d187f8800b2dc404c800509260d8c0068b6f005a)) (q (ReplayFast.packedGroup 3 0x140008b65029207cc161818d063601042b28083016206ec18b8209174a03e401886430246072c0e38619051d00160088b6b001e00f400d804280032dac00087b316c900060078b6b00260044002800916e2011c01f800105862e340c683b90f662b0c0058b69029214c400e847706aa184c02d80410aca007c119800712ae29b40dd838b045229f453381ff07ce269c1a0842704e6190c21b400b801e00445b58009008e0094025810c800300245b88011001e2dac29880010016005c5f984c3098a07dc0258015004a1d0a00bc0110012003c5b5800b002a009400c804b002d00665b880010a6200640a586d315b6) (ReplayFast.packedGroup 0 0x800316d50006000800d16cd00065b587b316e2002c1aa84770a62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x884040000000000080010000000000000000084200004a0000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x884040000000000080010000000000000000084200004a0000020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x884040000000000080010000000000000000084200004a0000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 55, 58, 77, 82, 87, 156, 171, 218, 226, 231, 235] 0x884040000000000080010000000000000000084200004a0000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
