import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f23a472869)) (.fork (leaf 0x15226444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21bc3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c470881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc39853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xda13425845) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be35c678c7)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619431843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d638c6586b)) (.fork (leaf 0x10f18d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646b899)) (.fork (leaf 0x1021c43786d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd212423809) (leaf 0x79072)) (.fork (leaf 0x1d22c454889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2e45b897) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19e31c61847)) (.fork (leaf 0x1ca1b432825) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba35462855)) (.fork (leaf 0xda1ac3282d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0x1021842c851) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19623c45883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5602c)) (.fork (leaf 0x1161a7) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1d239434865)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1111c5)) (.fork (leaf 0xda1a432845) (leaf 0xced96242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13625c49883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10e1dd)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xda19416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e1a1) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021f43d86d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3ac728e3)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x202304588a1)) (.fork (leaf 0x1c61ac33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61d439853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6384f)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x1021e434839) (leaf 0x114621440))) (.fork (.fork (leaf 0x101153) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4748b1)) (.fork (leaf 0x16e2644b893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1942682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x14622c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb6d66234)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5683d)) (.fork (leaf 0x10aa13) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x10e1e9)) (.fork (leaf 0x13623445883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x107145) (leaf 0x7)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22644b889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d432835) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d459835) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1d432863) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3945686d)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba14426845) (leaf 0xba1540e815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c48821) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3a473867)) (.fork (leaf 0x102a03) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d21c434865) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e43b869) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c63847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x111195) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2d459893) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21b43284d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043e879) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb4d62234)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe619c32863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c6a859)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x104147) (leaf 0x6704e)) (.fork (leaf 0x1d22a453889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433849) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1a432825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2644a893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1181dd)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c456831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16629451883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c53867)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb0d5a2b2)) (leaf 0x3703e0600b91682a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c632c61883)) (.fork (leaf 0xe61ac31843) (leaf 0x120810))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11518f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1322240c809)) (.fork (leaf 0x1622b4558a5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1161f5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x116a2b)) (.fork (leaf 0xea1cc32835) (leaf 0x133836))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xda19426845)) (.fork (leaf 0x1762dc598a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1da1b42682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc778bf)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c64869)) (.fork (leaf 0x18628c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb8d6a236)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239454869)) (.fork (leaf 0x1922a444809) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xe21bc2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x102145) (leaf 0x5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca31461845)) (.fork (leaf 0xda19431825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a233c66851)) (.fork (leaf 0xf61bc3584b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844f891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c61ac32863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11318d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436851) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x610a212422843084)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21a433849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x106a0b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1d432825) (leaf 0x123816))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x114a27)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622b41882d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11a804)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x5b036)) (.fork (leaf 0x1622a453889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023e440879)) (.fork (leaf 0x1ea2f45a895) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16626c49883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1141dd)) (.fork (leaf 0xe618c29833) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1941a825)) (.fork (leaf 0x1622b454831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61ac2582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3d877) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19631c61883)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11018f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1cc31853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e31c4784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x114e22442))) (.fork (.fork (leaf 0x108153) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19231c62889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x124818))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3d479873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x20230440841)) (.fork (leaf 0x1e62d4598a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b42682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a473869)) (.fork (leaf 0x14624c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x109159) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842f859) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1111e9)) (.fork (leaf 0x13623c45883) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4e01c)) (.fork (leaf 0x10d1a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce39471863)) (.fork (leaf 0xea1942a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ea2d459835) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca19431825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1181ed)) (.fork (leaf 0x1a22c448889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233448851)) (.fork (leaf 0x1d61bc3582b) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c63867)) (.fork (leaf 0x10817b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1de3ac678cb)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4780f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x10e1d9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023c4768d1)) (.fork (leaf 0x117195) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d4598a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1c43684d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c861) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb5d64234)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xce19431823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x72064)) (.fork (leaf 0x1722a452889) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ea2d44a835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b448831) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21b43584d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1662ac51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb1d5c2b6)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12223c46889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439833) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x19222424809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61b43582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde19c27847)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10716d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023fc70881)) (.fork (leaf 0x1161a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15224444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb9d6c236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239464869)) (.fork (leaf 0x19226444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x20238460881)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1b432863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc3583b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de39c678c7)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619431823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d632c5586b)) (.fork (leaf 0x11218d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b859)) (.fork (leaf 0x1021c437851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22e454889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21e434867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e639c718a3)) (.fork (leaf 0x104177) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2cc4b837) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1121ef)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1101b1) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb355f2bc)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1171bd)) (.fork (leaf 0x1021842c821) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15626c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x5702e)) (.fork (leaf 0x15229c52889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023c440871)) (.fork (leaf 0x17a2d452895) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1131c5)) (.fork (leaf 0xda1a432825) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16625c49883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1121dd)) (.fork (leaf 0x1e61ec39833) (leaf 0x131832))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1101a1) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10d18f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6384f)) (.fork (leaf 0x10a169) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e42c839) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x103153) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1181c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d459833) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b43284d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x104159) (leaf 0x11b806)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842f85d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1101e9)) (.fork (leaf 0x19623445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1de1bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x87)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2cc52835) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca35462845)) (.fork (leaf 0xca18c22825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1a228448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda14426845) (leaf 0xea1541a815)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f821) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c638a7)) (.fork (leaf 0x104a07) (leaf 0x118629450))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1be36c678cb)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xee1d439863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21e434865) (leaf 0x12789e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da394568a5)) (.fork (leaf 0x16e29c4b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c63847)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4768e9)) (.fork (leaf 0x115195) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21b42682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c871) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb5563234)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6a054)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2d452835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219422825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c456891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12a824))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15629c51883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb155b2b4)) (leaf 0x1161b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31823) (leaf 0x120890))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11718f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x15222414809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ea1d439865) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc59893) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be3646b897)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10f1a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239c54869)) (.fork (leaf 0x13224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10815f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11e23445883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x103145) (leaf 0x85)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec59893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da394668ad)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc3582b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a473867)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1822e45b839) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x118a2f)) (.fork (leaf 0xe619431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2444788b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10a177) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca19422825) (leaf 0x123896))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x10e195) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544a855)) (.fork (leaf 0x1da1b43584d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043f841) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb4561234)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619c32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c6a899)) (.fork (leaf 0xde19c2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x5d03a)) (.fork (leaf 0x1722a453889) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d44a835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1a432845) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1151dd)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235462855)) (.fork (leaf 0x1d61ec3584b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15629451883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c63867)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c631c61883)) (.fork (leaf 0x1c61cc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11218f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xea1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10f1f5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232463889)) (.fork (leaf 0xde1a433827) (leaf 0x124898))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xba15426845)) (.fork (leaf 0x1e62d459893) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1da1f43684d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b452825) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2d45683d)) (.fork (leaf 0x1021842f821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3b47586b)) (.fork (leaf 0x15623c45883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4f01e)) (.fork (leaf 0x1111a7) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2e45a835) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x10e1c5)) (.fork (leaf 0xea1b434865) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16625449883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c53867)) (.fork (leaf 0x10c17b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1d239c728e3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61d439863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11620c05803)) (.fork (leaf 0x1762b45582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21a432829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e434859) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x10d1c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x13e2644b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762d459893) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b43284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f4768dd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x12622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb6565234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d638c658ab)) (.fork (leaf 0x10e18d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c64859)) (.fork (leaf 0x108a0f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x73066)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21a433849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d639c71863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1aa25449815) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c456831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba35462895)) (.fork (leaf 0xda1ac3284d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x112a23)) (.fork (leaf 0x1c62cc51883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc2f83f) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x10a163) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224447889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2b45282d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3983b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc59833) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c63897)) (.fork (leaf 0xe21bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e470881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xba56d236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb9c58d415782ae2c42180cb190a0e0e0a0abc15b02ae1d0a17fc6f103a10bae58c850f07050b9e1eb8b7b07b10b9679e84971e7d0b8e7c3858f1f1107b67cb81ed1f310b8615a8a8085bf2c541648acd02f21ed40a681d085bb1e0c3c081ca85b7258c48541b5836a2c4a16cc86b163d0b5e09f81d085a72af45638b2c84ff09fc58b42d1870a2c6208bc1170dee2c72144c289162d0b3e2b08b20859b0cd419881c885972c74235847300e2124c0e742a586720a920bcc90302f22422164cb15159a1eba163c7510eae0aa2162cb17052a077c14242c383ae1ba439486e0857f218c481428385122dbc14142bd92162f1448441af835e2c4a15dc80b101a2cb215ccb0d01160a5406b42b59342268c0e542b392b6259459642b195ba2c52154c91305510aae4a2893f16590aa648b81d0854b0cdc0e442a3961a0ff404080d2852f0eb41d581c8851f0e241c781ce85173ee47e44225844a37e213ec2251bed09ee1128df484f308946f940f981f2341213ac0f91a0509ce07c8d0084e303e467f426d81f233f20fec1fd19ed09ae0fe8cf484d307f4679426583fa33c2130c1fd19dd08061008cd884bb080466b424f84023352126c20119a5092e1008cd08493089c63f4247844e31f2122c22718f5090e1138c78848303dc62e42218442313211fc2211895088e1118c3e8457088c61e41ff985e08ac0ff8c20847b08ac60e423b961621b211ccb0b0e1508de585862e846b2c1c30e4119960a0462119c2ff10962c72118c963126108be586804701a508b636286c7165908a6707886b1c2108966f680011bdd06ae0d58b12843f020403d4209934a269c0e54201999a075c66741fd99d633b409bcb13026e2c543838b1e83f7336c5a98cdc83f3341c68481f182d62c4a07cccf903ce33ea005c00b195232e2005c22d01f2089c640820718e60894631822118a607ec0fc81fd040208240f8800b1f8e3f145f1400b80162fc20f8c1f117fd08261048c088403080460b41fd83fa309a0fcc1f9186d07ee10f8c4481f3089c10380f70442088c6498c95190a31fc6378c7118ce317c6268c3f045207fc0fd8c1f1842306c60780f9181908a66178229185508b664c8ca6845708ac60581d3181908ae0fd8c0e84531abc587422798ea076463b420781ee089463040f7844e08a410381ff03f630c46198c2b183e308460d8c0f01ee3032114c2231881089e1108c4e844b0894111821f188508961108c50844730e40018c3a8443311c0ea8c48843f07e41038c3483f307f40fc8c2483fb08040fe8c14840308241008c068413082410f8fc51f862f8210fc00b17dd08260f88bfc840f07e40ff8c2283f307f40fc8c1283fb08040fe8c04840308041038fc31f822f7a103c00b17d908060f88bfa83ff07e40fd8c1083f307f40fc8c0283fb07f40ff8fc11f7e2f720ffc00b17d507f60f88bf883f707e460081fb03fa3ef47dd8bd883fb002c5f341fb83e22fd20fcc1f903f63efc7de8bda83f7002c5f441f997ee07c65848bf280172c145f2400980122e6400541ef80122e5c00541ed80122e5400541eb80122e4c00541e980122e1c005400780122dd40054005800a2cf400341e7800a2cec00341d9800a2ce40034003800a2cdc003400180022cd400141d780022ccc00141d580022cc400141d380022cbc00141d196162c1c59441cf96122c1459341cb960e2c2c59241c9960a2c2459141c780162c0c00441c380162c0400441b780162bf400441ad95da002a0d2cae50015061e571800a830b299c005418392fa002a0c0c883000d05fe43f800682fb21f4003417b90f6001a0bcc879000d05de43a800682eb20e4001416f906e000a0b6c83300050586391800682b71c8400341578e3e001a0a9c719000d053638b800682971c4c00341498dba000a0a3c6db0005051636c800282871b5c00141418d2a001a09fc693000d04f6347800682771a2400341398caa000a09ac651000504ce325800682631924003412d8c8e001a095c645000d049e321800682471904003411d8c7e001a084c63d000d03fe309800281f7183400140f98c12000a07bc607000503d60038605000903ce0038603000903c60038601000903be00385ff0009033e00385fd0009033600385fb0009032e00185f90001031e00185f70001031600185f5000102fe00185f3000102f600185f1000102e600185ef000102c62d88008815f16ac00440ad881e0022055c32d000902a61958004814f0ca400240a5864a0012051c323000902861908004813f0c7c002409b8636001204cc2e70001025e1728000812b0b84000409185be0002047c2dd000101e616d800080ef0b4c004407582960012039c147000901c60a2800480df050c002406d82820012034c13d0009019e09c800480cb03dc000406381ea0002030c0f30001017e058800480bb02bc002405b815a001202cc0ab0009015e054800480ab029c002405381460012024c0a1000900ce04f80048063019c002402f80ca0012016c05f000900ae02d8004805300cc000402780620002012c02b0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x38a213cc3e11c6d09ce13982790452386213cc3ef1c4d09ce1f08e3484e309c413982291c2d09ce1f78e2484e30f84719426984d209c41148e1484e30fbc711426987c238c2112c22504d2103c6ee426987e237aa132c27d04ca103c6ed426587e237a2126c27b049a103c6ec424d87e2379a121c2790486103c6eb424387e2379211fc23f04e6088c6718268847f07e4687423d847a09c4132824d19c108f60fc8d0c8457090c1dd83c9047e08ac11e83f289cf011c58644e19dba3b6c2708edb07fe3b72270c9471635106e4bb8b0e80f7075403f807a81fb075c20e810701f90ba600082f108360ba226cc1d702c604bc07e44d5959a2c52142c933174e24ea0c9cb1706362d841424191962206445a7819289a72c842b38b6f0ac102ce0ec80b289a3159459044cd8aba2c82265c567164112062408b1e898f1edc58a44c58f662c52261c7b5162913063d88b1487a70f4c58d44bd800220ea0f5c1eb14e512ee4db8b1c862722e458c41ef83de174a06bc0d7161908e609b823881270c4c584809289730004174446b88d62c7220ac1d701f90f461e88b1a87ab0f5458d43d787ae2c6a1edc3db16350f660f4841483a70f6458d40d181a22c3206dc0db1619034e0698b0c81ab035458640d981b22c3201ac1d3006906c60d88b12865f0014197447388e62c72236c46d163911c62388b1c8907120c58f448b89162c7a244c489163d121e2438b1e896f07ac2934197832e2c4225ac191162101ae001806a831b06345884195832a2c4216ac1d70dc1001e00382d4896726e458e44b193762c72255c749162112a63a18b10893f1d2c58844858e8a2c4223fc9bd163911f60f78af2870f0e1c58c437d86fa2c62004c00915f511ee5408b2088f326cc58e447795122c82237ca85164111a65418b2088bb157c590445b850a2c5a143c287162d0a0e1418b1688b31ae4587445783aa195a228c6b3161d113e35d8b0e86e31ad4587424f8d6e2c3a122cb1d148e0dc41a84223849e09146628c99161e32a46578c9d0446320c3508c84848b32a4122444b9d660cb475a418f831e2c42224c75d0551111e4988bc7126d111601881ce87e70fcc6164245848a32ca171c2e31f19110e1718f8a87930f2462c43bb877631a221fca4f1459086e10b8b55043510f67b38a571ed110c6088807504310e4673183911cc910966c787c31b21108e75989191d6910866c787c71b21104e4b38b0e88230d74051835e881f374c1138dd0881b398c4628e6488171ebc58a440786ca2d041b044058c5a2c3a0d9c1b316250fd61558936873324544888b2c87072c7417b849308dd0b2658680db1682035a140cb150d020b220aac50f02aa136a123c7290e62072a120cae90c3d089e58a8825161d081e58b829b0635080658b829b050207d60fa81f3039107f61f38919163507ee1c18b18822f121458f411583a6185207cc115022e2c4207bcb150e061ef43d940bb9cc60e64732400b83f60fd407c81fd044233a410082470482002c07b8207044e33246658c99080a320c65d8c5501762c32202cc5d18e210146428cbd18ce1a9c587440598fe31b463e8c91194632a465a42418482323464c8ca0848f32641238ca3196e002c66543f583f2344a0fdcd271a4a0fd468a81fb1a2d0fd61108ce504d609d412ec1f91a21088612e83f5048a32dc110824719490fd66638245195232ca122c22119323282111c1ff191108860ff8241191d07fe12283f5080a088411183f303fd10161e48c5a87eb0eec63543f387e62c3c614862d18550fce58c8b131856014461443f19bbe001c6f043ef9c3a001470f43e19c56229471643cd9dda25a4775439d879a0e7458e8f5d14923d7a1e6cb111eba13e47af439d9eba13cc7af42e385c63e241b88f8685c72c741718f89073a3e1a171c2e316410f2e7d481ef1f5509267d880091f65091e1208c9104920eec1038c6e8483091c1e583c904810f2e1dd8c6c87933154586808d18ad07e60fc8b1684530f247088e0f04520c5458f43c99632383c4348e10878f021458643c5825206e40d943bd96420b7454043bb98ca0c4c63343b99cba39c47398e631cca395c5c18e4c853336ec14c8dbc876b2a2459043b383a207640e743b196422a6c3b58a8682ef2c740bd817713650ebe5168bcd144d0e9e51d8a2a874b3cf424e8f3e827f2c744dc8bbf137504ee587813b027e1ad21d1c3a9073e073a1d0ca8116410e762bd839b86e22c721c2c56316410e065908ac913322a021bfc9911326072a1bbc747162107c60f88b1686e32a742bf8b2086df226444f81ca86db124c24a81ce86d702d405b81c886d310ec21c81c886cf2c641c38977161d0d6646588cd03a10d4e58d88f1177e23ca1a8c9b516390d3604580d286973cf44f98f3e8693249c49481d0842b08545a3821886872c7424a810f08e10d060a88282867f122c5ac8484867b3a2446a8e8a86771d6c3ab8b2c86731d643af8b2c85c73e1c7c482e315422c6a196c925123e0742195c99d1336072a194c38116310c9e6a18d58864b2e7435e4323921a2e84483432191ea2c6a18fc90d1746242a18ec85d12150c6e1408b1686333dc40f58f72862f259c15e43138d062c3a186ce851d350c2677c81e91df50c0e7c98302860f2e142b243058f722c520f6c1ed1f390c0e0f68f9a85cf)) (q (ReplayFast.packedGroup 6 0x18542a284ff079a19160f6864389fa0c0c31c46418af2077c10a440b89822ed4205463f947e177a31ec9f3094e2c7a31dca39145d18de58e8a990a0b210c1a8400b887a141431d8d290bb218dc005463b847e002a2ecc5fb1a29139e78384371e1110f666d80f919b90a2e21e8b1f0bb22c4a115c22b09ce0a2a31ccfa7049118de11182208c6b1a6433d84568c67012401980d682bf057c283c50709b50f0e2838480877f044c0c7404b87860efc0694037809600dc01a4401940a280c0e843f787ee1004595463182d205ac513462f87fe0a12316cb0f0c4f1a6434e81ca8587072c1958705058518964c78a8a8c472b3456e84ca8b9b2c440e582470dd204b2098c12302620dc208ec459023a11420bdc17b0b9918865908acd08dd142628484da8c3f0c4425c461d8d821afc59640078f86001a1c9c393039d186656686178d02240a30acf471e920b947958f308c271bd44df45ed811617b20e6cd3d039a34fa308cd8f0f963642307cd490c1b34ac1f841ff993207fa305c45f09111826043859a8c0f34ac11f8b131a9635342fd8d331a2a088a302ce6d0c07390472b46019a7a1d5469f45ff9e7a281479f45fd81ae00b406945fb9a7a070469f414182822c522fcc2a906460af442d867703a1045e58f811716fa12222fbc9170cee24222facf1f1e6117ce3e681d084370214129821a8be3360c2f7cd651ad917b608982128b6b091c2da45eb9b1e1f346c843499d660d2475a45e981ca073a0a6c4c3029a102a28cc5191625179e0ed81dd0391050633c89090282130a2ebc4910bad0a4614f8291165516d637182d481d32c543de85b481c732f465d80e301d2073a2f2ce970bc73aac76043779bf608cc6fe412b825604241b842a196220ddc1508b168bc30aa4484412d890a04b424f45df848e289a1bbcba906ed17767918f351e8d176e0fe81ce8bb33d9c28c8f688baf123c59545d590ba21044c884bc8ba71efc0e845cb8b962c7a2e8cd6d1b05173e3ae84a8854312a425582a103e20a0a2e6c18112150b5e5878681121205e416b84588b97123c28184888b930aa40e888571219171e0b08153098d171659081df0b5315f422e4591962e0a4415b8282873716441cd42fd8b522c52119c23305fa2c6a2deca51146628ba2dac703098d16ce58884b516a2065a076cb110822166c25a40eb81da03ac595443793522c8421b899f163d16c608285af825e10522d6c35f16f20d8a0bfc4b102fe0d422d5c841097916a633a87bf060a2ebc26145a593de27c40e8434d961a0a9c1a645a3964215f40f2838481072c6c2be808307a5167e58682a700fe034a2cec435086607220c6cb1109e2044c0c68b5d031d166e0dc81bd039d166604583d28b2b0bec2c7c4f106b915a62bb8568867f0cfc58f458b96220a9c082818e8b1326544cb81ca8b0f26542c2c85d0979160e451893087ff251c1ff8b1a81b72c3406d8b4901a915fe58680e30af7021c06b456b9e363cca13ccf0d1dc209e22b3ceb91d9915967478ea88ac73a3c75145619cd239f22afce3d1ca509a671e8e588487090c134455d9b2a36aa2accd951b610ea61d48d7e8aaf35a46bf45559ad23612136c26d1ab107e60fc8d34881f346c69a43f383f234ba1f8cd1b1a5d0fbe1f0840f1b590f861d983f31b2d0ece1d483f11b010ea61d483ef1ad50ea613683e11ab509b6130826d1a8909860fc82611a61087e0ea8013052e087a0fcc24b03f234721cfc3a9118e23241cf83b28aa725e431c454795be2832204cae914110f2e574892c873b2ba4427431995d2254204ec409013908f62e585a283ff07fc657823d0796330a125c1ff04960e7465842e386320b8a27fc31909fd13ee27d84fe8a8b3cec7a6453f9e723d3229ecf3b1e9514ee79c8f4a8a733c5479445379e2a3c9a29aced704f914be7588ec68a5b3abc763452b9d623b12294ceaf1d89149e7428e9c8a4b3a1c74e45239cbe39d2290ce611ce9147e7308e768a3708a472442259b6e089228acdb9044913de6dc84f68a2736346d045119b163682286cd8d1b45142e6b08d748017002c6a845058016353a0ffc50503fe322a282cc87193d09267d0824884eb3e7c124426b9f423e9212ecf9f1f4908861108d38847f088469b400b8442002c69d4223847e347a110c50504ba09d413582230442339a282c23f1a45140611f8d2084933e8c12441ed9f2a07b2171cf8505c513fe7c182e288873e0422144fd9efe110a18ccf5b063113ee7ac831887933d5c1e443cd9eaa0f221ddcf51077509f6774827c84f73b9c13d43099dca0c241e68ef286130c2478042299c1608a2139ce0904e509c6702827084d3380413442259b9a089227bcdcf044909966e5826489db3724132424d9b8a0932121cdc10485103e6c983f39afa0fc66b383ef9aae0f866a0826d9a5a09860fc8d188497330411e41f9879607e4136826119be32fc12541f983f2342a1e5ccad073b321c64d422b983608aa145cc1904550926145824907963eba124c2491f6d0a2e145839d07963eb21cec2491f690c6618c8f6f073a3d9218cc3191ef10f261e48f6d073a3d8a1e4c3191eed0eee1dd8f6b073a3d821ddc3191ee909f613e83cd1ded09f61848f0484f709ec1e68ef484f70c24781427984f20f34778427986123bfa114c27904f608a470d427b87de) (q (ReplayFast.packedGroup 6 0x32642918e5b0cae0c342aa85291b320eec6d78537049a09c472082988a4b09641298b2a889327fc79f405b9a7a0ce469f405980b2017c10b405580aa016c10b421b843624dc4b38b0e84372c5c10d82951619086e2a785310ace369c1e381131a2a085c02f8d790826086a13ccd3d1a7e1804224421b9d66092c74484471c723214498889b0436170c58b421b9e9e2c5c7648e7904ca35942a78d5319322c34273843d1abe35c46c38223081e183c6ae8d6d0d6636cc27682731c8a142c3338511044a08fc6c18d991b5e09341388e411cba147c186864b1d063a5c29583bb16320e447278e571cda3a047498ead1d823b4c13d86830a720f1c2b585411f1e15447be85310b7216fc14a8217043609646548e9f0cae09e42ab855d0485092e1258f4f0b862c5a125c2651932092a27bc8e111ca0d421dcc15b03a10a6678b8b191c9e192c1c88e571d0639b474b8e811d563a4c7608ea71da63af413d8ed10d060c2479186850a89099614c8b168497111c71c8d650a9e354c642856b049610f46af8d711b0e088c207860f1aba35b43598db30cce360c6cc8daf04ca09cc722850b0a2213dc11f824d04e2390472e851f0c720ee47458b0d07823a7c1d583ad126222941ff85671cf215047c78ec90aa23df465486570aae157412182691ce63a0c29285290776226c71c8b191c9e0e442af8e6d0ac23a0474a8e991d5a3a9c7608ebd1da63b4413d83090d061a1429c8f250a8a18540858f1f03923c6401d846106b918e675983ed1d6915ae010801f01c62c321dcce9f088e38e41118c850cce359473c854f1aa63b24125843d081e183c6af8d5d1ae235b46c386b31b0636cc6cc84ed1b5e09cc1268e4504e2390472e83b9126215ac44d8e4e8ad73b24223854f07560eb449888a50ace15042a88f7d0ad60e4444d8b188ad738e43338d651aa6088c642824b081e183c6ae8d6d1b0636646d7824d04e2390472b8e9f1cf210f46af8d711b0e1acc6d984ed04e639142858511044a08fc72e851f061a14a41dd853907fe3e3c7368e811d263a9c75e8ed106121a14792854502160bec30a81c91e3e3c64230835d00762c322a2cb1d1e2e3c7c79b854509f607b431c830309fa197c1e645678a9e14c410c8b17052a2c322b1c89b12da24c21cbc37f108612f21cace631706399213ccb191c9e157c7378e811d263a9c75e8ed106121a14792856b04f2159c2b185611cc639941ca839716550d5e1ff8e3912860d5c1e846438c020e7a2b5cf211e6e18542a28f1709f615ac0f68f49079a190a0cacb11032e2d0c0ca46d18396228449846cf8b463214273415d82b205740e446cd8bae0384073836c814f029c0e742198426015c10c46c7962a35e42128d831b3117761e686830bb91b167a383cc87731a0c13d8ed31d823aac74b8e830772192a1e2c3c516251b060de81988d7f2b3458a46bd8412228425e46bb961a011415380d08143120405084888d732c5408e814d05ad10866c78d9108421f3c59646b787561ad617783310c3d1ace6cf8d791b0509fe1438b4d04fd1ac64b384468c2318442f581d08d5f128c595431596220a6c25a42d9862a0b621b0c36116ee0d7a349c497095a2c7c0e789f90d251ab63418f228d472ddc1eb44a5894a27cc58f45af96360be4351416582ca16ba355c3ff12860f5a354c0f908f11a9e4b189028d4b2b3454546a396360f6c5a483d48d430ffc499469b8d362c72046c08d16191a7e2008003039d1a6e25d8bab08fd1a5e022818e8d2b042c109469380060742348c86309791a3e082868d854e084a2d5c88d0b551a2e431886509151a2602081ce8d0f0ffc4a183d28c0f223425e45a38d422c3a29ace4d163239b4737840d1c72157a28dc04509d60d72265c0d300aa0352202c18f00da12d2127cb0f049e2e7c227406f842601bc10b412585ea0d92080c101024a1052028c051080a2c6201ecb11022600f40ae818e85c32c8456582e088772c84265843b0a360da2265cb210afa134426581e3052d146e14b85a2862b21a418a8b1889cf32a40ff4245963a210412244e18afa0f4a21ec43d0c0d0eee270853484f3139c270827885170a2c1dd430989c20c22280c43d0a01090e1bb824284e30ddc138427386ee09ca11fc3770a3508ae21e823e844710f411141f9845610f40fc4221887a08821d4c43d04560ea21d9c43d04560eca1f9c22b087a0fca1f7c43d04560fba1f0c22b087a0f846d5426d887a08ac1364261887a08ac130424b887a08ac12541ff887a08ac0ff450b8016142a27dc28b09f50b8e14582e289ff0a2c27f43c985160f221e6c28b079914e627385388a6f139c29b427b89c209ea13ec4e11db209f2342c4e71e211a0e2738f128cf71a644984675963a073c1b682f908d905ce0b18167039105c60b88173039119be32983d9165519b605281ce831b2c4402282a703190e7e731839f1cc919ae01d80d28cd300ec2d646679b1e096c6c84665871e01041b146639636022c2c683d08cc32c5c14a81928cbf3d1c7a4834b1e5a3cc232dcf3d08023cfa32bc22b087a34ac1364655931e11da329c38b071a2caa328c28f061e0e1a06ccb0d01aa2d1c06c464d82261932327cb0d008a0ff41a645ed8b1a17b2326c04509e20662325cb19072239c2324cd3d0bf61d645884647872239b230ac28b1e6e) (ReplayFast.packedGroup 6 0xc8e4b985c8851b216c1914287856e0a341434763844e09fa3b0c89b12da24e2302ce4f163238e41c886048b0b210c2c246479c9e2c647218e570c8d00264ba80088e672c74423873284af363c12b8d908ebb259c49e475b820a105239dc1d903a11c9e46381d08d67219c4b9868115ae240a27ec4fd0605195e39d87270cad158673c85608a4f39e4293430d9cf20c320fcc72703f10ea6393873b07510ece393873b07650fce39383f287df1c9c39d83ee87c31c9c39d83e084db1c9c39d826c84c31c9c13041ff8e4e07fa193c73b064d142e39d850a80171cec0058d611aed07b635981ec86071acc18147599cf23a023abc73b1abd1d4e39d8d5c8ea339e47414475822615e423a4325864a11622e9c7bd0ba51d3e089857908d5191635984ff0c891d3637e81d908011d2e02280d0897703e425d8bd10d511d266cd8d650aad1c063a38700896b13cc25a469789e628ec34b8b108e8f2a640458b1a8e8b1bf424145598ab20932083cb11008a041a3a1cb7f06b5041e5888107031f13c40c7474182161c1a053c3310b5900c602e8031014d0c8642483208e7f13c41ad473d9c9a0e5472746b39f1e19c47c8425b9b121aca12bc25b04ae073a39dcd531aaa07860f08b168e6f1ab479a4735912e22740e54733963a27bc23f472f8aba090a239cb1d05f615dc239472d85f60d92395c4bd0395139e27387279906168c642472592860a12391c6931cb5177636785dc8e430a3c129865286432c6c4a183208e3f1a0448744d98b3a13621c1cb1d05ee0e0c5aa84728747398c1d18e648e3b09346cc8dae8e37156c2a8831a8e33189c2b1451d8e3211ea126c51d0499090e28e824289db147427645158a3a1452112c51d04491c665dc84768e2f0e6c23b471587fe226c142471387fa2c6a304ca55145d15ce1ed83d705ea18222b6c56d0ae606ea387c57303dd00fe586803f01b51c2e4c9854e8e132c74088849508e117be6ce86b3084a17ba383c58d04251c061cd8a9b04251bf6252863d039d1bee69e875d1a7d1be673188c91cc91a7e31e869e877304b41dc849e8def15d40f7442f8c4e1ac21c9cf3d1e7e27ec21740bb9cc6399405d83928b9317dc2e446f3800a074234fc4a50d3d152602a861487870f0c58f44f985260862048c09116290b1645186f2813322444a182848123024456683ab1636000404c82c505ba177c3798b0e858b2a2c27c88a3041219fc22b8b0f12ce0b1449b44f98d6e2c3a1acce6306b23992162c8d30acd02662ad85510b462c343308b12812315242a883ab1636024404c80010dee2c3c2d18a790d021a7434c84f903962c3458c82c50dde089c14046f787562c6c58789670d0224dc468856685ab1c1416a46f38d3a1ada377c1370e0a2c4c58f851709011b0e44d823089f3258c44d856711a224ea279c4f309f22c7451d8b108a732c844c785388a3b36f41578dba844308846958d32885f3cf42178f3e8a33147428c8b1914aa2c7a0a4c6c30d92074209cc1390292072a376cb0d052a132a2d4c681023906fe59082970b5106ee0df81bb16551ba65178bb314491b9e0fa82c308291b962d189308987089c26146e3962e0a541b5831a8dc3022c10946b792ce24c2341cd8f04ae36422efc8a111460b7229cca99077514de51d85de8a1b14346c38d78889f23dc498418786a2061c25943bb964211a45de84768267042c26c41278266049c227437787760dda13ec27d06ed09c613e8536849b0934138422b8456352a110c2211a990dde341853884e71a0c792422984e60ddc1148e4a8d5f09cc723469384e6391213dced504f5147628e8b128ce32b7458a42af855e2c3230fc0150c3d0e5e06383968a4b031c2924599963616342cc46558caa2c82326c2a70c99175644785d48b63053c2d8421f801a087a133c0cb04cd10ce21986b6874b3cf479f83a50d5d10be257869284ff09fc58b4165885e059232cc7690cb219c422b46df84662c1c42646498c9234fa207c501081d1b7611382828af715ec586440b88162c5236dc8a31142072a36ccac908ed1b5e59085c308b91b5654c8b208da710ac58f46cf9da609ea01ac04f00691aee27a81ee8d0b2c84451865f841211ea30fc59d0c3d18863108b208c73263c54c84768c432a7c307c76b0c41159e56689088a9f1bb416a453193322c82292c0bf10c60e5a14ccad705322c7a214c2090851144e0ef843c88532a7c214443d852a085a214c76b0d490f1e13381ca8587109c21481c885332b7456684d308322c82133c0c5017a1d9c1614265877614da0c4c189126e259c587424b86962c7a0c4c54f0a62159c0c48b11169e01541ff83c70d7506260c4889b12c624c20c4c1891262259c587421b8c72108c58d4189962e153c298818900aa0a54586405180a22c4a0c4c54f0a62150458b85c31122369c71c88a51e9e16fc2dc821b190a159c33382651aa635942858e791f1e3b242a88f7d0cbe099c36780590a0210f47598d5f1ae2144c112823f161e092c58c818b0312259c49b83ff078e0d7c10b838d07161492125cd15081e183c6ae8d6d195236243598db31af213b41398967126e092c58d8e891d3e0a6232fcb170c2a0a5458640338066014c10b4615961a021416445459d7a0c263428ed106110a667278b191e2e15ac33382651aca250c71c83911c8a)))) (q (q (ReplayFast.packedGroup 6 0xfc2bd836c8b6b1bfc2da482585e611b2410c81908b1207e52a89850dd120764cc8366805706cc01581aa903725b4498480f901e28a240bca3b008a2c42396c4df0e590ba618882e886cf295444d86e885a32c6420d8367168a0b42370c2950afa077c370481583be15f403747fd92121ff448347b1871e1ec2158c2b1159a1332348c8410d2118d63c186348f472c7c3d181ce85972c740e782f70595204e020806a8e931d24126480792c60c7a15fc967057d015e02b88069023170c58b480f97aa289a3f7cb1d11461b6c1bf87ee901b022402c83dc9013251c3a546a38db60a121a0cb1705360d0201ac17300690f5658d86a307a9201e58d805f0d46201a306c501162634ac699860c8bdf35b458a8d890bdd1d2e586829b0e95201e02f805707a9201617d83dc81db2c445868045099603b23a4c4e70a0234cc3d487488fc328ec51342439af6090a16ac07f05a907364b387e0838b34f469f8b13039a0712401cb1703ba1982400c1e10cc10efe1df8b108fff2c842e185c482bf13940af468385b212022f0c683097105360a685e08f470db4187848a8d1b044424a846c85ab044c34642b5856a0b522e9c1790ba51bde08887a284ab2c7451d898504a91bc618685288b6f16dc37b425187120e3c12845c7823a0b5a0b0c1610fae171a12acb1d0de227c409f425184aa09423fec2d906cd1b2e65e86cb19750a36154828d03a10406080830f039d1cce3408b1485ff2c742d284b10e660bfa124cb21153209220e2c1c5039d0ca602683288ff728ec4c783508c73038407381ce893b128c24e8b2a89b318e4590412180e20842081c1030242136212cc96d0e6a24c212ac25904aa073a2d8c1e30b61183630685d90f5111262248f3c89572c7437889f1096504c634082a910b62b5c48740a381462c72095c12b026212aa051c6f10fee11e204dc09b014607ea3fcc2d903f51fde0a9816109811fd633e89028fe7014422845e58d2617923f8c4e502a91bde27186f68c1b103c30687528fdf1bac1a847ed963e04a424a81168fd7257c1fa47e99b3213b23cfc55709ce1e7a3e3c3cd1d263d1c75387c68f9f1a4c3e745e59cb617923f3c059039d1f9673885268fc71cbc2128750875313cc1a843598ea20ea41ac440d881a38e21acc4250e5d0c5618a8b1080fb01f416440bb817607641ac47e18d0224223d7cb191c9e0e443d743bf854e0efa3efc5e70dc51e2e720878a849316241dd41ed83da09223eec9091782241a3edc101039d09ee75e827a8fb31abc72d45e59ce217923ebcba3060909d61cd8a9908b9097612e82748d8f1b1c12647d5997a052465d47d3971a11722c2c9910b091f460ff83f08f9f396c35dce710ead15d62ba84030d751f362be808b042d18a658781490ba618a41b847c9997a03ac65d47718b261dc23e3cebd1e6a0c2413947c59d5a3b02004cad500111d466b28d7904851c8648b890a84a31c8412886528dcf021410e46bd9e7a1a7c79f4625959a1892151c43305460722352c5df0d4915ce1b58b0c8a2b2c6c1fe857289b3005c00986e6872f07cc00984d8817f02fc1cb441d817e031c35e4133883a076c09942298a2a08a2112c225045108fe28a823e84d7089411f41ed83da09aa12ec1ed04b9149e3a885268f871d4474c47578ea23a5a115c22b0ead0886110875689db36d427647539a921d4a3dfc7bf16411f064b38b0e8c3f02fc1cb44bb8022187a11dc4bb1639046607c8118846f014411b413985b208ea07fc0ff02711efe2be829709a507960f285b380fe084a25cccbd197616cc07143e19d823a7c755430b861612e2121c3e1048512b62568f3c8c8b3df43224105820a2c422accd990ab11eee74f8ea68f732c7451c884906a11ede4a18967126d0c9e19385548f6b251c1fe83528edb03c43b647859286224449d475992ce189c49b4525914214922f2c7510bca1b3a0acce6f0eb1041e588829b02b2041a302c6050f091e8665e8cbb0f42038a3d9c93f12ba24ea074c2fd01d207422aec55d048516ce0028148832f16cc0cb80f906a11ec6021873e8e4f09cc79a455d8886157237cce631cca1be4393479f9a2e2c445898d2b0bf61e7a29acb1706d6081a1cac759072a14d23d7ce570f491eb64a188911265063e5888045031d039607286cc8f5736cc27646fd9e7a1bf479f447588320db423a47a99a8e1d4a3d3ca2917a22892092c3890249197632e87988f4b39b43ac4315808a0c523d1c085051d1e860f381488f3f0fc4193479b83c607940e447998ed218d23cbc665039d0cbe1c4832e895b12b479f4105820a06523cac3271add110e19385568607110c18147939c86395a3c5ce571d4e1e1e73687858eb23a4a323c6470eb10656588829302a20652308c257000a18423a4cd6f0e9100f6588829300791de63568f7d0ef11d266bc86c71b061d223bfcea70a891df654c8a8a849b36bc126477b839e0a3c19747799e6a3d1c322c3cd0c891dde4c2863a8eeb18143ac474f86ca2d0c1b1446b963a15e408984f1058611aa1f7c3ef048512be58e84f10e9d12b625684af039d1dce79e874d1e7d17a606f85e88def0ab420186f68e9f1d3c58e47718ade13422b0c55f0ac11dbe2d18563161d03ee07d832a88fb203423e47678ece1da40e5476d819a0aa43b2c677062d172606180c106b9) (ReplayFast.packedGroup 6 0x2c5a441ce8911ca3a2a440c035039121d61c4887487f30fe4265487f928e0a123a2c9c90e89103e20787531a560fc2439c68110e50d0e1a182ca90fb0c9c126847086130c2441c8ebc8fe71ea42ec81fe885b110c2ec8556878710b418883c28e4319dc390441388261fca439c973120521861f8844290b3258c49844719af2110a197c67d161d0bde17b832e88db11c45bc846c908b360c3f441ff83fe1d4c69587d08e0f139c3ca87071a291cae285872a8f87002c32b850d10ee21f20fcc87903f11d5e73987568d5f39cc3e145279ce6149a28fc6af0a3d20ee3578e5c8d271a4c28f48358d263972276cd9b09d909366cd824c845708ac6b84221844235c232bc2211ae5002e110800a8aab195c2aa45578cae155a273c6571add103e273840e8a03139c28041ff83fe103a3bbc777039520be42c8b208ffb20bc58d47dd8e6a20ea2dac7dd0ff914862908b20866b03d441a4035866a00d215ac0cb0b69053e3c082b481fb053c07e4325864a2c3a28ec51d16410fee0088860853b0fec14e47f592ce1fd2007c00f108905860b08b148207058c0814691911a1a42306cd2b0456139c3068d7310e6369c11287ab10ed1cae286872a90fb1eac112472b8e56089243dca3f1122289a43cc1ff0a0121de58a8d79084a1cea43ac2f7080d21ce0058d730a19043e278810e90e30a141ff859e84d7139c28082210016369c135850d0c1a35ca1d9c021004600743388ad70f4503f609780fc853f010414f42438766090a3f1c85303911a3e045857d03c7078c34742438fc6090a436c015001a1e6c16a443f946a10fa10ac075042920964128b1c8b8b2c8414b85c490d7011c022848490d31a044b3890290cb3cf479f8a03094a192c58887078bf62c4a1cac7af072a1e922afc08b0e0d05663d281590e7a157a3c6c78d1635218e3978713905a1bec3084031806219a22cccb1b07fa1662366c7130d99218658e801505e211aa1d3c985074d1c7e56b871e83d727ac0f5485f87ca0f7c0dd466b961a022c1fe82950cd52146199816910a1216656682dd08f51afe35f83a08f971f2c58a48579c9e2c641c885228f3b0bdc0e746478c8e3a4a304c89b0c111e361fe885280f7179c03d472b8bde1eaa38bc88f0d211c3e4b6867a8d4f218c39544f590ce1a9a14ec29d0b7213d4387408396360eb404145b1886a16c2290c5790832134228fc51f0a421cf472d43f189ce0fc223fcd330f51104623f8b1c835b1e343ce8456834b06b40c181a51659085e04582170f9a1c5a14fc0d508220a7a42ac89b0db62c640eb8433039120f64b1885d1205141e19985068eef215441e872a8e77361c6ce46d986fe1f820caca3903290b8e1718b1c8d530da42ba464b8df61cea297c8910eed0c0e45086e485c703e43548bd30965065640b84f303290a2e36c8b20812f393c3578e5b0a3e192c18687571d5614bc132853b1d821b3c3568f351e8e0f34171825d06060a2c7a18f311e3e0c2475e80971d4d06ae0d58b128eab1a044b381788e87259c30b4651962604bc0d5c51703550ca6341890a832b1d0c42b410d83821d5458840b396320a3c28b83290ca10226147830f03f5007e011801f162204342cd819480af2c6c02c808900ae02ca423c389108d215e279881706b9214e58d808b0afa1b3223fc47f175a12ca04bce41012d203e4488a39101d11a62348b20812f1ebc7494027812e009c0e4418f9622044c0c7450789be141a02fc05f07a116561fe80450b29214626f850f09b5160658d858107d20f420d7cb13037a06ba176c2ed06151b063388acd09a10a3656b828c8087010c360484f8af21a52426c7030b8d212e4a3835c822b228c08a484987fe0a120bac1750509211e17a8362908b042c00b879b0af208622c5c58b16211d8e3b1840a907f2b5c58a4035816e00ec01a41b5962606cc5a281b4857f1a0456b82be8f5b158c3d68e4f1c721c8a39dc6010e760712222ca270cf6082214fc4cb088a16b20f7c29f03dd20ee0e5885d0e5511a64c784689073112c00185da906f258c3c248358552215c40348338ce22b34183483181162052234ca9b08d106e61048b20821f06e40878198905f0be40fec1fd07a105fe58e86f5147605fa3e9cb0d052a035a399cb1505ba2b3435c46518ca2073a228cb0f044e1ccc22846d995921b645dc847a8e03022c10987010afa11da1d8cb21131e0ec23becacd0ef9161644c8584870b2c843e983848efb263c3be45ed854e17b2346cb1d0e122de434647f181e603c43ea8b0e8faf17ac58a422b845634f411082231a2e34545b28d3e8e932c6c58683fd129d168658f8b1515b6168211acb0d008e08d22dac0c50b6900d60088034856b02f415a426d84da1d22348c9890d2105860a981608d1b1a3458e4103801e040a2bac3330fe10ab615685748ee31dc4590432186422c6a266c51914bd0c1e590830709990ba619882e8898f2c543eb84c68013208c0044397801e0e5a2edc5db1d651b6636c8b20905b007400c81c49057008c00f81c48b1701142c5482987362a6c3a3868e85c32c8416e82e08d9b1b3458d461795ae185a413caa515562cb23decbd308f50bfe51d82fe807f039401f46ff84660f4a2edceb50436176a2cccb1b05f61662366c2ef07a506be02681ae8c531ef431440e58d9a039406f836c807f)) (q (ReplayFast.packedGroup 6 0x99446686cf0bc622fc35d86c7004612121c1c3830f4112163d08312817b2c3c08a8b19193223c432e889b0d02108c65489731d3e369c58b816902d605440b181671e9e227c68a81ff017a3c6476488370d8612d449d8e390d3a2514135842907321b2c18988950f56103442c82971d120c342948265119a1b3c2f188bf0d8d0e665968399090902f658b8169161e197444d858511da02f438c45cd83be2c5a242cac3039911ce14b880a874b2c7427880450536106414e80db01ca11ca18ec83311aa073211acf2d163e3a7c27385e30d9e09f47498ea7112d045658a8b19161e120c08a8b0f163225cc44d85a31261045608a8b11008a2c5c14d8b1b07fa022c06942318dfa039c1d241159632226c5878973022a168c4984115963e045458e8b17163608c41d681330cd607ca118c599163908be2e682350909045658c876f04622c5c2e18b19161e226c4038b6f163e1a0458d83fd12e604541178295162d08be14188ef0db20dfc39482470fba000418e8233037a022c2be866b0572020c2a583d10bfa072402e83e70fb5045644d83fd162e05ac13186d90d3a18ac08a808b045d08c658c82310ba623cc0c942318b46226c11848f3852a2c5a2e9c1df162d130e2e984c291e3296400448ef92e61a74315845091db1614475c2470db123a6162820890b32c7478c84231d3e202c744830d0a52099446686cf0bc622fc363480b91aa15dc14c8908900f1a6442c47a7858a10a224fc461080d0b1e5888a3b0dea258c44d893b0f4e227c4a28a591166201c1cc880b058e127a46cc577052e0e1244bc1a90a8a3c5c39382e5112d232e17288d88c8b1b6c29b43e59d4e1e8c36787370a7e129c32241a99d3e3cb475387a30d9e1cdc29f84a71195069e0d381a909010f7e1ef83e51655160658d82fb07fa16020facb1b162e00d421988a703e9225e29d88de894f3cb458f8f471e923cf479f85ff1e62129c44b48cd9e322c7458f8f2d05ca2332402c57710090d0e58e84f1068523863ba88e0915300d458d82971151229e0b18035163610cc14b88a702e5120e433848291cf176423f48e58dfe07b2470ce930b5d232e3a288ca91331bfc12e45af8a5a3a9c13287a30b5d1de658d83fd1131040e081888086b701041c7835a819f3a9c067878683f307fc2ec81f88bbb1c8c29d86bb0bb916be29d86cf0ef10b9e24381290b5d021e58d808707da0b9a2d7c1cf07ce16ba46fc7451e8e232e465825c91b31b1437f48cd8d5a1de2465c3cd0dfd17763a285e303da177437f48c98a7e1ab41728f2a8f533c7c3d4440d9c9a2c64291840d0d25231e42e8618908b14b475382650a2214ec36784fb0e6e07b47a38844912b088c32b8ca904b632641894845879a13f23a9cd2b0fa114f6699875284e709cc29e46ad8d5a14f23d4c6ad1e6d1e8e7568ec28a5b3aac29645119d563b0a005c00b0a211436005850c8a17142c28644fb9ef613ea27ecf7b09f91d167be84fa89ff3df427f46ff9efa13f222bc08d08ad1a9e09f86fe8c4b1a9c0e5461b8ce21d1202bc03300aa015a087c151021d15b63b58624837b06f458d4507882e141a236c46d16390f0e1e18b1e8aab0c4c2aa433581de0cd201ac00d0069053e062814e89cf225445f4313881e139a035c045092a124c072806a81f72c6452a86e901f60c4a28acb1f0a2e1e8a1f4c38b07d107e60fc87a8859f19c416743e987d22c6a250c30d0a550fa61f4856d0a29126e250849b01c516061478653010e16022e7cb110c36173a3f1cb1104820c643a48a45090a04b411a46ff8dfe12c23cdc1d5110107ce58d83fd052e1f8a07ec1f301f9187658a8d79084a211206fc3a501be1af2250c0e309421f22116c449112608b430e41658f3605940e447578eae1cba462cf3d1e7e17fc25384b88abb35e42ae46f38c021bec37948c38892224c59648c185361a5a45dcb1d0af222ec16548bf9c9a2c643ec885e80d70a3c03581ce8c17113430544b591361eca0cbc4b5032d0e567218e57072922f62bc868c91772c742bc8708821f0a6c022810e8df336443e58d8e8047008c01083a2819f033406786f881e703cc07a86f88037006400d83a29173038c1f9485f8d76103439e451590be14520a6cb15159a0532379c6f303890fa658d81bb0ada166c04383e907ad187679e8f3f0892196c500861c916319c419f48af886622020f5ca4f146607aa39fc82b0971112e22585448b2b01141fe82fb0b2a2dfc39f488f96223454300888e915b19640e5415982b23a4a3f9cd330fe50bfe58e898505fd1e9674586ba8d5f1e9435746ff88220e6c37f47a38fda1e8a312ca9b0c4922a644088a796360ff40408898912b1f6444a473d9c821cf2091c795064d0426091810909511cf641d873c913f294451a8a28913b1e5474986c70ee91f3e1c887ce89b70a9426d43db96360bec2bb83da91332c6c17d857707a5221e1ff893a8b0f221c2c345f1962a35e43b585f0912f0c2478f489587221aea270cd6510f906f604584e080d706f4026806a906b390441a461782d21422241c9730c2d09a6721826883eb07d413f4121963e120c5c6848680eb01d4090447d948e2ab44a4847c88b72c5c1448b6308b5161e420858691273cf45008f3e8df31be41c88b18911f1f4422147578c96110a39ec6bb0eae1cf472b4885852a) (q (ReplayFast.packedGroup 6 0x1a7436c8f1904ca233436785e30e7a1b1c3ca8d2b07e100fe01a857707fa0bec457829701020a641ee8919039900e658b80bd163e021c07e805b16361654448829b02a215dc2dc85bf161e259c28b84470c5e168c36e803f012e0a6414b80390699025e340886908160b6409b8120810f021c68a82231b4e025c65481ff0cae1f0c43b87ab162e02d405b85a31d162c6c5878681163e106402d8ec90b863d3c5b78967017a145c74f876f126e111c4988e4f10ae0ffc71c88a51142228c42a8723061a0e4421982fb014e19943b384570d76040c09784150bb61de429685e30aa215040754097810e2c6c58f8419162e016c2dc85bf16de2c3c4b380bd0a2e164404b86710fda045458b8097017a19c4043805b0b7216fc58788910c5e04b412f8b1b163e106428b80a7025e122407280db0af6010428a412d962e016c5b78295051104561fe82fb014e16040978415090212242e5845305b2124407285d7080e0c7c1b983e30cdd03ae367860b04fa2332053cb1b086622a204bcb17017a016c0438591161e073443482d916362c7c20c85b90b7e145c21983fd115204bc24081210a82175c1f183da810f2c7c58b88a70179016e58a8b17064a029c13f8227161e1a040438967012e2c74558805b040e168c49b811500b602f458f8b0f010e029c19282070b461edc58b80b7016a16744b38937128e1a0413f822708b2025c58e856d05820ac436085b1055a083c3b88535059a202403c851b01d504563b181cd0b8e233c0a9814b0476230423c405b812e2c742b6808715623c5c5878ec9162e0c94053827f195221e416082270cba1a0421189671e5a2c7c05e8e9f1b4e2c4468a86f5147607fc01a86570f8621dc3d5810f048e19842d18b4d016a1edc49b84590b3a38e44a3893f128a0c743498e89061a14a4132812d0ce22b0c56a86c100b608b41d2853b0bc61b3c39b8f47022a0f347a783330a12138c26e820f0ee20834075816501a20f0c43581370f121e3c263412d8d02259c0e685c7119e028a087c10f1639025e0538087064a2c3c4b38b1f017a2c5c04b820701fa168c05a836b0f6e24dc4a38045059a0bc42c74097963e0c9404b8671159a148204bcda7064a029c13f8ca910f234540ff865710ee1eac3e18b1f05ca021c5878c991d92089c340842312ce02f428b8f2d1d3e1d8c48181cd026e0b640908493092a038c18986c70a3e04b42d187b708a224dc08e8e39116a0cf40a685071c82393c3d7830d1e9e14a404b82351e3104b61928660821f264428240a7810e2c3c3408423064a259c05e8b1f1e5a3a7c6d38b1702d205440b18f4f16223454111810f163e0c940538671159a1482087cb1d1e2e15b4764840f0cae04b45618ad50cc2168c05a87b7126e22bc71c893f128a21dc3e18e8900b61eac1d286931a56178c18683f10d9e14a43ca873704ca1b1c29f810f0e8a3a4c12e87750dfe082c362412d96222c7451d8ab10cba259c0e686610b4624dc46787ef1261029e5878b1f064a021c58b816302ce05a40fa8e8905ca054468a822316223d3c0b586810846259c05e85171e5a3a7c6d38903039a0b6413c83f71d920e0c71c840f04d6195c43b87ab0d260c3429486610b462d3405a836b126e0b3403c8091128e0e942f186cf04fa14ec3a2825d0dfe0f347a387371e32029c2bc85210f121e3c2cb84c5026e048422a845f03de172420382510439029e20c8b110dea28ec2bc87710a4204b443585970552029c1ae81e7071a0e2c14784ef08c22cac12986e687ef2c7c58b8163017a0ba4440836b10050e9665482230cae21dc3d5873d0d8e1d4c3ca438392ce1e120fac4190cba0c7446c84290d3a228c3ae4087962a2c5c1928b1b010e0eb41d58173163e07d441984350dc507d61928b0f162e2c6c04383ad075605cc13f8681017a2c7c1138967006a07d414a8b1683eb0c6c2d186b90ed221544984087810e2c741928b1b163e15b42be8384810f2c5c19281f504fe0adc1608b0f0d022c6c4b380bd163e145c20c85770ad220cc22e85930ec61dac30c813709860b640018121010e123c1fb41f596360c9458f80bd03ea2c742b6857d070907d658b8b6103e90c960ef8b1685cf189c223412b844e2c4458a868112ce04aa043cb1b163e10642bb862310d2073416c808706da0b9a182cf170be905360a68b1484171124449822d165a206419241a991161754475414d8ed60532095c4c30d7204ac3948626822b13fc44c410f9e5a14fc58f81a90e8a3c5c465825c817b2c3c58c80bd0d662c5205ecb15022a2c3c58c8973162e1a0444d83350cba1dbc2e680bd1622054414d80450682081c36e88ef0b8624ec4a380d301aa18a40c6820b163a23042c2837f03961d9c1d78147060902f62e68b0f022a2c6464c8b170ede197419a889b163e108c654887912e6393474f8da7017a11cc14d80450682081c16088ef0b8616e42148f4f11da3b2441b893b163a3c641d28e39128e106408784f11d1209ac26580d507460394291830d0a52099446686cf0bc61aec39187ab10ee195c1c181f888e7173458781151632326458b876f0cba0cd444d8681163e108c654887912e6393474f8da71a2a07fc32b8ec9106e1b0c49d8e390d3a09ac21486610b863d3c4768877163a3c643d58133081a1c8c242866b08e51216744830d0a52) (ReplayFast.packedGroup 6 0xdfc36c87290eee14dc51d8a2f0ce216442b6868116361bd478b8ec91e9e16e42df8b6f017a2c7c28b8f2d1d3e369c47e84bd0466039c21a812f082a120405080710c961e5436380eb07fa22dc1bd837503561994113825f012e073a075c73d0eea14b4749826507c9039e58d843307fa2c5c01a8881052e020435381d307c61272053c90b116605b41a88411155a12744ff81e9099a1d2418c8a60812f15fc1b8405d80fa2b545618671017a2c7c58d803908660ff458b80351c72011c587896700b6170c03586811622001c78b8b1d0a2e369c02e809703aa16740538880812f22843b3889b163a28ec37a8b1f10aa0dfc36d824701020eb415a8a2d0d4e05ec0c28097140d017679e826b0722259c2e1806b0ada1a047458d1504462c4451d8ec91e9e3cb474f89310d320dfc2078a2f0a6e195c43b87ab0d260c34073867116360ff45b78b1f11fa12f41198295011615f415c81bd0bfa0f4402e854b052e040424540e79d6a242c29488b304ca393c2ee40a7825e122204bc4cd0a8e298a03ec039008e1644587896700b62c5c2e1806b1636001c58e8b1114761bd42dc85bf16de02f40e6875510d201f404b889b11421d9c09c812b10de0a241208319073a0abc36f80a7018a1d640c187e30e92287c5568350814f2c4451d86f5048e08ba04bc8690eaa07344b3806b163a28ec37a8b1f0a2e24c449d869903060dfc36c8a2f0a6e1ca4459816d030e0d4420880a7155a27fc043407d961e21a416c81cd017a2c7c21983fd162e00d44b3805b0b8601ac0038b1d14761bd428b8121012e04dc09788191046220414b81d501020dfc353807d11421b6c12387670a9d01f658e8a3b127628bc29b818502da06941a84039800e2c7402d8b170b862244587896700d6111c34c837f0c762c4451d8039048e210420881850dea061c3948777035224ec4a0847d008e16442dc85bf163e02f4455807d15aa133415d8a610952055c20483390676281c3a6849d009a039c1c7881280fb2c5c05e8035161e259c02d84470d322c442e18007163a28ec01c824700d60dfc2d582d90dea21040c38411048a000444887290eee06a449d8941008e16443408b1b0b7216fc58f8517039a03ac5888a3b0b7216fc58f82af04be01f40978121036600ac2e7874c80fb22ac1578157052e072404086ab0d0e0fac1f1832d06aa0d3c148849d00f903ae36e840b012e1fdc11c849d0e1a1c441f183cb0aa624ac06682370275029e3408b1b12ce2c7c0e6840b012e1fdc11c849d0e1a1c441f183cb0aa624ac06682370275021e40c8823165901f62e784b6808f2c3c4b3805b162e170c0358007163a15b43408e8b163634541118b1114761bd478b8ec91e9e2dbc7968b1f017a3a7c6d3816b02c62d840b3826300720a5c71c8c9905460e441fe88af04d6103c023804103aa087c040865705420dfc31988770d4e0ebc37e87ab02f6056c7278ca90d261f54391830d06261aec36388e080d71a742c140399122111c51386990d3a0dfa003cb15162e2c3c4b38b1f017a00e43c2800701fa0114278803f162e016c58780bd000e0a6c0a88b1f083216e42df85170682164436e807d008a01ac1fc85d680fb025c3388489033e193201fc5a3016a0dac49b82cd05e2212a003cb1700b6170c58780391932140468a840f0cae2c4432e87a712ce1e1471c826b017a0e4401a8423163e0b9420c8e9f1b4e21dc3d58693000e168c05a8931126e1eb465488a51142215436d89470fca091c74481d70a52029c2b986c705e20ba418986650a82036a003cb1700b6170c587896700721e1471c826b1b4e32642808d15081e195c43b87ab0d262c4432e87a708462c7c17284191d923d3c05e85171d3e001c33883b30fda038c04389670d022c7c20c8517007e01f40978328810f3a24186852919520c4c363873d014e178c39887291766091c36786db04fa233455886f506fe210c043861e800f2c5c02d85c3161e259c01c87851c7209ac6d38c990a023454207865710ee1eac3498007162219743d384230d022c7c1728ec91e9e16e42df80bd0a2e3a7c48181cd00fa3a241868529052a1b746548097092e124c24d83130d8e1cf405385e30e522ecc12386cf0d4605bc0b6827d11a2184c46640db8ad61452043c9bf092e1a2a03ec03f11aa075c36d8284800f2c5c58780bd163e00e402d85c312ce1e140b1803f1d1205ac64c85011a2a103c32b865d0f4e38e4135842305ca106428b8e9f1b4e21dc3d58693061a14a4003867107661fb407180a70d8e32a418940078072108c74f8b17161e02f458f805b0b86259c3c28163007e3a2471c826b1b4e140468a840f0cae21dc3d58693061a14a413b826316c205ac32e87a707221a0420c85b90b7e145c48180070d02259c48182d90eaa17dc2118e9f0f0a38e413585011a2a103c32b88770f561a4c1868529162219747648f4f163e021c44d88a111461b6c72787670e461aec2f186cf04fa23341bf870b056a04dc0e881210006039403e836c800f021c16c8173059a226c45088a30db60ba43b38541034e1bbc245848103f6131424880e50336001c32940a79c72108c7648f4f1e5a3a7c39e85e30d9e09f429d88cd0e8a0b1c0f687750f8e1bfa043cb11039a09e42808d15081e195c43b87ab12ce1e1471c865d08463b247a78e9f1262))))) (q (q (q (ReplayFast.packedGroup 6 0x1eac71c8693061a2c742b68ad70d0226141a58f171d3e1bd41e387f508ae1d5464c86a70f4227341f98f2b0f2a1b1c03e40e79a2e1f443ca86c700fa3cac4578855072e1fd422b80f9139a1a9a065ca3b09e60c541f4836081672c5c58780070092054414d8b150d022b5c15f809712ce24c2056cb1515ae1a044b3827f0ec6089c38185c6814f2c5c0248b0f000e054414d8b150d022b5c15f809712ce111a025cb150d02259c0254047962e012414d8151161e02f458d8967000e165444889310b460d041138047162a032c3408ad7012f2c542d186270dba1c14205407d9c721cf4470404996222c3c05e8b1712ce001c58a868115ae099c15f8627014e02f458b8b0f000e2c4458a8267057e189c0248ec90b863d3c03e8e3904d60e446958ad70d0234541118e8b1d3e369c1a589850dea28ec2b686091c9e148c186864503aa1da43cc86590fea1d540e6845701ee074420783f100061bec32b8795012e21dc363861d1e2e1cf43ba8e930b5e3cac4ee89cd098a1e4425840a7963a029c0ea87690cb21d540e6845701ee07440018096814f1b6c498409796360ff42bb82fb0ef21ff41e883ab07da040c0e74049961e01240038b11162a099c0408097162e02d405e803502c607ca04bc27f044e011a040c1df162d012602481df162d01f60038b11162a099c5878967057e0b9a02dc007163a26141fe8b17017a00d414d8b1515ae2c3c340815112ce081c36e820103c2102c00082ef0e0a18b40ca804b823a2c7458a8ad70d020bf407485a510b610440be890680932c5c14a8192808f2c543408967057e189c015cb1515ae21342054007962e016c2e18b0f12ce011c3c28e3904d602f41c8804b0ede393c29185a31262228405a826f006a32640358423005632a443c81510bf6001c78b8b1d1d923d3c58f85171b4e2c542b6865d0ece01f41bf86d110aa345c7448d2b078a0ad423f84b90cae0fcc024404b962e016c2e18b0f12ce011c3c28e3904d600ac02280bd072200d464c806b000e2c745588423195221e414d85fb1e2e3b247a78b1f1b4e2c542b6865d06fe012c44d88a10db6393c3b38d2b03ae148c23f82a30cae3a2402483f107e6345c65e8cbb056a05fc0a4404b962e016c2e18b0f12ce011c0358007163a00ac58a865d0ada1a040a885910f0a38e41358045017a0e4401a8ca910f20a6c2fd8f171d9216e42df8b6f1e5a2c7c6d3893b128e132c06a8081128e034c151804b11aa0f3c21a82cf1211020674482311a56108c7a78e9f08fe195c43b87ab0d260c3429482650a761d140f686ff079a3d1c39b86cf0bc61cf435d86c70e461e5472783f111da345a023cb1700b6011c13785a31d162c6c0158ca910f205442fd80071e2e2c7476485c31e9e2c3c4b380bd163e145c6d38b150ada34ac0d783c508fe176c32b87c30102031406389370e32111c4988c9907fe215c4528391008a211c45c804881032c6c0238b17163e02dc05a85a3161e259c42a8930808f00ac3278b1a8057001c78b8b1d162e016c76485c31e9e2c3c4b380bd1b4e2c4468a86f5147600ac3c28ab1021e01ac71c8035072209ac02e889b1c9e011c29180b500fa2c52023c047162901f644d8223081e195c1c88423163e15b432e88551a563a241f8804880bb24c434c88ea808f34541118b1700b6170c587802b081e195c4b387851c7209ac05e839100d6001c58e8b110dea28ec558810f08463c5c7648f4f1b4e15b432e8767048e072c36c837f0a9e34ac16381d7114a1fbc09f813707e2393c291805d161e1a0458b805b12ce1e140038b1d16de2c7c05e8295008d017674480499c9e38e47968e9f10ee1eac39187e50a52099435d85e30d9e1cdc29f874503da1bfc1e68f47094e219444e8ea6808f08cc28b83fd115e235c332821f1212242c31982d90c3500ae0158b1480731d34090402b9af22c5c02d85c3000e2c742b68e8b163634541118f171d923d3c5b78b0f12ce02f458f85171e5a3a7c6d380390b4609bc13b80b7016a1dbc2238ca90b3a393c6958e3903fe0e44219888104d6195c64c8523025e105443b830d036600ac03687ab0bb61c8c29486bb04ca178c36787370a7e1d140f686ff079a3d1c25385ff10ca3a9c25c835904da191a01ccb0f12ce016c58b85c300d6001c58e856d0d023a2c58d8d1504462c4451d8f171d923d3c2dc85bf16de02f458f85171e5a369c0238591007238e401a8391086609ac03e867115862b5402e8097113622847278523061a012406281d50d3219643ac859d110204bc20780a10902195c24d82d910ee0c7c3d581830e461aec04080a707fa2c4437a84a3093a27fc200869f0ca60f8c15d810901c211441ec83790ca1029e50f8b1700b62c445878967000e2c7451d86811636025c05e8b1f16de16fc2dc806b008e164401a805d00921a6437a81ad0961020664c8b110dea345474f8ca906261b1c3ba8e930b5e3cfc224817b05760ee2024c89b114a0ff458e8b1114761bd458b885506fe087c04083ad0fa61a9c024849d0c7a02b4059409780ba01f456a8039008e1644587896700b62c5c2e1806b0d0234541118007163a2c4451d86f50b7216fc58f80bd1b4e24c449d869906fe103c51785371a56195c1f888770f56029c7458e3904d61a4c1868b0f162e016c4b389310d32170c0358007163a) (ReplayFast.packedGroup 6 0x5fc07880cd089503ae59085c3052a1ffc0ef80ea8523038c24c87c885172c842be81df0709099e1f8826681d703ac18d42878b46206c587427d88461f120e5cca91a2a1f444478ca9161e110c39f81ca84b3189c12c401b804603cc00d875684f31c74389826284db226c4b58930846f054411b42678c06098e09181b188e20932027c04f0361006e011801b04ad052e0a58985057e1912130c1df09f1025e3678727012d08e62f1815b084608e20bfc6cf02fd09762b286cf04b9097e2f1825a82ff09f40bf425d8a8a092e35687a90495094e29d86cf04a5096e13286cf014d094e39b824b83ea080437f81ec841f1abc0f7823b04ca3a2c29d8423041d05fe0bf824b1639093e134815884973c641204245889a119422e41d38846074a053c7370d5a029a120c7a9119207d412081ec832f0e4c0cb40f79c9a03da053c1f30402029a120c6ff040200ac1728f2b0be9025e13e809684771abc3c381eb02b6087211cce8b0f0d08de0b587e1162108d63258279071216d2105cf43041507ae74f81ea812f14fc04b421d84ca1b3c10e422f8e6e080210fcb131a56087a0bfc7270a7e07d40f686ff040205fc015420f8bc607d4367820f03d9087e2fd8750843b1cdc356820704022392107c737032f080437f40f59d4e1e8c367873701ce07d412e86ff040200ac35e81970be903be4488724809303bc07a8048807f140401f8b12841b2c4c43c87f280573d24015420b9e920f22103cf4709fd08067a3802a83f3390c41d41f59e9e1d120f9cf4f09f507be3f2852c83d7149c29641e9861a14b20f3c7e50a51074e293852a83a31e5412d41c184162c3a074c0e91641060e0e0818282bf170c0af404b80962c3a0e5c42d162507060cd8706835f066c69583f30e0e06bc58941b38f561cac20641af864e17642aa41ad85ba1df20afc42b02bd06ae26f82a50c2d06a620c8514834f0f7c1e841a588c20d920cdc1f91625057e199815e82f72c4c695817a832f086c2a2418389c217ec098417f817a0c120bdc5fb10c1059e590816708f502b65908acd0f7a02b20b8cb21131e11ea0b3cbd308dd05962fd8b1082b71eec3d141578f9617ca096c6670259054e6b28d151af2155c58a8b1110c61d420a5c6eb029504ae58e81130af2086409584ae829f0a1c58b414d83c2077c35f414b8e52053a0a4c973118d04ee58c8311066207ea044cb190112073a09ccacd039904de2ef86848263359468a840f1ada2c442aa82610e3a199c6b2887d0e3a04b63eb86f2808705441498b1d022613c4021812c8253170c094412d85262c74089857903be0b0c235821902571e7458e8111086211b2094c41f10a1049e02a81ce8243393c3914115963a10640ef857902260a4c10c83428213359443284430ab217ac33386bc820707141f741019c9a2c643d5872310be1aec38e86f9073d03f623884ec81ef0e5474940eb87560eb40b840e9841220ba073c6ad0a7e0d2c79640bd85ca092a056cb21159a11ba003c007162a18840038b21017a269c4d280e7015a2c6c58a876b08d22c742ca889101662c3a05ec007017a2c52073cb19162a001c590889b017a269c4d280b3161d02b6056800716422c7454d898f07762c52065c98f0fc102f65908acd0a3902b60038b21162a2b3428e89a7134a02b47a78a2101662c3a056c007162a188474580e907222c8430680ad000e2c8458a8acd0a3a269c4d28719161d02b67278523061a03ac71c8b111636039c1fe8acd0a3a269c4d280ad152e2a441d88f19017a2c7c1728f2d1d923a7c68a82231b4e032c36d867f1a56103c1f8865710ee1eac39186bb108a3a4c3ba86c70f2a34f469f86490df61804331875f05660cb448440eb800e2c8458a8acd0a3a269c4d2889101662c3a074c00716422c545668b1912c6226c498851d134e26943138b0e81cf08cc17d8b1d0dea2a6c3fd40cb81662c3a05ecb2113320a2a059c6270d6d02b63078b20814f13f40f640979e9e237a040c129092a123203ec0870501016e2b881ee80a3119c24f404b92ce16a2024c9670261011e06c86150d1100fe473840e80573d3c1e640078092011c00380bd161e2c5c58a868115ae012c0a8829b008a259c15f865d039a01ac04b891506561d9c0e583c7005624dc07b81d71032208c36e88d10556233c2fc8197024e07040f58b1d09e200fa025cb15008e001c5878b1104ce259c15f865d00d6072a024c047161e259c3c240479636012c7648b0f017a2c5c4b3806b075a0eac0038047163a0d2c78b8049195221e414d81510bf63a2c74f8da7162a1a0456b82bf0ada1d9c24187551a56025c07b8e4f0faa11fc22389370056195c3e1808107fe089c43b8391110209fc3d5852303ae170c18686d1115a3d3c22b81d119321d2c36483f3049e1e5402886c70ca23cac03e404b808e012458d80bd162e00d402585c30aea016c05a83688097012458b8151014e020458d83fd053a01145878007017a0a6c58a868115ae0afc04b8047163a02b42df80b3114a032c58a8b0f000e02f458b8b1b057e02cc45187670092029c02283fd114a211c44d8f4f02a23b247458da7195221e42fd8d2b08fe1f0c32b88770f5638e4349830d006a0a6c3408ad7012e011c58e856d130a0d2c78b8e9f00961b7405a80e7162a0afc3b388791a5611fc3e1865710ee)) (q (ReplayFast.packedGroup 6 0x19c40d4411196422b3458a400f80e62c3414a85fb16221bec69f8d3d021a07143258b1504fa2c840ef857900aa2c3c007829511360cd458d862f0ede15ea007cb19001e0aa40e6829905020442007c073052a003c58d8599075a0eac44042818a92168c0c4427d959a1d54587425d92da189c498425991221c9458741a19d92096c30181a11c9d043e2d18282807334fc32485fb162234f43af809b021e2c6428b8a3b161a0a5437d882d126201742d186991322210c30f86d90c621ba439c828313ae12cc0cf8038821f28ec44d896d12621a7434c837f00ba1b64374873914b21ecc413810e849b0aa409c423f959a2c52118c2f907be0f72101c1e1015a2c520e5c1df105e2c520d0c587085d053656682dd08dd026e04d81691a7a34fc2fd8b110ebe0434324814d03be2c3414a8b0f162a1a044b3814702c2171c2b18671159a2b545618b19006a0fd421d8b1a829b026c5868b1516422b345878b21058a0a844b3882f0606049623d88008137170c04d8b15161e03a64b1889b16421c3c035814901d102a6586808b052a101c09282ef05cd026e5868b0f0b862c8404d8b1b013202a420d8073052a2c6425f84d709aa0a840a684d908ee11ec58e839b10ea071458a85490bbe1b9204dcb190136170c590809907fa01cc14a84d70b8216ec26a82a1029a136410b8b1d04a21cb204dc08b052a170c59084d5054211dc23d839b162a078426484d70bf62c4437d8d3f1a7a043443487550272177c325844f065a212403483d10346026a054c4d71632080c5878d3d09920df40d083870b862c8426785fb16221bec69f810d00e613544b382a1015217e458d8231161902a659084d5090e02a40e542318b8611ec0f085c10b760a54128821684070b642e18b21162a2b344348b0e839717ec588864b161e1d5458a41b380e63594654820d0ba20b7c12685fb0395006e6b2801a832322d4175417b849a1c741678556801b003400a87de82c3168c18d4141962a1a040a04147844e09fa0a1c5a30cc103565898b1901aa077c2e18b0d0ede198206acb19113603541ff810392c624ea06ac23f02f62c3458c889b050e369c00381df052a35947268ec90846258c36188370b0a24ec25a8c991c7225142808221161e201c0358259162634ac1bf805d032600fc2de8a27145e18243188b111a2e007c0c685bf0b7217bc0d980ff0286051c52c8b1f1e5a0a0c2c885fb008a193c1f88f170f5604fc1138ca90dda0354744826302c22c546bc82810462180c45f84b90842040c15d417b82f60ffc58c889b12c624ea0bdcb0d052a2c6444d828714762c44189881709e6101434b8191060a3a24186808519320354017820307461bf46c785db16263b2451d8b0d102e13cc0038b1916220c4c1df8f171aca345c1118221081e369c2f781b31c9a28e471c87ab0e461aec25082650b0a258c2fd8b0f162a35e4695806b0ba205ec16f81ad0e5e03dc2b0827d04b90c4e0a88b12861b2c3440b889b050e0a54069430591360a1c327423f96262c643b78b1b161a0ff400382951062022c0ef857d1632064c1088109037908462dc85bf16362c341fe8007052a20c404581df0f9a1b842be889b075615042a5864f0cd60b241738b11052e01dc17a881f00c20f4458f80a10a060f7a084c3d70bfa0164336402b8bca359443c8221041a17bc286823f0a461bc413285d10e6e039c0fa81ed0dfe080401588c50bea0fcc2a281090f1503f66b280fc840b0a3c334401b8f0e006c156415d808a167c0ae41118ce22b5c5668521163d01c658e8071022211b203ac8bd163901b610283d080d3168c22d40678bde06ca027cb17000e0a540458815159a013c033806f07361952033cb17000e022c14a81e1009e20545668170809f2c5c003829501162b3458e81110b1a157c036807500ce078418281dd163a163458984371332209458f85e702e6145c027406780d2019c108430590620e82039c007161901b6036807282cb38e41c8826b0a4504b62f38695039103f6096816501f9063e14a8b1102ba063a080c7ab1c9a1c8c08086bb0c86048a053c021003a2c7478b86fd014d0bf603f85fc85cf19ac2fe85e70a92073a070c88701a501ce039821081bf076407080de85bf32a45878d6504c61c741f982cf8df217820edc1db0e8104b66b287e9025a03f2005c00b0a1a10946b2822083772c4459581bb09d6064210ac57910d901c60388214858f18bc58742078e6e081a105c8410c0d081e10385f504150abe103820b84160aba07dcb1906de03ea12fc6f104bd0aee25087c504ca1b3c29d873703ea0804157c6ff03d90ab63c983910f0d0a8e37886bb054505060a082de85572c744ca8636800f001c58942a581220bc425d42a384ca178c3678293963e3cb417280a684b71aec14941eb8d5e07ac11c825a854326944d38a210165016e20184ef0b72016a129c007162508761ad82ca8437226c14341599d92148c27381e90bc605620cbcea71d122c6c76481e90f460994367817f0e6e151429f8eb31d6a086c0fa8929032e07b20acc26504a5040e3c381590046040a067ce890e7a033c0f4821c819f3a2439e86031d122c6c2f18511019e0d2214ec7d104c50a6e2d186b1161d0a4e0f5878702b6096a07ac96705cd03c64b18889128624ea066cf1704ca2c740ad80f51d4e) (q (ReplayFast.packedGroup 6 0x21fc22284f3013e032c0ca8107007a02aa04fcb150272050458b807d050a233c4b3867b058a23a456688d115161e043128b1f0832060422281770af20264586829503be1adc2d1854909e621fc023870911760a3c02085fd0b5a01fc1668133162501f658a8139122224544b38141162e06040238b0d02ee0a540ef85790bbe05ac036818f134e0ad4352809f16262a544688003126e168c0a185490a86153428a89a7162a10fc382807c831f228436d875911a618d20c0c047162a2b3458b8b0d16260634394819d143e177c0c786db15162c7c31a88e3030106765868b13031a1ca40ce80c7016506760ce85a30d6d067658b8b0d02ee0a5458981df031a2c540238247000221fc2bc85490326150c2a682bf052a2c7c28a81330339011e58a8b0d162e016c14a81df1632158c44d821b0e1e2c4c0c681430b7e011c0a48246808f050458c889b12da01ac387820902ee2c34589818d0dd2146440e8b1f0ac6050c2a685430af2152438a84450db213cc03888bb003a011c072848b05b218620cec2fd1101063e0998b0d114a1b6c152879a8313070c3f5406d80da2c420a0cb17161e259c589816903be2c545668811161a051c0a1804b1262177c0a0400f801e0f5a0c0c967057e189c49b417d80de0422061c0c3042505e6178840682ef001c586416b8bbe1df2054cb1b05ce02a417a84dd034d04f6048885282230734587410f89260394023410d8b4619ac58b40f38cbe2c82067cad70da60ac2055c29508c6119c17885e70b660722052c16902d605440658b10813f1a04154856680730b3406a803881372c6c14b878c800b0014589406d842a00e65888b1d07f6063a010c1df00422c82011c589076900860f0823f02cd003e05281bc800b2c3c586800501162c6c0078b1d011a17ec58886fb1a7e34f408682a906a6251449f80cf00421bcc3af864912ce17dc58a8ad5073100160368b21001e2c7406a800500da2c8458680f30afa17ec58880cf00421bcc69e8d3f0df60434415803900460cb416382f507a1008e2fd8b11019e008437980230eca2c3a011c82b1a7e34f408685fb16221bec04d8b0d00da2c8406780210de603cc00280391d1601cc3eb87f10046003c58e88651e2e20b42ed8e9f1a5635941158f2d161e32a44b3867700d60834498890b0bde326434c81af0db2369c3f482470e5604c442e8e4f02b1022608481bc807301cc370857d0042229444d82f5006a0a3c1fe81bd07a20a5c196809f0156075c03282d10db619cc15e88b11211001606785fb162201b459080210de6003c08880050eda2c3a002c5fb1622033c01086f3000a01b45908b0d052a34f469f875f0c9220ac4168b1f162a145c33c8039114a226c04482350f8206740d18ac315aa043c1fa4039819e2c7c187806d1642003c58e8b0f12ce01ac01c411181aa2c72079cb1500e63594695822b0bf63454111809b16360fc429e85ef16221bec69f8d3d021a0aa474480cf00421bcc3eb806d001e2c74432882d1056176c74f875f0c9219e40888aab154a0acc3c282bd1c7209ac07941118bf62c4406780210de601cc6b28d2b04563454111809b16360fc429e85ef0df634fc69e810d05523a243eb806d001e2c74432882d1056176c74f83211c7209ac079876d161d03ce78b80731aca3cb407985d11af103ce76487e90d261bc4132853b03ea07b437f82010e6e1b3c2f1873d04f2369a067c07300da2c842fd8b110136003c58e88651e2e20b441585db1d3e3b245868d15044634f469f86fb1a563594115810d038a095c32581d9162a35e439d80cf00e63594115873b01e62c3459081df1d3e3b24111839b022204f41f8833502ee1e1429e8b191c9e216c71c85d102ca3cb43f4872303ce099429d81f503da1bfc10087370d9e178c35d888302f905de154831f12ce2c3a09ec073052a077c088805900aa02141098b1b07fa0f5c06a817d027a0eb41d5807303be24bc0c4888103ae019436d88330cfe05e209ec9310b460ae2067c13d01f21b8458d83f105520cd417f853d06422c647278f2d0ba238e40b287e9019e369c13c413d963a28ec0bb8111027a0c7a0bec073052a24dc2d18548827b06040be84788223259c587406d8bf62c44088809b001e2c744c785fb162228ec01086f3027a003c58e898f00e62c3414a85fb16221bec69f8d3d021a00d458782c500da072c00085e680db2c541268139159a2c6c19682170e02022c17a83fd00d904f658c83af0e622c5433c8acd107a035441741118c9609f458a400f801e2c3a080c2bd1216242458f82d90ce20db409e400f8bf62c4400780210de62c3469e8d3f0ebe1bec0868649105a259c33b81111632226c08082a90e420c8c08187b3062e0b643388945163e0b4c1b6813d1641040604d882d1a7e34f408685fb16221bec586800f00421bcc0888b191136201c726867712ce12b4011882b0bb63a7c7648d2b00e635941158d1516363a2c045858d05f201ac1fe8da70cc61ff401f83f10e56027c05582db062e24242f7852310ba2c7c7968671048e0cfc36c843708323c6431f825f1c72040209ec419067d044633b8021027a19dc4b382a9062e242458f86710a2a1064088413d83522c6c2c6808b162a2c844b38139159a04f43fe8635026e221a0d4cb1b0b1a022c4b3802107fa1ff418b8909163e) (ReplayFast.packedGroup 6 0xde58d8b0d07fa094c0e1820f02e2165458e808903e60a9c01b82ef0e9e0a3c02f8b14806f2c5c58d8b0d07fa01141298847043a060c0e1820f02e2165458e808903e60a9c0458b15006e05041dd405f9636022c0d683bb042e0e6c02f403783920dac01b80dd0482073c1cd805484a70874586820f02e22c6c2ca8b1d01120b340a083bb162908765868b1b07fa01140098b1682e3078458d8b0d0b2a2c741078b15035a05c20f9c20f163607cc58d8b190ede193a107cb0d03862c6c347807f162e0dac327418383062c4a0f9c04f1629060e0a88b16821b15140c04039963a04cc01c888081432c3458b85630b4602840868c9903be2c4c33085c31952060a086cb1707fa0ae2050cb17000e077c2d18c9903e6170c589889b161a0a544b98519163e32a40c1808b0afa07ac02a88870bfa073c050812f021a09120c1cda7162e001c6b281f11a5600fc2f787ab0e562964528889b1d92001474f8f2d16363a2421180f1096a040c71c89450d261bc410786cb07e6060c39e85e302fe00ec1278b1508421572107ca5914a20e6458a41f3962e077c58681431625071e33b8b0e836f174413c41ab843a2c320bec17d07a506260db81c70311026e0998417035501ee05a801500f501fe00880170135004e03f8b0c801b004c0068b1683d70a5400388308397094c586419f8396067c0f9402b80562c32012c1eb004a083a12dc00705cd08ee12d80250475098628e8701164104960d6812484bf00fc16f415d82ba2c32055c0070155008e0d68023164104b6003812c81d72c5c01280ea8087001c0214257835a0ef2038c0711619080e5b78202846f05a411b4137835a04da067c0cf0359060e0c18b12822b001c08a424d910a2c32125c0250b89091601287be848306b41da404f961a013c59041db800e076a11fc025051508d60038260845f001c21e422b800e144a104c1df004a1b5a103c0070c8103f603980fc81ef0ab407b41f5800e1b82005c00b162907c60038d650a0208820f6c72b10ad078e39181bf8a761aec0cf85e303da1b3c11781be83b314ec0cf8201039706fc0f641c59a5601cc6b2822a800f001c58641c3800e2c320dfc4fd004a1bfa052c0a5164106860d08b20836b0094103402b804a00aa0a6c14d164104de09b8b20835b2b3459041a9804a0aea0d3c025055d065e0128196819b00940664159804a056204bc025012d05fe012817e83470094122419f804a07d20cec02504810606012824a827304e4590414982922c820b5c5f1164105161718b20828320a4590413d804a0c1a084c0250ee1041e3a38b20820b00940df40ff883a2c8206bc0250875034601284d281970b7459040bf804a1342059c9a51641027e3c08b2081231e0c5904089931e2c8203eca931641018e4d38b20807b1e1c01d4039961a001c58e81dd05a900a62c68674804b2c340128295162d009601c8025163a263c0148b1b1532018c58a4039961a009458e8039007a1bac07c8177161e01f429981e5016605040128b1d131e00a458d8a99007a2c5c51d8b13161a035401a8a2f007203e40008843017e072434d89c3072e2c7a03ec141004a2c744c7803d162e077c51d8a27161e07c40b086b6807b00a458d8025163a2a644c7803d15162b3458a403d962a2c4c0148b1b004a2c7458b898f1532018c5868039028a2c4402280f9161e21fc03f80d5007a0e5c4408001016500f658e8b1f058a14940d64039804a2c740148b1b153205044c78b0d162a2b3454587830f020224588804500522c6c0128b1d131e2a6458a8063161e00e42d186b6807305040148b1b004a2c7458a8b17161a00f44c78a99159a2a2c3c0806303c22c4c03f80d50f721e0c044801f046e0a5440084cb0506153401c8b11020a067c3ad4039851e00e403e836281132c744c78a3b0556191203fc29500fe02d4069407d86be08cc1d4403d80522c6c0128b1d131e2a6401e8b1500c72b342ef8a8a807b00a458d8947050a2c3a01dce9f08461dfa014c02902ee2c3407c86e1162d00a60148141004a2c7401e8b11007605ac58a403b963a263c51d8a9900762a2c11f403d804a2c740148a9902ee0504586808b0afa263c0f18b170dc203e41fe830516322c545668a8b0bbe00ec0ca82ef06d6193a01dcb1d131e0aac27b8a2701fe24ca018c06f0fcd00a658683fd161e00a458c896d113600ec0bb8b0d011615f458b86e503be0a5440a803080532c341fe8b0d02ee15f401d8b1703be0a540458815007a003c1eb8059039e01040bb8b1703be15f45868295011600ec1eb8059102a1b340de86e1001e073c587810901a20dac01781d700c2018c16289670d6e1b44450867d005206d201ec1770b4600c201dcb17075a009458e80d5161a156c0488551161e0b144b38b1302e6050c49888a11102075c36d832f04fe00a61138732804b05dc586803d1636022c58b81df052a20c40ed8029004a168c01d85510cc22c4a01dc03d0b322c32018cb1b01160222014cb0d162e0a540ef8b1b011616641fe82fb027a154414b866306d61b8c01d802900620372012c03d163605dc586808b162e0a540ed883103be15e444886a100fa0dac06985fd01ae01540e7800f0e36009414b407d96362c3404882f3037900f601e8b0e808f1984589403d82ee05045868b17008e06044b382c500fa)))) (q (q (ReplayFast.packedGroup 6 0x79c0f784230f49000e58a800300522c640748b0e806f3454588840f07e206da001cb1700062c7458d8b0d03ea042c2cc807f052e0dac335402980062c745868b1b0386022c2c6804707fa0bec331802900fe020c01b8b1703be0a540108059025a0b34102403780522c3458d81eb162d00a658d8029009e2c52014c029006e078423d81ad162900de58b8b0f0386000c58e8b0d008e2c6c17d83fd006e1994331858d01160a5401883e702722c5201bcb0d00062c7419888a516360ff417d86630b1a022c58789670dca2c5c14a825b07ce04e458a40298386000c58e8b0d008e2c6c1fe82fb0cc6163404584370a622c7c58b868d052a00840148059035600dc1668345002500de00181c3163a2c6c2c68047161a0ff417d8663162e0a540148b150116199401883e702722c3a014cb17000610dc01b81c3163a2c6c2c680470a622c7c3468ec9161a022c0108da70166018c74f8e3904d60e4417d83fd1a2a088c6b282211e323a2c0ee82cd1af219942ed80290e761eac34982a302421c645874029963a363c33381f70051011e58a8b1b161a000c58e80371622070c0458047162e008414a88910b1a06b40278055008e018c059842f161d015643d847b0e62078412b82c700022c3c1b582b90bfa01540e787fd0271011e5898b1700062c74586803500ad008614a81da800701845868b1b00e6022c00180a5014e093458b82c701ee00840538061161a2c6c045824d058e0a6c2fe402180c2029c0018b0d163601cc0458047014a0224126803716222c5c07a80cd1476289c0108b0f050a25043748233015a061407c846706a201f40c38b15010e06b43948e4f1b4e07146b28d2b1a2a088c002847f0bde1eac65487d1024606c43ec8e8b00de0edc78b82c701723cb40f68b190536259c34080e105721fdc1ab805501761bf40d040f787a2008414d8b0f162a06b40e685fd07ce00c207ac0730042084a066cb1700c201cc12680a50536008406640b9962a00dc00180a700c22c4451d8089144e1cc41c08717019502b62338144814f224403040a58736000c04483bb1629018658b80030112018458785a30d6e024458a406180c2000c0448b13014a2c54048c8a1017204da030cb151d3e01cc0308203000607146b28d2b006e3454111800508fe17bc0238b19161a0a541c88b1b07fa393c0b28e39011602245888a3b1d1606b402780ad077609846d382890122027c1cd87ab161e32a411380a702962c82053c6451af205ac3918869039a1f4479680010d7605b413c81e90c06006c11c8ea7014e1ff412d40a7961e1a040d68b0d052a0ff478b814504e21fdc41c827b014e096a030cb1300062c3458a80890249011e0018089006e2c4451d83af006e2c44398800301122c5412b8149161d003e52a83a680072c3458d8b170396077c14a808b0afa011c0018b1f00c22c4c1fe807f07aa003c01880f504de09dc1b580d5009a194207acb1b03962c5c0ef80610afa2c3404583fd052a05f2066c891161a2c6c0458b0f0c5e05f2030cb1b0afa2c340458b17052a0eac1d680d500c23c5c0968b13161a00d458b40b19af2393c015406196262c5c58d83ad01aa0e4402385410a960eac0018b1f0b7216fc01b8d150446072c6b28221161a0a540ef87cd03ea07ac6d385171102075c0308b0f1952120408b81ff05b202c414885ef0e561eac0668ca9193204c2066c0cd008e2c5c3b78210819b147c72780cd1c7203d44c8820a819b3a7c0018f2d16363b245868b1703d63a2c39186bb03d2180c11d8787047217fc753830902fd000e01b8d150446072c6b28221161a2c5c76480051b4e2c4451d8e8b069626143048b131a562c64727847f0bde07b43d5800301ee38e41c880350e46015c78b823b0c060fc413140579636022c58b829503b60a5c2cc40039e56033401b8b1114762c6c4c281cb0afa2c340458b1703ea03e40f5829503be0ff402b83d5001e06f40e78233161e000c2cc8b1512ce3cac25584b3065a273438f40f7901e1a4439480f5161d033658780cd006e2c4451d8b1b130a18246d38d150446072c6b28221162e0014695847f03da3a7c7458e4f0bde1eac58981df161a0eb41d58ca90fa2098c27381e91632145c1a580470b7216fc2be808b052a1f3476481eb05b2275c29786e91c7222941c8803504a2180c09681fb04721e1c78b804d0d9e09c475385db021903363a18b14808f00dc68a82231636072c6b28221162e00146d38b0d1a5611fc2f787ab008e2c4c08e8b14808f2c6c01b8047161a022c58b829503be07d40ed81a3052e02dc3308b12808f072c6b28d15044608842858b1703be369c11280cd008e215a066cb171e2e34ac01b81df0396011c72780d51d3e359476480051b4e34547458391195207fc0668da70396359458b8005006e3454111847f0fa2098c74580f71636072c6b28da7162e001401b8d15044608842858225161a07ac74581410396359458b81eb000a369c7598eb507ce038c64c82428283056479e8f3f094a038c64c8242819b1f4413184e703d20332023cb0d0ede011a08ecb1703be0a540c98b0f0d02259c2d180b503961f347958f2d047e20fc1d5875510d205cc4ee8147098204740ab40b98172095a01bc0370c9e2c6a01bc037161e168c3584037963600dc58c876f0c9d017e31c85e90375) (q (ReplayFast.packedGroup 6 0x77c050800f1626028c33082fb07fa16fc04580210af208ac04480d1101a02bc0538b1d0142003c58f889b06ce26744cd80a4814f2c64440803500f616842d3809d01250096131802480632c74050800f163e023458b8177161a077c12c82fb07fa022c01080890af200041d58805014e005401840a79632226c1b3899d014b097458740a3963a2c340bb808b162e00840ef808d011215e41b580b5161e109c1d582f301de086c58c83fd100a00c616682ed0cca00c2050cb1d161a022c58b80210af2107c10480eb07560daa046cb0d01162c74001841f162e03ac2e181df004202dc0824089961a0a5458b4083963a3c5c1a58024802f34ac1068b111a2e005a040c879044217bc39d82cf033501ce7278042806f01cc6b2803680f317dc0098720802f2c4c69585fb0539004621c8081002a004400b80791d3e143c21c8337084616dc0398d65162e369c14a85c302d204a40ef8ec9162a092c2ba84db161e32a40a7827f163a3c5c6bc8161028e1a047448d1509ba259c3db887903fe0b040258413126e326471c82210bde1cac2e889470f5605ec332869300b21cf4308877304ca178c36786ad01062c3c340856f02121b0458f82550b8d020e32987c90aae1cbc127803b036a3cac79683110d660c02040cb110aea170c58b4079887208cc1788079163a02040ef8b168103020458b82950b8605a451d8b15019e09d458781470d0205844b3804b01460b5a040c08108720cdc58884e502aa170c58b408185e22c7406a8b1680fb000c4a3893680ef3b240018e9f08461bc43d68265037d01d621184a0804b1f64012405b88460f8202cc73d094100a674f802880ab1abc0e940438c061e1c27381a880831b3c0c0402f859a05e4440401d963a001c10a8042801f003c0ef8b16802719c4341400f883205dc2bc8b1700aa2c3402d8295001e01d4017801300822c3458b8295001e05dc20c801300062c3c4b38075005e15e41ff89370b46152445d836d039e2de4187877b1232259c589801d020101060208e89011610cc01087cd0ae6152433582b904b622ec14b807709d208c2020cb171b4e05dc6548003161e2c3414a800f0832004c09589670f0a38e458a800f1e323b2474f81771aca21e411080031932345420785ef0f561cac34984230de20994017841905ca01043388ad71e5a076439b86cf0bc61cf409880db16250106340800f1e323b2474f81771aca21e411080031932345420785ef0f561cac34984230de2099420c857900aa2c3402d802f07220b944348755039a00e416c8919026232ec3d080e505ed00e600184231d3e3b2439e85e30d9e1ab40c0819f007608043c387370c063cb427a8e4e803b1a0458a4013962e369c0bb8d65195221e4110800319322c3401784190af20154033800f00ea3c641c884231d3e3b2400e804101c6066c2f787ab00262294448889b0b5a38e472781ed07fa1c8c74480290d7609942f186cf033a00ec3c38603162604c41fd803880272c3c00983ff0509004e0018b0f161a1064007807500b2168c58b804112ce00bc2bc805500ce016c14a8013021e11b408582cd0f0a16b202cc003161e2c3420c8b170082259c017857900aa019c3db893707fe16b44528930801f2c5c0178b0d083215e402a8067001e2c5202ac1df0b7e165c05f400f961e1a044b38b1703be2c3414a800f11222294017800302ee15e420c805103ca086410980550b5a19a402080c106da2c4c28b8133032601f408080ab06220ba448c808080ab05dc2bc8b0d162e0a540ef800f114a22440288213011a08640f28b0f11362284017800308320ffc02a87b50eb224640eb8b130a2e00d403e805901560c44026836d03260ba4040c77b0a820202033c05b0af2094410386f7045501860ef82950af2213c10980ab0349016628b813b00f9003e58b8b15005e2c34001806707fe020c589818d032a106402c8585001e258c586818d048e2c3c34c8930801f003c58780610ce202845144061961e21cc4598a2880b33a7c017839100c238e4586826b1b4e05dc6b2800300ce14041108d2b007e17bc3d58693000a0ffc04180891a2a0fc4131883500522c4c01a8133031a108c76482e51c9e016401a81330af23a2419e829705320734587405980b2180c2f187870d9e00ec1bb8273033e08043938f2d130a2c3c3a189d70dd102263d88579022613c411a8474810705dc5868295005e15e4178846703ca01f4589407f92ce189c498407d82662202033c285161d00f6744803c80c3000c4a18285161d015e12c8002805f000c58c80f11632086c58b8b0d00ae0a5458c889b02060ffc0308d15008a0fec08984f1022a057406c802f0331018658b8b0d02ee015c0368b191136000c4b1893100c23cb420c807503be0a542bc8549074607c42118e9f1e32369c71c8e4d1aca3b24172807d0cd6103c74485ef00ce1bc43d5826503c501f658b81df03e22c644b1800308463a7c586817700ae01b420c80751e320a546d38e39113639342bc8d651d920b9449881030a92103c1d185ef00ce1eac391802904ca018479681d90e6e1b3c2f186bb00b23a24045884e80c32c644b1836710ce26744e880fb026a240a02cc5790d763a2419e8297162a0a64088405781aa2c5a02ac0c90185013e4528871059900963018024808f2c340c68b1c8053) (ReplayFast.packedGroup 6 0x3406a8b150a2e369c6b281c51a5632a410685ef0f561cac1c88b0f0b463a24002800f1e2e3b240b485b70666057c284827f028e2c4468a84dd05821f443e482630a3e3a7c21189670f6e004402586f10042003c12a876d0519008664c8e3911020994796815304d200f409780310d9e01e439385f50cb6039c0d3401b9b4e05dc6b281c51a562c5c0ef8b130cc232a410685ef0f561cac58785a31d122c6c0078f17001a3b2474f842312ce1edc3408937193238e449f89450d26006c0078f171d922c6c2118e891d3e05dc6b281c51a56083439585ef0f561a4c37882650d0200341a5898515ae1d0c18b8039139a2344467869b002d006e7968d79036600ac0108e4f04da070200acb0d162e077c5898661161e168c0098b1b08461edc64c8e39002a05dc6b281c51b4e34ac5868b1703be2c4c3308ca9041a1cac2f787ab0d26003458f834b1e56035405b80b500263a240078f171af206cc3548020802b05dc6b281c51b4e34ac5868b1703be2c4c3308ca9041a1cac2f787ab0b46004c58d8b0f0f6e38e434989670846003458f834b1e563a24002800f1e2e2c4468a825507e2098c010816904fe2c541138ad700960b5a009cb0d004a004c1998b13162e05a42e1857d03be022c2db822b006a198413f8b15161e035c2d18227058219c41288869039a0b6447b88ff082606442284013804a0e440bb857d162e077c0028da7001e07146958b131aca3b24586800301160a540fa83fd045600d4009843700ca009c0c985010b7e16e4014847f0036094472781ed0bde229444887ab1c7200bc0098437162e2c340128003004e006c0fa80650afa022c1158b13006a0a5c03d8053002a224445283fd03d607d40078033108e011408c811f013a024a019c3fd03d60a54045857d04b500be440859d011e2c7c795874f1a2a3a7c04183f104c5009e589803503ea019414b843701f20ff40f5829502ee15f40ef800f001a168c05a802706d6023c04a8b0f101a065414784f70ec20b4449b401380062c3458b81df162600cc006802f1326264400988a500fe2c3a009c00d005e1f0401b8025162600340178985163e145c58b857d161a022c11585b90b7e09443e08003086626444c98b1503aa19fc440812f161e1d6446a85b50026242a01bc37f00d62c3a019c661027a2c542d18671161e07344b388d5126d00be2be8b0d01162c5c11585b9004a16fc12883fd001a006c45288910066006c44888a5162e00945898b0d006a05dc2be808b04560ff40f581f5052a077c007802f02a2058c08c8297023e027401b8053012500de03d817305de0c2c4068796805f003c0018b17161a07d407c84f700362244452857d011608ac2dc80250b7e0944589803507fa07ac14a8b0f005e1b6c0eb8245015e00dc022874f06c2211c177818b06d6017c06e40378afa2c340458b17045600945898035003616fc007800303ea03e427b8b0f005e1b6c0eb8245015e0a5c0f58119023e046c04e823d006e1ad42d04037962e00945898035052e15f4045822b039201ec0298092806713cc40b835e805f2284062875880372c5c0128b13001a08dc00d8b13161a00d41fe8295000605dc2be81df001a13cc51d819516220c542c582f505de0f042cd8881006601ea014cb0d07fa2c5c14a808b001a226c10d8029113600344c9899104ba2c3a014c0d3102e006a012cb1701aa003200dcb17161a07d407c8003001e13dc1428b0e801f2c5c589801b001e04a4001401b801a035458b400f961a2c3c0bb8579038a34ac589800d1aca3b2400d86990d3a2c5c6d3800503be0a5401f81430bde170c2df87ab001e0dfc79580251632393c0f6839100ce03bc71c8723006e229436d805103ae07d40f28e89005e0074014805b09e205fc68a8267006100de589801b162e077c0a185c3001e1a74006869906fe2c7c0c685250a6d0096589800f163e0d9c0c6401b803625b444d89308037015c01280ef12ce393c58c81651c7205dc58b85bf00ce2c4c01a8391031a35e458a800f1e56369c0e28d2b001a3594764893100fa229403085ad007e022c02285ef1d12345401b87ab07e2180c41a873d003601540ad803b02fd009602b8b17052a077c589800f1e562c7c6d3800d017a05dc0e28d2b1aca3b2433080d5016a02dc65482c3004a083474f8e890bde1cac21187b70f56326471c869307222c5437886b31c9e007402d80970062180c0d98d7880af015c00680d5162d015e5898129162d00f658d8e890e7a016a018c03d163500960bb808b0e82041200ecb191c9e0072010cec900b2099439e800303b21cdc02d86ce803b38e43e7400d801a05dc58e8b0d00da2c5a006c00d003a2c3c2418b14803b00340108e9f1d122c3478c8b1d02ee359458c8e4f0722007458c8b1d162e04a4589401d801e2c5c6d38f2b162634ac0e2800500ae00d471c8165003a345411183f108fe074409180fd04c6139c3018787032d003658f8b13163a003c5868b170b8605a4006809a80430234586817701122c742bc8f191aca3b2458b8da7000a077c0fa81eb0bda345411182210142003c58f8f2b162634ac23f85ef0e561eac051866104b238e41fe82fb0d26008421b84410a960d9c79e880d1c9e0e8c74f83f10049008658e8b17161a028c0458021006219ac14b4031806205dc58e8b0d162e))) (q (ReplayFast.packedGroup 5 0x4600280ca801f00140dc400d800a027a004c6d5000b2c5c00280d50019001664c8b13162e2c340028b1119522c3c00f8d171b4e05dc6b28009043e12e437c872f1af21e7a004c0091e5a369c0bb8d65038a2c5c00885c3003617bc3d5872b000a32a400b851f161e0e440098e8916363b240fc86bb00ea259c3c28e39049e056c01d817e801300341a58da702ee35940e28b170022170c00d85ef0f561cac0028ca9002e147c58780150722004c7448b1b1d92108c4b387851c720024006898516262c440a88b0d052a226c10d81030c120ffc27980ec8013393c301878700760062002cb17161a006c0098b1b000a369c0078d2b02ee002412a8021161e32a464c825f02ee35942e881af003a35ea010c0131636108c58b80110b86002412c800d130a0d9c72781651c720d2c1c88da702ee35940e2801b0bde1eac7448ec90c061e1c01d8018803b01243ea401b962e0014695850108fd006671c800f1e2e3b2400e805902b6099402040099b4e05dc6b281c51a5632a410685ef0f561cac5878f2d163e0e4458b80110b862c3414a85b90b7e004c7448b1b001e3c5c0068ec90846259c0358785193238e434980090ad6199c58a81af0e3a00640218e4f1136161402e400982ee35940e28da71a5632a4106872b0bde1eac58b80110b86004c58d8b0f12ce1e1471c86931932108c7968b1f002a0e44744800f1e2e3b2400d896700d63cb41c8800f1e2e00344c9899106fe1d64313805d0cfa24fc4a28a19162a002403b822d1042230a00dc01b1a562c4c5868da7036635e200dc01b1c9e010c5898517001a1af437e8917038e0e3c02687f912150066042801912ce0034449844901be1dcc16485a3126e06240258945010d006e006889b0b0a201c29b401587222c5c00880131d122c6c0028da7038a34ac0bb8d65114a140423f85ef0f563a7c00a8021002a369c0bb8d65038a34ac58b80050a0211fc2f787ab114a0e4400885c300263a2458d800f1e2e00341a589850a4a0d9c00d853703da3cac587869900ed008658f8f2d161e108c2e1800f1e2e34ac00681771d92259c03587851932017471c8585195202c458a401580262c6c2118da702ee35940e28d2b162e001458980150a0211fc2f787ab0e560e4400885c3161a3a245888d1702a201141f88b0f04c6147c02785b10b162c7c795800d130a0d2c0078f171d9213cc1a386091c7201ca00dc00d130a0cc44528b0d001e2c4c51d86e913ae271c09f80f90c3e0e5c3cd8536802b22942d1893112ce2c3a008cb0d001a2c5c06a83910026005458a801b02ee2c5c0ef8015161a2c4c33080b7016a167408480131636) (q (ReplayFast.packedGroup 4 0x65868b13162e0a54587803d00162c7400b8069056e1a7458a85a30326009c010801100021a64011839b000e0064037822f00122c6c2dd85c1001a2294446873516320ff412880a880172c3c34e8699162a002c58f82bf0039002e587803f01322c3c34e8b15004e002c1cd8015005e05bc434400b961a2c3c58985a3162e0a5401e81930d3200a414283ff007e369c0038d651af232a464c80810f5621e400582291c721a4c01c8e890d3a006c0238f191d922c54013802b001e0034008801511a2237475a8013004a2c3400382950a92105c26f84d700e20a7c16540258dd2275c0128b0d162632646d38d791a5606ca012c73d00b2099401287dd006e1b3a014c029162900e601f8b0f0d3a2c5401c801e807f2c342d18b17052a00f45878699000e2c5458d808b0b1a00a442482b90bfa00d43fe801e807b2c3c34e8699162a009c0f0802a802f2c5400b800280772c3458d83fd161e2c5417a81fd003d00e65878b1511b6235400a8175005d006e0048b150036031c01740378c0a056a01ac06f024d00ce0028062806300140484023800a008a017c005029900ae00280f28053001409b4027800a06b2012c005052500860028166803f001409c401d800a0b8200dc005049100660028106802f001429c4015800a0eea009c00501fd) (ReplayFast.packedGroup 2 0x162a2c3c000800700060024019801f0d6e00140c78b2080132c3c0008b1500621ada003c001161e1adc58a8a210061000658685a3162e0a5401e8b0f0d3a1a6458a800b163a008c00c80010592001c1cd8009174e0384016803b0069))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008840000040040001000000000000000044020000060000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008840000040040001000000000000000044020000060000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008840000040040001000000000000000044020000060000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 54, 77, 86, 90, 156, 174, 186, 210, 215, 219, 235, 250] 0x400080008840000040040001000000000000000044020000060000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
